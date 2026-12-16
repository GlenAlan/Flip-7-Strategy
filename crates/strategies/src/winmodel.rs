//! Chance of winning the game from a pair of scores, measured by simulation.
//!
//! After every round that does not end the game, each seat's (own total, best opponent
//! total) is recorded; when the game ends, the sample is credited with a win (split on
//! ties) or not. Totals are bucketed in 5-point cells and smoothed.

use sim_engine::{Event, Observer, State};

use crate::Merge;

pub const BUCKET: u32 = 5;

#[derive(Clone, Debug)]
pub struct WinRecorder {
    target: u32,
    cells: usize,
    pending: Vec<(u32, u8)>,
    pub wins: Vec<f64>,
    pub samples: Vec<f64>,
}

impl WinRecorder {
    pub fn new(target: u32) -> Self {
        let cells = target.div_ceil(BUCKET) as usize;
        WinRecorder { target, cells, pending: Vec::new(), wins: vec![0.0; cells * cells], samples: vec![0.0; cells * cells] }
    }
}

impl Observer for WinRecorder {
    fn on(&mut self, st: &State, ev: Event) {
        let n = st.cfg.n();
        let tot = |i: usize| st.players[i].total;
        match ev {
            Event::RoundEnd => {
                let best = (0..n).map(tot).max().unwrap_or(0);
                if best >= self.target {
                    return;
                }
                for i in 0..n {
                    let other = (0..n).filter(|&j| j != i).map(tot).max().unwrap_or(0);
                    let cell = (tot(i) / BUCKET) as usize * self.cells + (other / BUCKET) as usize;
                    self.pending.push((cell as u32, i as u8));
                }
            }
            Event::GameEnd => {
                let best = (0..n).map(tot).max().unwrap_or(0);
                let k = (0..n).filter(|&i| tot(i) == best).count() as f64;
                for &(cell, seat) in &self.pending {
                    self.samples[cell as usize] += 1.0;
                    if tot(seat as usize) == best {
                        self.wins[cell as usize] += 1.0 / k;
                    }
                }
                self.pending.clear();
            }
            _ => {}
        }
    }
}

impl Merge for WinRecorder {
    fn merge(&mut self, o: Self) {
        for (a, b) in self.wins.iter_mut().zip(&o.wins) {
            *a += b;
        }
        for (a, b) in self.samples.iter_mut().zip(&o.samples) {
            *a += b;
        }
    }
}

/// Win probability after a round, from (your total, best opponent's total).
#[derive(Clone, Debug, PartialEq)]
pub struct WinModel {
    pub target: u32,
    pub players: usize,
    pub cells: usize,
    /// `cells * cells`, row = your total / 5, column = best opponent / 5.
    pub p: Vec<f64>,
}

impl WinModel {
    pub fn from_recorder(rec: &WinRecorder, players: usize) -> Self {
        let c = rec.cells;
        let idx = |i: usize, j: usize| i * c + j;
        // 3x3 kernel smoothing of the counts, then fill empty cells from neighbours.
        let mut p = vec![f64::NAN; c * c];
        for i in 0..c {
            for j in 0..c {
                let (mut w, mut n) = (0.0, 0.0);
                for di in -1i32..=1 {
                    for dj in -1i32..=1 {
                        let (a, b) = (i as i32 + di, j as i32 + dj);
                        if a < 0 || b < 0 || a >= c as i32 || b >= c as i32 {
                            continue;
                        }
                        let k = [4.0, 2.0, 1.0][(di.abs() + dj.abs()) as usize];
                        w += k * rec.wins[idx(a as usize, b as usize)];
                        n += k * rec.samples[idx(a as usize, b as usize)];
                    }
                }
                if n >= 20.0 {
                    p[idx(i, j)] = w / n;
                }
            }
        }
        let fair = 1.0 / players as f64;
        for _ in 0..2 * c {
            let prev = p.clone();
            let mut missing = false;
            for i in 0..c {
                for j in 0..c {
                    if !prev[idx(i, j)].is_nan() {
                        continue;
                    }
                    let mut acc = (0.0, 0);
                    for (a, b) in [(i.wrapping_sub(1), j), (i + 1, j), (i, j.wrapping_sub(1)), (i, j + 1)] {
                        if a < c && b < c && !prev[idx(a, b)].is_nan() {
                            acc = (acc.0 + prev[idx(a, b)], acc.1 + 1);
                        }
                    }
                    if acc.1 > 0 {
                        p[idx(i, j)] = acc.0 / acc.1 as f64;
                    } else {
                        missing = true;
                    }
                }
            }
            if !missing {
                break;
            }
        }
        for v in &mut p {
            if v.is_nan() {
                *v = fair;
            }
        }
        // Winning can only get likelier with more points and less likely when the best
        // opponent has more: enforce that against sampling noise in thin cells.
        // (A running max down the rows keeps holding after a running min along them.)
        for i in 1..c {
            for j in 0..c {
                p[idx(i, j)] = p[idx(i, j)].max(p[idx(i - 1, j)]);
            }
        }
        for i in 0..c {
            for j in 1..c {
                p[idx(i, j)] = p[idx(i, j)].min(p[idx(i, j - 1)]);
            }
        }
        WinModel { target: rec.target, players, cells: c, p }
    }

    /// Chance to win if, after this round, you have `mine` and the best opponent has
    /// `best_other`. Reaching the target ends the game: the higher total wins.
    pub fn value(&self, mine: f64, best_other: f64) -> f64 {
        let t = self.target as f64;
        if mine >= t || best_other >= t {
            return if mine > best_other {
                if mine >= t { 1.0 } else { 0.0 }
            } else if best_other > mine {
                0.0
            } else {
                0.5
            };
        }
        let c = self.cells;
        let coord = |x: f64| (x / BUCKET as f64 - 0.5).clamp(0.0, (c - 1) as f64);
        let (x, y) = (coord(mine), coord(best_other));
        let (i0, j0) = (x.floor() as usize, y.floor() as usize);
        let (i1, j1) = ((i0 + 1).min(c - 1), (j0 + 1).min(c - 1));
        let (fx, fy) = (x - i0 as f64, y - j0 as f64);
        let g = |i: usize, j: usize| self.p[i * c + j];
        (1.0 - fx) * ((1.0 - fy) * g(i0, j0) + fy * g(i0, j1)) + fx * ((1.0 - fy) * g(i1, j0) + fy * g(i1, j1))
    }

    /// Fill `out` (resized to [`sim_solver::MAX_POINTS`]) with the utility of scoring
    /// `p` points this round: the win chance at `total + p` against `best_other`.
    pub fn utility_into(&self, total: u32, best_other: u32, out: &mut Vec<f64>) {
        out.clear();
        out.extend((0..sim_solver::MAX_POINTS).map(|p| self.value((total as usize + p) as f64, best_other as f64)));
    }
}
