//! Card-counting thresholds for the GPU: fit "hit while the bust chance is below
//! theta(cards held, points)" to the decisions of the exact counting solver.

use sim_engine::strategy::{COUNT_K, COUNT_S, THETA_ALWAYS, bust_odds};
use sim_engine::{CountThresholds, Event, Observer, State};

use crate::Merge;

const BINS: usize = 256;
const CELLS: usize = COUNT_K * COUNT_S;
/// Cells with fewer decisions than this are filled from their neighbours.
const MIN_SAMPLES: u32 = 30;

/// Histogram of (bust chance, decision) per (numbers held, points / 2) cell.
#[derive(Clone, Debug)]
pub struct DecisionSampler {
    pub hits: Vec<u32>,
    pub stays: Vec<u32>,
}

impl Default for DecisionSampler {
    fn default() -> Self {
        DecisionSampler { hits: vec![0; CELLS * BINS], stays: vec![0; CELLS * BINS] }
    }
}

impl Observer for DecisionSampler {
    fn on(&mut self, st: &State, ev: Event) {
        let (seat, hit) = match ev {
            Event::Hit { seat } => (seat as usize, true),
            Event::Stay { seat } => (seat as usize, false),
            _ => return,
        };
        let p = &st.players[seat];
        let k = p.number_count() as usize;
        if p.front == 0 || k == 0 || p.second_chance {
            return; // forced, or always hit
        }
        let (danger, total) = bust_odds(st, p);
        if total == 0 {
            return;
        }
        let bin = ((danger as usize * BINS) / total as usize).min(BINS - 1);
        let cell = k.min(COUNT_K - 1) * COUNT_S + (p.round_score() as usize / 2).min(COUNT_S - 1);
        let v = if hit { &mut self.hits } else { &mut self.stays };
        v[cell * BINS + bin] += 1;
    }
}

impl Merge for DecisionSampler {
    fn merge(&mut self, o: Self) {
        for (a, b) in self.hits.iter_mut().zip(&o.hits) {
            *a += b;
        }
        for (a, b) in self.stays.iter_mut().zip(&o.stays) {
            *a += b;
        }
    }
}

impl DecisionSampler {
    pub fn samples(&self) -> u64 {
        self.hits.iter().chain(&self.stays).map(|&v| v as u64).sum()
    }

    /// Best threshold per cell (fewest decisions disagreeing), thin cells filled from
    /// the nearest cell with the same number of cards. Returns the thresholds and the
    /// share of sampled decisions they reproduce.
    pub fn fit(&self) -> (CountThresholds, f64) {
        let mut theta = vec![u32::MAX; CELLS];
        let (mut agree, mut all) = (0u64, 0u64);
        for (cell, th) in theta.iter_mut().enumerate() {
            let h = &self.hits[cell * BINS..][..BINS];
            let s = &self.stays[cell * BINS..][..BINS];
            let (nh, ns): (u32, u32) = (h.iter().sum(), s.iter().sum());
            if nh + ns < MIN_SAMPLES {
                continue;
            }
            // errors(t) = hits at or above t + stays below t; hit iff bin < t.
            let mut err = nh as u64;
            let (mut best_err, mut best_t) = (err, 0usize);
            for t in 1..=BINS {
                err = err - h[t - 1] as u64 + s[t - 1] as u64;
                if err < best_err {
                    (best_err, best_t) = (err, t);
                }
            }
            *th = if best_t == BINS { THETA_ALWAYS } else { (best_t * 65536 / BINS) as u32 };
            agree += (nh + ns) as u64 - best_err;
            all += (nh + ns) as u64;
        }
        for k in 0..COUNT_K {
            let row = &mut theta[k * COUNT_S..][..COUNT_S];
            let known: Vec<usize> = (0..COUNT_S).filter(|&i| row[i] != u32::MAX).collect();
            for i in 0..COUNT_S {
                if row[i] == u32::MAX {
                    let near = known.iter().min_by_key(|&&j| j.abs_diff(i));
                    row[i] = near.map_or(if k <= 1 { THETA_ALWAYS } else { 65536 / 5 }, |&j| row[j]);
                }
            }
        }
        (CountThresholds { theta }, agree as f64 / all.max(1) as f64)
    }
}
