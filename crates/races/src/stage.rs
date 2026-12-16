//! One round of a two-player race as a matrix game between policies.

use crate::*;
use rayon::prelude::*;

pub const GAP: f64 = 1e-11;

/// Optimal mixes of a matrix game (row player maximises), by the simplex method. `about`
/// is a guess of the value, used only to keep the digits that matter.
pub fn matrix_game(a: &[Vec<f64>], about: f64) -> (f64, Vec<f64>, Vec<f64>) {
    let (m, n) = (a.len(), a[0].len());
    let size = a.iter().flatten().map(|v| (v - about).abs()).fold(1e-300, f64::max);
    // Column player: maximise the sum of y with t y <= 1, t > 0. Row m holds the prices.
    let mut t = vec![vec![0.0; n + m + 1]; m + 1];
    for i in 0..m {
        for j in 0..n {
            t[i][j] = (a[i][j] - about) / size + 2.0;
        }
        t[i][n + i] = 1.0;
        t[i][n + m] = 1.0;
    }
    t[m][..n].fill(-1.0);
    let mut basis: Vec<usize> = (n..n + m).collect();
    for step in 0..10_000 {
        let priced = (0..n + m).filter(|&j| t[m][j] < -1e-14);
        let enter = if step < 500 { priced.min_by(|&i, &j| t[m][i].total_cmp(&t[m][j])) } else { priced.min() };
        let Some(j) = enter else { break };
        let i = (0..m).filter(|&i| t[i][j] > 1e-12).min_by(|&p, &q| {
            (t[p][n + m] / t[p][j]).total_cmp(&(t[q][n + m] / t[q][j])).then(basis[p].cmp(&basis[q]))
        });
        let Some(i) = i else { break };
        basis[i] = j;
        let d = t[i][j];
        t[i].iter_mut().for_each(|x| *x /= d);
        let row = t[i].clone();
        for (k, other) in t.iter_mut().enumerate() {
            if k != i && other[j] != 0.0 {
                let d = other[j];
                other.iter_mut().zip(&row).for_each(|(x, r)| *x -= d * r);
            }
        }
    }
    let ys: Vec<usize> = basis.iter().copied().filter(|&b| b < n).collect();
    let xs: Vec<usize> = (0..m).filter(|&i| !basis.contains(&(n + i))).collect();
    // The mixes make the other player indifferent: solve these equations afresh.
    let part: Vec<Vec<f64>> = xs.iter().map(|&i| ys.iter().map(|&j| (a[i][j] - about) / size).collect()).collect();
    let turned: Vec<Vec<f64>> = (0..ys.len()).map(|j| part.iter().map(|r| r[j]).collect()).collect();
    let scale = 1.0 / t[m][n + m];
    let mut x: Vec<f64> = (0..m).map(|i| t[m][n + i].max(0.0) * scale).collect();
    let mut y = vec![0.0; n];
    basis.iter().enumerate().filter(|b| *b.1 < n).for_each(|(i, &b)| y[b] = t[i][n + m].max(0.0) * scale);
    for (mix, ids, part) in [(&mut y, &ys, &part), (&mut x, &xs, &turned)] {
        if let Some(w) = indifferent(part) {
            mix.fill(0.0);
            ids.iter().zip(w).for_each(|(&i, w)| mix[i] = w);
        }
        let sum: f64 = mix.iter().sum();
        mix.iter_mut().for_each(|w| *w /= sum);
    }
    let v = a.iter().zip(&x).map(|(row, x)| x * row.iter().zip(&y).map(|(v, y)| (v - about) * y).sum::<f64>()).sum::<f64>();
    (about + v, x, y)
}

/// Weights with sum 1 that give every row of `a` the same average, if none is negative.
fn indifferent(a: &[Vec<f64>]) -> Option<Vec<f64>> {
    let n = a.len();
    let mut t: Vec<Vec<f64>> = a.iter().map(|r| [&r[..], &[-1.0, 0.0]].concat()).collect();
    t.push([vec![1.0; n], vec![0.0, 1.0]].concat());
    for j in 0..=n {
        let i = (j..=n).max_by(|&p, &q| t[p][j].abs().total_cmp(&t[q][j].abs()))?;
        t.swap(i, j);
        if t[j][j].abs() < 1e-300 {
            return None;
        }
        for i in 0..=n {
            if i != j {
                let d = t[i][j] / t[j][j];
                let row = t[j].clone();
                t[i].iter_mut().zip(&row).for_each(|(x, r)| *x -= d * r);
            }
        }
    }
    let w: Vec<f64> = (0..n).map(|i| t[i][n + 1] / t[i][i]).collect();
    (w.iter().all(|w| *w > -1e-9)).then(|| w.iter().map(|w| w.max(0.0)).collect())
}

pub type Scores = Vec<f64>; // chance of each round score

/// One pair of totals: the policies kept and the current mixes.
pub struct Stage {
    /// Value after the scores (x, y), without (0, 0), which leads back here.
    pub next: Vec<Vec<f64>>,
    pub rows: Vec<Scores>,
    pub cols: Vec<Scores>,
    /// For each policy kept: the value by the other player's score.
    pub row_next: Vec<Vec<f64>>,
    pub col_next: Vec<Vec<f64>>,
    pub x: Vec<f64>,
    pub y: Vec<f64>,
    pub v: f64,
    pub low: f64,
    pub high: f64,
    /// Last change of `v`.
    pub moved: f64,
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

impl Stage {
    pub fn new(g: &dyn Fn(usize, usize) -> f64, max: usize, rows: Vec<Scores>, cols: Vec<Scores>, v: f64) -> Stage {
        let next = (0..=max).map(|x| (0..=max).map(|y| if x + y == 0 { 0.0 } else { g(x, y) }).collect()).collect();
        let mut s = Stage { next, rows: vec![], cols: vec![], row_next: vec![], col_next: vec![], x: vec![], y: vec![], v, low: 0.0, high: 1.0, moved: 1.0 };
        rows.into_iter().for_each(|p| s.add_row(p));
        cols.into_iter().for_each(|p| s.add_col(p));
        s
    }
    pub fn add_row(&mut self, p: Scores) {
        if self.rows.iter().all(|r| r.iter().zip(&p).any(|(a, b)| (a - b).abs() > 1e-15)) {
            let mut after = vec![0.0; p.len()];
            for (x, px) in p.iter().enumerate().filter(|x| *x.1 > 0.0) {
                after.iter_mut().zip(&self.next[x]).for_each(|(s, v)| *s += px * v);
            }
            self.row_next.push(after);
            self.rows.push(p);
        }
    }
    pub fn add_col(&mut self, p: Scores) {
        if self.cols.iter().all(|r| r.iter().zip(&p).any(|(a, b)| (a - b).abs() > 1e-15)) {
            self.col_next.push(self.next.iter().map(|row| dot(row, &p)).collect());
            self.cols.push(p);
        }
    }
    /// Solve the game between the policies kept. The value of the round occurs in it, when
    /// both score 0, so this is repeated; three times are enough inside a longer loop.
    pub fn mix(&mut self) {
        for _ in 0..3 {
            let a: Vec<Vec<f64>> = self.rows.iter().zip(&self.row_next).map(|(p, after)| {
                self.cols.iter().map(|q| dot(after, q) + p[0] * q[0] * self.v).collect()
            }).collect();
            let (v, x, y) = matrix_game(&a, self.v);
            let change = (v - self.v).abs();
            (self.v, self.x, self.y, self.moved) = (v, x, y, change);
            if change < 1e-14 {
                break;
            }
        }
    }
    fn blend(w: &[f64], of: &[Vec<f64>]) -> Vec<f64> {
        (0..of[0].len()).map(|i| w.iter().zip(of).map(|(w, v)| w * v[i]).sum()).collect()
    }
    /// Value of each own score against the other player's mix.
    pub fn row_goal(&self) -> Vec<f64> {
        let mut g = Self::blend(&self.y, &self.col_next);
        g[0] += Self::blend(&self.y, &self.cols)[0] * self.v;
        g
    }
    pub fn col_goal(&self) -> Vec<f64> {
        let mut g = Self::blend(&self.x, &self.row_next);
        g[0] += Self::blend(&self.x, &self.rows)[0] * self.v;
        g.iter().map(|v| 1.0 - v).collect()
    }
}

pub fn lanes(goals: &[Vec<f64>]) -> Vec<Lanes> {
    (0..goals[0].len()).map(|x| std::array::from_fn(|l| goals[l.min(goals.len() - 1)][x])).collect()
}

pub fn lane(p: &[Lanes], l: usize) -> Scores {
    p.iter().map(|p| p[l]).collect()
}

/// Double oracle on up to L pairs at once.
pub fn solve_stages(r: &Round, w: &mut Work, stages: &mut [Stage]) {
    for _ in 0..400 {
        stages.iter_mut().for_each(Stage::mix);
        let (high, _) = r.solve(&lanes(&stages.iter().map(Stage::row_goal).collect::<Vec<_>>()), w, None);
        let rows = r.scores(w);
        let (low, _) = r.solve(&lanes(&stages.iter().map(Stage::col_goal).collect::<Vec<_>>()), w, None);
        let cols = r.scores(w);
        let mut done = true;
        for (l, s) in stages.iter_mut().enumerate() {
            (s.high, s.low) = (high[l], 1.0 - low[l]);
            if s.high - s.low > GAP || s.moved > GAP {
                done = false;
                s.add_row(lane(&rows, l));
                s.add_col(lane(&cols, l));
            }
        }
        if done {
            return;
        }
    }
    let worst = stages.iter().map(|s| s.high - s.low).fold(0.0, f64::max);
    eprintln!("not closed after 400 passes: gap {worst:.1e}, policies kept {:?}", stages.iter().map(|s| (s.rows.len(), s.cols.len())).collect::<Vec<_>>());
}


/// Value of the fixed policies `p(a, b)` against the best reply to them.
pub fn held_to(r: &Round, p: &(dyn Fn(usize, usize) -> Scores + Sync)) -> f64 {
    let mut g = Grid::new(0.5);
    for s in (0..2 * TARGET - 1).rev() {
        let all: Vec<usize> = (s.saturating_sub(TARGET - 1)..=s.min(TARGET - 1)).collect();
        let solved: Vec<Vec<f64>> = all.par_chunks(L).map_init(|| r.work(), |w, group| {
            let fixed: Vec<Scores> = group.iter().map(|&a| p(a, s - a)).collect();
            let base: Vec<Vec<f64>> = group.iter().zip(&fixed).map(|(&a, p)| {
                (0..=r.max).map(|y| 1.0 - (0..=r.max).filter(|x| x + y > 0 && p[*x] > 0.0).map(|x| p[x] * g.get(a + x, s - a + y)).sum::<f64>()).collect()
            }).collect();
            let mut v = vec![0.5; group.len()];
            for _ in 0..200 {
                let mut goals = base.clone();
                goals.iter_mut().zip(&fixed).zip(&v).for_each(|((g, p), v)| g[0] -= p[0] * v);
                let u = r.solve(&lanes(&goals), w, None).0;
                let change = v.iter().enumerate().map(|(l, v)| (1.0 - u[l] - v).abs()).fold(0.0, f64::max);
                v.iter_mut().enumerate().for_each(|(l, v)| *v = 1.0 - u[l]);
                if change < 1e-13 { break }
            }
            v
        }).collect();
        all.iter().zip(solved.concat()).for_each(|(&a, v)| g.w[a * TARGET + s - a] = v);
    }
    g.get(0, 0)
}
