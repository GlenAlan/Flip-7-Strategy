//! A many-player game approximately solved through an empirical meta-game.
//!
//! Take a library of strategies. For every table that can be made from them (a
//! multiset of `n` strategies), measure each strategy's win share by simulation. That
//! defines a symmetric `n`-player game whose moves are the library's strategies. A
//! mixed strategy `x` (a probability for each library strategy) is played by drawing
//! every opponent independently from `x`. The *gain* of strategy `i` against `x` is
//! its expected win share against three opponents drawn from `x`, minus the fair
//! share `1/n`; at a symmetric equilibrium no strategy in the library gains anything.
//! New strategies tuned against the equilibrium are added and the game re-solved
//! (the "double oracle" loop), until nothing found gains more than the noise.

use std::collections::HashMap;

use sim_engine::Config;

use crate::{AnyStrategy, Runner, win_share};

/// All multisets of size `k` from `0..m`, as sorted index lists, in a fixed order.
pub fn multisets(m: usize, k: usize) -> Vec<Vec<usize>> {
    fn rec(m: usize, k: usize, from: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in from..m {
            cur.push(i);
            rec(m, k, i, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    rec(m, k, 0, &mut Vec::new(), &mut out);
    out
}

/// Chance that `k` independent draws from `x` give exactly the multiset `m`.
pub fn multiset_prob(m: &[usize], x: &[f64]) -> f64 {
    let mut p = 1.0;
    let mut fact = 1.0;
    for (i, &s) in m.iter().enumerate() {
        p *= x[s];
        fact *= (i + 1) as f64;
    }
    // Divide by the factorial of each repeat count.
    let mut i = 0;
    while i < m.len() {
        let mut j = i;
        while j < m.len() && m[j] == m[i] {
            j += 1;
        }
        for c in 1..=(j - i) {
            fact /= c as f64;
        }
        i = j;
    }
    p * fact
}

/// Win share of every strategy at one table: each seat's share averaged over the seats
/// a strategy holds, with the table rotated through every seat (`games` per rotation).
pub fn play_table(run: Runner, cfg: Config, strats: &[AnyStrategy], table: &[usize], seed: u32, games: u64) -> HashMap<usize, f64> {
    let n = table.len();
    let mut sum: HashMap<usize, (f64, f64)> = HashMap::new();
    for r in 0..n {
        let seats: Vec<usize> = (0..n).map(|s| table[(s + r) % n]).collect();
        let list: Vec<AnyStrategy> = seats.iter().map(|&i| strats[i].clone()).collect();
        let stats = run.run(cfg, &list, seed, r as u64 * games, games);
        for (s, &i) in seats.iter().enumerate() {
            let e = sum.entry(i).or_default();
            e.0 += win_share(&stats, s);
            e.1 += 1.0;
        }
    }
    sum.into_iter().map(|(i, (v, c))| (i, v / c)).collect()
}

/// The meta-game over a growing library.
pub struct MetaGame {
    pub players: usize,
    pub names: Vec<String>,
    pub strats: Vec<AnyStrategy>,
    /// Measured tables: sorted strategy indices -> each member's win share.
    pub tables: HashMap<Vec<usize>, HashMap<usize, f64>>,
}

impl MetaGame {
    pub fn new(players: usize) -> Self {
        MetaGame { players, names: Vec::new(), strats: Vec::new(), tables: HashMap::new() }
    }

    pub fn add(&mut self, name: impl Into<String>, s: AnyStrategy) -> usize {
        self.names.push(name.into());
        self.strats.push(s);
        self.strats.len() - 1
    }

    /// Measure every table not measured yet. Returns how many were played.
    pub fn fill(&mut self, run: Runner, seed: u32, games: u64, log: &mut dyn FnMut(&str)) -> usize {
        let cfg = Config::new(self.players);
        let todo: Vec<Vec<usize>> =
            multisets(self.strats.len(), self.players).into_iter().filter(|t| !self.tables.contains_key(t)).collect();
        for (k, t) in todo.iter().enumerate() {
            let r = play_table(run, cfg, &self.strats, t, seed, games);
            self.tables.insert(t.clone(), r);
            if (k + 1) % 200 == 0 {
                log(&format!("  {} of {} tables", k + 1, todo.len()));
            }
        }
        todo.len()
    }

    /// Strategy `i`'s share against the opponents `opp` (sorted).
    pub fn share(&self, i: usize, opp: &[usize]) -> f64 {
        let mut t = opp.to_vec();
        t.push(i);
        t.sort_unstable();
        self.tables[&t][&i]
    }

    /// Every opponent multiset, and each library strategy's share against each.
    pub fn matrix(&self) -> (Vec<Vec<usize>>, Vec<Vec<f64>>) {
        let k = self.strats.len();
        let ms = multisets(k, self.players - 1);
        let u = (0..k).map(|i| ms.iter().map(|m| self.share(i, m)).collect()).collect();
        (ms, u)
    }

    /// Expected share of each library strategy against opponents drawn from `x`.
    pub fn values(&self, x: &[f64]) -> Vec<f64> {
        let (ms, u) = self.matrix();
        values_with(&ms, &u, x)
    }

    /// Largest gain of any library strategy over the mix's own value against `x`.
    pub fn exploitability(&self, x: &[f64]) -> f64 {
        let (ms, u) = self.matrix();
        exploitability_with(&ms, &u, x)
    }

    /// An approximate symmetric equilibrium: exponential-weights dynamics from several
    /// starts (averaging the later iterates), keeping the mix that the library exploits
    /// least.
    pub fn solve(&self) -> Vec<f64> {
        let k = self.strats.len();
        let (ms, u) = self.matrix();
        let mut starts: Vec<Vec<f64>> = vec![vec![1.0 / k as f64; k]];
        for i in 0..k {
            let mut x = vec![0.2 / k as f64; k];
            x[i] += 0.8;
            starts.push(x);
        }
        // Optimistic exponential weights (each step uses 2 v_t - v_(t-1)), which settles
        // where plain exponential weights cycles; the least exploitable iterate is kept.
        let mut best: Option<(f64, Vec<f64>)> = None;
        for mut x in starts {
            let mut prev = values_with(&ms, &u, &x);
            for t in 0..10_000 {
                let v = values_with(&ms, &u, &x);
                let own: f64 = v.iter().zip(&x).map(|(a, b)| a * b).sum();
                if t % 50 == 0 {
                    let e = v.iter().cloned().fold(f64::MIN, f64::max) - own;
                    if best.as_ref().is_none_or(|(b, _)| e < *b) {
                        best = Some((e, x.clone()));
                    }
                }
                let eta = 20.0;
                let mut z = 0.0;
                for i in 0..k {
                    x[i] = (x[i] * (eta * (2.0 * v[i] - prev[i] - own)).exp()).max(1e-300);
                    z += x[i];
                }
                for xi in x.iter_mut() {
                    *xi /= z;
                }
                prev = v;
            }
            let e = exploitability_with(&ms, &u, &x);
            if best.as_ref().is_none_or(|(b, _)| e < *b) {
                best = Some((e, x));
            }
        }
        let mut x = best.expect("at least one start").1;
        // Drop strategies with negligible weight.
        for xi in x.iter_mut() {
            if *xi < 1e-4 {
                *xi = 0.0;
            }
        }
        let z: f64 = x.iter().sum();
        x.iter().map(|v| v / z).collect()
    }

    /// The opponent multisets that matter under `x` (probability above `min`), with
    /// their probabilities.
    pub fn opponents(&self, x: &[f64], min: f64) -> Vec<(Vec<usize>, f64)> {
        multisets(self.strats.len(), self.players - 1)
            .into_iter()
            .map(|m| {
                let p = multiset_prob(&m, x);
                (m, p)
            })
            .filter(|(_, p)| *p > min)
            .collect()
    }
}

fn values_with(ms: &[Vec<usize>], u: &[Vec<f64>], x: &[f64]) -> Vec<f64> {
    let probs: Vec<f64> = ms.iter().map(|m| multiset_prob(m, x)).collect();
    u.iter().map(|row| row.iter().zip(&probs).map(|(a, p)| a * p).sum()).collect()
}

fn exploitability_with(ms: &[Vec<usize>], u: &[Vec<f64>], x: &[f64]) -> f64 {
    let v = values_with(ms, u, x);
    let own: f64 = v.iter().zip(x).map(|(a, b)| a * b).sum();
    v.iter().cloned().fold(f64::MIN, f64::max) - own
}

/// Win share of `cand` against opponents drawn from `x`: each likely opponent multiset
/// is played as a table, `cand` rotated through every seat. Probabilities below `min`
/// are dropped and the rest renormalised.
#[allow(clippy::too_many_arguments)]
pub fn share_vs_mix(
    run: Runner,
    cfg: Config,
    cand: &AnyStrategy,
    lib: &[AnyStrategy],
    opps: &[(Vec<usize>, f64)],
    seed: u32,
    games: u64,
) -> f64 {
    let mut strats = lib.to_vec();
    strats.push(cand.clone());
    let me = strats.len() - 1;
    let z: f64 = opps.iter().map(|(_, p)| p).sum();
    let mut total = 0.0;
    for (m, p) in opps {
        let mut t = m.clone();
        t.push(me);
        let r = play_table(run, cfg, &strats, &t, seed, games);
        total += p / z * r[&me];
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multisets_count_and_probabilities_sum_to_one() {
        let ms = multisets(5, 3);
        assert_eq!(ms.len(), 35);
        let x = [0.1, 0.2, 0.3, 0.15, 0.25];
        let total: f64 = ms.iter().map(|m| multiset_prob(m, &x)).sum();
        assert!((total - 1.0).abs() < 1e-12, "{total}");
        assert!((multiset_prob(&[1, 1, 2], &x) - 3.0 * 0.2 * 0.2 * 0.3).abs() < 1e-15);
    }

    /// A rock-paper-scissors-like two-player meta-game has the uniform mix as its only
    /// symmetric equilibrium; the solver should find it.
    #[test]
    fn solves_a_cyclic_game() {
        let mut g = MetaGame::new(2);
        for name in ["r", "p", "s"] {
            g.add(name, crate::AnyStrategy::Spec(sim_engine::StrategySpec::Random { hit_chance: 0.5 }));
        }
        let beats = |a: usize, b: usize| (b + 1) % 3 == a;
        for t in multisets(3, 2) {
            let (a, b) = (t[0], t[1]);
            let mut r = HashMap::new();
            if a == b {
                r.insert(a, 0.5);
            } else {
                r.insert(a, if beats(a, b) { 0.7 } else { 0.3 });
                r.insert(b, if beats(b, a) { 0.7 } else { 0.3 });
            }
            g.tables.insert(t, r);
        }
        let x = g.solve();
        for v in &x {
            assert!((v - 1.0 / 3.0).abs() < 0.02, "{x:?}");
        }
        assert!(g.exploitability(&x) < 0.005);
    }
}
