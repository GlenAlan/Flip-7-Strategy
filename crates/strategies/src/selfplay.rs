//! Self-play with learned value functions.
//!
//! Two value functions estimate the chance of winning the game from the totals after a
//! round:
//! - [`crate::WinModel`], a smoothed table over (your total, best opponent's total). The
//!   win-aware tables are solved from it, so self-play is: measure the model from games
//!   where everyone plays the current tables, solve new tables, repeat (see the CLI's
//!   `selfplay` command).
//! - [`ValueNet`], a small neural network that also sees the second and third best
//!   opponents, trained on round-end snapshots ([`SampleRecorder`]) from self-play games.
//!   [`crate::Smart`] can use it in place of the table (see [`crate::Smart::with_net`]).

use rayon::prelude::*;
use sim_engine::{Event, Observer, State};

use crate::Merge;

/// One round-end snapshot from one seat: its total, the three best other totals
/// (descending, 0 if fewer players), and its eventual share of the win.
#[derive(Clone, Copy, Debug, Default)]
pub struct Sample {
    pub mine: u16,
    pub opps: [u16; 3],
    pub win: f32,
}

/// Records [`Sample`]s after every round that does not end the game.
#[derive(Clone, Debug, Default)]
pub struct SampleRecorder {
    pending: Vec<(u16, [u16; 3], u8)>,
    pub samples: Vec<Sample>,
}

impl Observer for SampleRecorder {
    fn on(&mut self, st: &State, ev: Event) {
        let n = st.cfg.n();
        let tot = |i: usize| st.players[i].total;
        match ev {
            Event::RoundEnd => {
                if (0..n).map(tot).max().unwrap_or(0) >= st.cfg.target {
                    return;
                }
                for i in 0..n {
                    let mut others: Vec<u32> = (0..n).filter(|&j| j != i).map(tot).collect();
                    others.sort_unstable_by(|a, b| b.cmp(a));
                    let mut opps = [0u16; 3];
                    for (o, v) in opps.iter_mut().zip(&others) {
                        *o = *v as u16;
                    }
                    self.pending.push((tot(i) as u16, opps, i as u8));
                }
            }
            Event::GameEnd => {
                let best = (0..n).map(tot).max().unwrap_or(0);
                let k = (0..n).filter(|&i| tot(i) == best).count() as f32;
                for &(mine, opps, seat) in &self.pending {
                    let win = if tot(seat as usize) == best { 1.0 / k } else { 0.0 };
                    self.samples.push(Sample { mine, opps, win });
                }
                self.pending.clear();
            }
            _ => {}
        }
    }
}

impl Merge for SampleRecorder {
    fn merge(&mut self, mut o: Self) {
        self.samples.append(&mut o.samples);
    }
}

const IN: usize = 6;
const H: usize = 32;
/// Weights per layer: H*IN + H, H*H + H, H + 1.
const PARAMS: usize = H * IN + H + H * H + H + H + 1;

/// Win chance from the totals after a round: a 6-32-32-1 network (tanh, sigmoid out).
#[derive(Clone, Debug, PartialEq)]
pub struct ValueNet {
    pub target: u32,
    w: Vec<f32>,
}

#[inline]
fn features(target: u32, mine: f32, opps: [f32; 3]) -> [f32; IN] {
    let t = target as f32;
    [mine / t, opps[0] / t, opps[1] / t, opps[2] / t, (mine - opps[0]) / 50.0, (mine.max(opps[0]) - t) / 50.0]
}

/// Activations of one forward pass.
struct Pass {
    x: [f32; IN],
    h1: [f32; H],
    h2: [f32; H],
    out: f32,
}

impl ValueNet {
    fn new(target: u32, seed: u64) -> Self {
        // Small random weights (xorshift), zero biases.
        let mut s = seed | 1;
        let mut rnd = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            ((s >> 11) as f64 / (1u64 << 53) as f64 * 2.0 - 1.0) as f32
        };
        let mut w = vec![0.0f32; PARAMS];
        let (a, b, c) = (H * IN, H * IN + H, H * IN + H + H * H);
        for (i, x) in w.iter_mut().enumerate() {
            *x = if i < a {
                rnd() * (1.0 / IN as f32).sqrt() * 1.7
            } else if (b..c).contains(&i) || (c + H..c + 2 * H).contains(&i) {
                rnd() * (1.0 / H as f32).sqrt() * 1.7
            } else {
                0.0
            };
        }
        ValueNet { target, w }
    }

    #[inline]
    fn forward(&self, x: [f32; IN]) -> Pass {
        let w = &self.w;
        let (b1, w2, b2, w3, b3) = (H * IN, H * IN + H, H * IN + H + H * H, H * IN + 2 * H + H * H, PARAMS - 1);
        let mut h1 = [0.0f32; H];
        for (j, h) in h1.iter_mut().enumerate() {
            let mut a = w[b1 + j];
            for i in 0..IN {
                a += w[j * IN + i] * x[i];
            }
            *h = a.tanh();
        }
        let mut h2 = [0.0f32; H];
        for (j, h) in h2.iter_mut().enumerate() {
            let mut a = w[b2 + j];
            for i in 0..H {
                a += w[w2 + j * H + i] * h1[i];
            }
            *h = a.tanh();
        }
        let mut z = w[b3];
        for i in 0..H {
            z += w[w3 + i] * h2[i];
        }
        Pass { x, h1, h2, out: 1.0 / (1.0 + (-z).exp()) }
    }

    /// Adds the gradient of the log loss for target `y` to `g`.
    fn backward(&self, p: &Pass, y: f32, g: &mut [f32]) {
        let w = &self.w;
        let (b1, w2, b2, w3, b3) = (H * IN, H * IN + H, H * IN + H + H * H, H * IN + 2 * H + H * H, PARAMS - 1);
        let dz = p.out - y;
        g[b3] += dz;
        let mut d2 = [0.0f32; H];
        for i in 0..H {
            g[w3 + i] += dz * p.h2[i];
            d2[i] = dz * w[w3 + i] * (1.0 - p.h2[i] * p.h2[i]);
        }
        let mut d1 = [0.0f32; H];
        for j in 0..H {
            g[b2 + j] += d2[j];
            for i in 0..H {
                g[w2 + j * H + i] += d2[j] * p.h1[i];
                d1[i] += d2[j] * w[w2 + j * H + i];
            }
        }
        for i in 0..H {
            let d = d1[i] * (1.0 - p.h1[i] * p.h1[i]);
            g[b1 + i] += d;
            for k in 0..IN {
                g[i * IN + k] += d * p.x[k];
            }
        }
    }

    fn raw(&self, mine: f32, opps: [f32; 3]) -> f32 {
        self.forward(features(self.target, mine, opps)).out
    }

    /// Chance to win if, after this round, you have `mine` and the others `opps` (any
    /// order, any number). Reaching the target ends the game: the higher total wins.
    pub fn value(&self, mine: f64, opps: &[f64]) -> f64 {
        let t = self.target as f64;
        let best = opps.iter().copied().fold(0.0, f64::max);
        if mine >= t || best >= t {
            if mine < best || mine < t {
                return 0.0;
            }
            let ties = opps.iter().filter(|&&o| o == mine).count() as f64;
            return 1.0 / (1.0 + ties);
        }
        let mut top = [0.0f32; 3];
        let mut sorted: Vec<f64> = opps.to_vec();
        sorted.sort_unstable_by(|a, b| b.total_cmp(a));
        for (o, v) in top.iter_mut().zip(&sorted) {
            *o = *v as f32;
        }
        self.raw(mine as f32, top) as f64
    }

    /// Fill `out` (resized to [`sim_solver::MAX_POINTS`]) with the utility of scoring
    /// `p` points this round: the win chance at `total + p` against the others' `opps`.
    pub fn utility_into(&self, total: u32, opps: &[f64], out: &mut Vec<f64>) {
        out.clear();
        out.extend((0..sim_solver::MAX_POINTS).map(|p| self.value((total as usize + p) as f64, opps)));
    }

    /// Mean log loss on `samples`.
    pub fn log_loss(&self, samples: &[Sample]) -> f64 {
        samples
            .par_iter()
            .map(|s| {
                let p = self.raw(s.mine as f32, s.opps.map(|o| o as f32)).clamp(1e-6, 1.0 - 1e-6) as f64;
                let y = s.win as f64;
                -(y * p.ln() + (1.0 - y) * (1.0 - p).ln())
            })
            .sum::<f64>()
            / samples.len() as f64
    }

    /// Train on `samples` with Adam (minibatches of 1024, gradients summed in parallel).
    pub fn train(target: u32, samples: &[Sample], epochs: usize, seed: u64, log: &mut dyn FnMut(&str)) -> Self {
        let mut net = ValueNet::new(target, seed);
        let (mut m, mut v) = (vec![0.0f32; PARAMS], vec![0.0f32; PARAMS]);
        let (b1, b2, eps) = (0.9f32, 0.999f32, 1e-8f32);
        let mut order: Vec<u32> = (0..samples.len() as u32).collect();
        let mut s = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        let mut step = 0i32;
        const BATCH: usize = 1024;
        for epoch in 0..epochs {
            // Shuffle (Fisher-Yates with xorshift).
            for i in (1..order.len()).rev() {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                order.swap(i, (s % (i as u64 + 1)) as usize);
            }
            let lr = 2e-3 * 0.5f32.powi(epoch as i32);
            for batch in order.chunks(BATCH) {
                let g = batch
                    .par_chunks(128)
                    .map(|part| {
                        let mut g = vec![0.0f32; PARAMS];
                        for &k in part {
                            let smp = samples[k as usize];
                            let x = features(target, smp.mine as f32, smp.opps.map(|o| o as f32));
                            let p = net.forward(x);
                            net.backward(&p, smp.win, &mut g);
                        }
                        g
                    })
                    .reduce(
                        || vec![0.0f32; PARAMS],
                        |mut a, b| {
                            for (x, y) in a.iter_mut().zip(&b) {
                                *x += y;
                            }
                            a
                        },
                    );
                step += 1;
                let scale = 1.0 / batch.len() as f32;
                let (c1, c2) = (1.0 - b1.powi(step), 1.0 - b2.powi(step));
                for i in 0..PARAMS {
                    let gi = g[i] * scale;
                    m[i] = b1 * m[i] + (1.0 - b1) * gi;
                    v[i] = b2 * v[i] + (1.0 - b2) * gi * gi;
                    net.w[i] -= lr * (m[i] / c1) / ((v[i] / c2).sqrt() + eps);
                }
            }
            log(&format!("epoch {}: log loss {:.5}", epoch + 1, net.log_loss(samples)));
        }
        net
    }

    /// Weights as little-endian f32 (after the target as u32).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.target.to_le_bytes().to_vec();
        for x in &self.w {
            b.extend(x.to_le_bytes());
        }
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 4 + 4 * PARAMS {
            return None;
        }
        let target = u32::from_le_bytes(b[..4].try_into().ok()?);
        let w = b[4..].chunks(4).map(|c| f32::from_le_bytes(c.try_into().unwrap())).collect();
        Some(ValueNet { target, w })
    }
}

/// Mean log loss of a (your total, best opponent) table model on `samples`.
pub fn table_log_loss(model: &crate::WinModel, samples: &[Sample]) -> f64 {
    samples
        .par_iter()
        .map(|s| {
            // The table is indexed by bucket; value() interpolates between bucket centres.
            let p = model.value(s.mine as f64, s.opps[0] as f64).clamp(1e-6, 1.0 - 1e-6);
            let y = s.win as f64;
            -(y * p.ln() + (1.0 - y) * (1.0 - p).ln())
        })
        .sum::<f64>()
        / samples.len() as f64
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The analytic gradient matches finite differences.
    #[test]
    fn gradient_matches_finite_differences() {
        let mut net = ValueNet::new(200, 7);
        for (i, w) in net.w.iter_mut().enumerate() {
            *w += ((i * 37 % 11) as f32 - 5.0) * 0.01;
        }
        let x = features(200, 120.0, [150.0, 90.0, 30.0]);
        let y = 0.25;
        let mut g = vec![0.0f32; PARAMS];
        let p = net.forward(x);
        net.backward(&p, y, &mut g);
        let loss = |n: &ValueNet| {
            let p = n.forward(x).out as f64;
            -(y as f64 * p.ln() + (1.0 - y as f64) * (1.0 - p).ln())
        };
        for i in (0..PARAMS).step_by(17) {
            let mut a = net.clone();
            let mut b = net.clone();
            a.w[i] += 1e-3;
            b.w[i] -= 1e-3;
            let num = (loss(&a) - loss(&b)) / 2e-3;
            assert!((num - g[i] as f64).abs() < 2e-3 * (1.0 + num.abs()), "weight {i}: {num} vs {}", g[i]);
        }
    }

    /// Learns a simple rule: you win when ahead of the best opponent.
    #[test]
    fn learns_who_is_ahead() {
        let mut samples = Vec::new();
        for _ in 0..100 {
            for mine in (0..200).step_by(7) {
                for best in (0..200).step_by(5) {
                    samples.push(Sample { mine, opps: [best, best / 2, 0], win: if mine > best { 1.0 } else { 0.0 } });
                }
            }
        }
        let net = ValueNet::train(200, &samples, 6, 3, &mut |_| {});
        assert!(net.value(150.0, &[100.0, 20.0]) > 0.8);
        assert!(net.value(60.0, &[140.0, 20.0]) < 0.2);
        assert_eq!(net.value(205.0, &[190.0]), 1.0);
        assert_eq!(net.value(205.0, &[205.0, 10.0]), 0.5);
    }
}
