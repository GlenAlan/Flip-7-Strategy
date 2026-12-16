//! Certificate for solo play in Model S.
//!
//! Model S, written here from the rules and not from the solver: one player, the full
//! 94-card deck at the start of every round. Hit draws a card uniformly from what is
//! left. A new number joins the hand; seven different numbers end the round at once
//! with 15 extra points. A number already held is cancelled by a held Second Chance
//! (both leave the hand and the duplicate goes back into the deck) or else busts the
//! round for 0. A modifier joins the hand. A Second Chance is kept, or discarded if one
//! is already held. A Freeze makes you stay. A Flip Three makes you take three cards
//! (stopping early on a bust or a seventh number); a Freeze among them makes you stay
//! after them, and a Flip Three among them is set aside with no effect. You may stay
//! whenever you hold anything. The score is the sum of the numbers, doubled by `x2`,
//! plus the `+` modifiers, plus the bonus.
//!
//! `R(t)` is the expected number of rounds to reach 200 from a total `t` with perfect
//! play: `R(t) = 1 + min over strategies of E[R(t + X)]`, `R(t) = 0` from 200, with `X`
//! the round score. A scoreless round returns to `t`.
//!
//! **The certificate.** From `t = 199` down, with enclosures of every `R(t')` for
//! `t' > t` already proved: take a box around the solver's value of `R(t)`, evaluate the
//! round in interval arithmetic with the scoreless leaf taken from the box, and check
//! that `1 +` the result lies inside the box. The round value never decreases when a
//! leaf increases, so `r -> 1 + (round value with scoreless leaf r)` maps the box into
//! itself, and it is a contraction (whatever you do, a round scores with positive
//! probability), so its unique fixed point `R(t)` lies in the box and in the result.

use std::time::Instant;

use crate::iv::{Acc, Iv};

const TARGET: usize = 200;
const BONUS: u32 = 15;
/// Seven largest numbers doubled, every `+` modifier, the bonus.
const MAX_SCORE: usize = 2 * 63 + 30 + 15;
const UNSET: Iv = Iv { lo: f64::NAN, hi: f64::NAN };

const fn copies(c: usize) -> u32 {
    if c == 0 { 1 } else { c as u32 }
}

/// Model S positions and their values for one round.
struct Model {
    /// Index of each number mask with at most six bits.
    rank: Vec<u32>,
    nsum: Vec<u32>,
    plus: [u32; 64],
    /// Choices: hand, modifiers, Second Chances drawn, one held, Flip Threes drawn.
    choice: Vec<Iv>,
    /// Inside a Flip Three: the same, with (cards left, Freezes waiting).
    inside: Vec<Iv>,
    /// Value of ending the round with score `x`.
    leaf: Vec<Iv>,
}

fn kz(k: u8, z: u8) -> usize {
    match (k, z) {
        (3, 0) => 0,
        (2, 0) => 1,
        (2, 1) => 2,
        (1, 0) => 3,
        (1, 1) => 4,
        (1, 2) => 5,
        _ => unreachable!("{k} cards left with {z} Freezes"),
    }
}

impl Model {
    fn new() -> Self {
        let mut rank = vec![u32::MAX; 1 << 13];
        let mut r = 0;
        for (n, slot) in rank.iter_mut().enumerate() {
            if (n as u32).count_ones() <= 6 {
                *slot = r;
                r += 1;
            }
        }
        let nsum = (0..1u32 << 13).map(|n| (0..13).filter(|c| n >> c & 1 == 1).sum()).collect();
        let mut plus = [0u32; 64];
        for (m, p) in plus.iter_mut().enumerate() {
            *p = (0..5).filter(|j| m >> j & 1 == 1).map(|j| 2 * (j as u32 + 1)).sum();
        }
        let size = r as usize * 64 * 4 * 2 * 4;
        Model { rank, nsum, plus, choice: vec![UNSET; size], inside: vec![UNSET; size * 6], leaf: vec![Iv::ZERO; MAX_SCORE + 1] }
    }

    fn score(&self, n: u16, m: u8) -> u32 {
        let s = self.nsum[n as usize] * if m & 32 != 0 { 2 } else { 1 };
        s + self.plus[(m & 31) as usize] + if n.count_ones() == 7 { BONUS } else { 0 }
    }

    fn end(&self, n: u16, m: u8) -> Iv {
        self.leaf[self.score(n, m) as usize]
    }

    fn key(&self, n: u16, m: u8, h: u8, d: u8, f: u8) -> usize {
        (((self.rank[n as usize] as usize * 64 + m as usize) * 4 + d as usize) * 2 + h as usize) * 4 + f as usize
    }

    /// A choice: hit or stay (staying needs something in front of you).
    fn choose(&mut self, n: u16, m: u8, h: u8, d: u8, f: u8) -> Iv {
        let key = self.key(n, m, h, d, f);
        let v = self.choice[key];
        if !v.lo.is_nan() {
            return v;
        }
        let hit = self.draw(n, m, h, d, f, 0, 0);
        let v = if n == 0 && m == 0 && h == 0 { hit } else { hit.min(self.end(n, m)) };
        self.choice[key] = v;
        v
    }

    /// Inside a Flip Three with `k` cards still to take and `z` Freezes waiting.
    #[allow(clippy::too_many_arguments)]
    fn flip(&mut self, n: u16, m: u8, h: u8, d: u8, f: u8, k: u8, z: u8) -> Iv {
        let key = self.key(n, m, h, d, f) * 6 + kz(k, z);
        let v = self.inside[key];
        if !v.lo.is_nan() {
            return v;
        }
        let v = self.draw(n, m, h, d, f, k, z);
        self.inside[key] = v;
        v
    }

    /// Where you are after a card that did not end the round, drawn with `k` cards to
    /// take (0 for a hit at a choice).
    #[allow(clippy::too_many_arguments)]
    fn after(&mut self, n: u16, m: u8, h: u8, d: u8, f: u8, k: u8, z: u8) -> Iv {
        if k <= 1 {
            if z > 0 { self.end(n, m) } else { self.choose(n, m, h, d, f) }
        } else {
            self.flip(n, m, h, d, f, k - 1, z)
        }
    }

    /// Expected value of drawing one card. The deck: every number not held in full
    /// (a cancelled duplicate went back), one less of each number held, the modifiers
    /// not held, the Second Chances, Flip Threes and Freezes not yet drawn.
    #[allow(clippy::too_many_arguments)]
    fn draw(&mut self, n: u16, m: u8, h: u8, d: u8, f: u8, k: u8, z: u8) -> Iv {
        let held = n.count_ones();
        let mut acc = Acc::default();
        let mut cards = 0u32;
        for c in 0..13 {
            let bit = 1u16 << c;
            if n & bit != 0 {
                let w = copies(c) - 1;
                if w > 0 {
                    let v = if h == 1 { self.after(n, m, 0, d, f, k, z) } else { self.leaf[0] };
                    acc.add(w, v);
                    cards += w;
                }
            } else {
                let w = copies(c);
                let n2 = n | bit;
                let v = if held + 1 == 7 { self.end(n2, m) } else { self.after(n2, m, h, d, f, k, z) };
                acc.add(w, v);
                cards += w;
            }
        }
        for j in 0..6 {
            if m >> j & 1 == 0 {
                let v = self.after(n, m | 1 << j, h, d, f, k, z);
                acc.add(1, v);
                cards += 1;
            }
        }
        let w = 3 - d as u32;
        if w > 0 {
            let v = self.after(n, m, 1, d + 1, f, k, z);
            acc.add(w, v);
            cards += w;
        }
        let w = 3 - z as u32;
        if w > 0 {
            let v = if k == 0 { self.end(n, m) } else { self.after(n, m, h, d, f, k, z + 1) };
            acc.add(w, v);
            cards += w;
        }
        let w = 3 - f as u32;
        if w > 0 {
            let v = if k == 0 { self.flip(n, m, h, d, f + 1, 3, 0) } else { self.after(n, m, h, d, f + 1, k, z) };
            acc.add(w, v);
            cards += w;
        }
        acc.div(cards)
    }

    /// The best expected leaf value of a round (minimised: leaves are rounds to go).
    fn round(&mut self, leaf: &[Iv]) -> Iv {
        self.leaf.copy_from_slice(leaf);
        self.choice.fill(UNSET);
        self.inside.fill(UNSET);
        self.choose(0, 0, 0, 0, 0)
    }
}

pub struct Cert {
    /// Enclosure of `R(t)` for `t` below 200.
    pub rounds: Vec<Iv>,
    /// The solver's values.
    pub guess: Vec<f64>,
    pub passes: u64,
    pub retries: u64,
}

pub fn certify(log: &mut dyn FnMut(&str)) -> Cert {
    let t0 = Instant::now();
    let guess = {
        let mut round = sim_solver::solo::SoloRound::new(sim_solver::solo::SoloDeck::full());
        sim_solver::solo::solve_game(&mut round, TARGET as u32, None, &mut |_, _| {}).rounds
    };
    log(&format!("  solver's values computed in {:.0?}", t0.elapsed()));
    // The recursion goes about 30 calls deep; give it room.
    let (tx, rx) = std::sync::mpsc::channel::<String>();
    let g = guess.clone();
    let h = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let mut model = Model::new();
            let mut r = vec![Iv::ZERO; TARGET + MAX_SCORE + 1];
            let (mut passes, mut retries) = (0u64, 0u64);
            let mut widest = 0.0f64;
            let mut leaf = vec![Iv::ZERO; MAX_SCORE + 1];
            for t in (0..TARGET).rev() {
                let mut rad = widest + 1e-12;
                loop {
                    let bx = Iv::around(g[t], rad);
                    leaf[0] = bx;
                    for (x, l) in leaf.iter_mut().enumerate().skip(1) {
                        *l = r[t + x];
                    }
                    let img = model.round(&leaf).one_plus();
                    passes += 1;
                    if img.inside(bx) {
                        r[t] = img;
                        widest = widest.max(0.5 * img.width());
                        break;
                    }
                    retries += 1;
                    assert!(retries < 400, "no box found at {t}: {img:?} around {}", g[t]);
                    rad = rad * 8.0 + img.width();
                }
                if t % 20 == 0 {
                    let _ = tx.send(format!("  total {t:>3}: {passes} passes, {retries} retries, widest half-width {widest:.2e}"));
                }
            }
            r.truncate(TARGET);
            (r, passes, retries)
        })
        .expect("spawn the solo checker");
    for line in rx {
        log(&format!("{line}, {:.0?}", t0.elapsed()));
    }
    let (rounds, passes, retries) = h.join().expect("solo checker panicked");
    Cert { rounds, guess, passes, retries }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With leaf value = round score, the round is the points-per-round problem; its
    /// optimum with the full solo deck must lie in the enclosure, and the enclosure must
    /// be narrow.
    #[test]
    #[ignore = "slow outside release builds: cargo test --release -p sim-certify -- --ignored"]
    fn scores_are_enclosed() {
        let mut model = Model::new();
        // Maximising points = minimising (BIG - score).
        let big = 1000.0;
        let leaf: Vec<Iv> = (0..=MAX_SCORE).map(|x| Iv::point(big - x as f64)).collect();
        let v = model.round(&leaf);
        assert!(v.width() < 1e-9, "{v:?}");
        // Points per round in Model S lies between the plain Model R value (22.23) and a
        // little above it: Flip Three and Freeze change it, but not by much.
        let pts = big - 0.5 * (v.lo + v.hi);
        assert!(pts > 15.0 && pts < 30.0, "{pts}");
    }

    /// The independent Model S evaluator agrees with the solver's round on arbitrary
    /// positive leaf values (the solver maximises minus the leaf).
    #[test]
    #[ignore = "slow outside release builds: cargo test --release -p sim-certify -- --ignored"]
    fn agrees_with_the_solver() {
        use sim_solver::duel::Vs;
        use sim_solver::solo::{SoloDeck, SoloRound};
        let mut sr = SoloRound::new(SoloDeck::full());
        assert_eq!(sr.max_score as usize, MAX_SCORE);
        let vals: Vec<f64> = (0..=MAX_SCORE).map(|x| 5.0 + ((x * 7919) % 1009) as f64 / 101.0).collect();
        let sleaf: Vec<Vs> = vals.iter().map(|&v| Vs { v: -v, s: 0.0 }).collect();
        let want = -sr.solve(&sleaf, None).v;
        drop(sr);
        let mut model = Model::new();
        let leaf: Vec<Iv> = vals.iter().map(|&v| Iv::point(v)).collect();
        let got = model.round(&leaf);
        println!("solver {want:.15}  enclosure [{:.15}, {:.15}]", got.lo, got.hi);
        assert!(got.lo - 1e-12 <= want && want <= got.hi + 1e-12, "{want} vs {got:?}");
    }
}
