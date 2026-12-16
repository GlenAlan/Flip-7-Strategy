//! The solo variant: reach the target in as few rounds as possible.
//!
//! One round is solved exactly in **Model S**, the real solo round with three
//! simplifications:
//! - every round starts from a full deck;
//! - a duplicate thrown away with a Second Chance goes back into the deck (as in the
//!   single-round model), so the search need not remember which one it was;
//! - a Flip Three drawn during a Flip Three is set aside with no effect.
//!
//! Otherwise the rules are the real ones for one player: a Freeze makes you stay; a
//! Flip Three makes you take three cards, any Freeze among them making you stay after
//! them; a second Second Chance is discarded; seven numbers end the round with the
//! bonus at once, even inside a Flip Three.
//!
//! The expected number of rounds from each total `t` then follows from the top down:
//! `R(t) = 1 + min over round strategies of E[R(t + X)]`, `R(t) = 0` from the target,
//! with `X` the round score. A scoreless round returns to `t`, so `R(t)` is a fixed
//! point, found by Newton's method (each pass carries the derivative in `R(t)`).
//!
//! State of a choice: numbers held (at most six), modifiers held, Second Chance held
//! and Second Chances drawn, Flip Threes drawn. Inside a Flip Three add the cards left
//! to take and the Freezes waiting. That is about 44 million positions, valued
//! level by level (most cards drawn first) with every transition computed on the fly.

use rayon::prelude::*;

use crate::duel::Vs;

/// Cards in a solo deck.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SoloDeck {
    /// Copies of each number 0..=12.
    pub numbers: [u8; 13],
    /// Modifiers present (bits: +2, +4, +6, +8, +10, x2).
    pub mods: u8,
    pub second_chances: u8,
    pub flip_threes: u8,
    pub freezes: u8,
}

impl SoloDeck {
    pub fn full() -> Self {
        let mut numbers = [0u8; 13];
        for (n, c) in numbers.iter_mut().enumerate() {
            *c = (n as u8).max(1);
        }
        SoloDeck { numbers, mods: 0x3f, second_chances: 3, flip_threes: 3, freezes: 3 }
    }
}

const PLUS: [u32; 5] = [2, 4, 6, 8, 10];
const X2: u8 = 1 << 5;
/// (cards left, Freezes waiting) of the stored positions inside a Flip Three; code 0
/// is a choice. Three cards left is only ever the start, valued on the fly.
const KZ: [(u8, u8); 6] = [(0, 0), (2, 0), (2, 1), (1, 0), (1, 1), (1, 2)];
const SUBS: usize = 5;

#[inline]
fn kz_code(k: u8, z: u8) -> usize {
    match (k, z) {
        (2, z) => 1 + z as usize,
        (1, z) => 3 + z as usize,
        _ => unreachable!("no stored position with {k} cards left and {z} Freezes"),
    }
}

/// Engine-style hand key: numbers in bits 0..13, modifiers in 13..19, Second Chance 19.
#[inline]
pub fn hand_key(numbers: u16, mods: u8, second_chance: bool) -> u32 {
    numbers as u32 | (mods as u32) << 13 | (second_chance as u32) << 19
}

/// Bits of a decision table over hand keys.
pub const KEY_WORDS: usize = (1 << 20) / 32;

struct Shared(*mut Vs);
unsafe impl Sync for Shared {}
unsafe impl Send for Shared {}

pub struct SoloRound {
    deck: SoloDeck,
    subsets: Vec<u16>,
    rank: Vec<u32>,
    /// Sum of the numbers in every mask (all 8192).
    nsum: Vec<u32>,
    bonus: [u32; 64],
    /// Position codes (`index << 3 | kz`) by level: (cards drawn) * 2 + (no Second
    /// Chance held), valued from the last level down.
    buckets: Vec<Vec<u32>>,
    cv: Vec<Vs>,
    sv: Vec<Vs>,
    pub max_score: u32,
}

impl SoloRound {
    pub fn new(deck: SoloDeck) -> Self {
        let mut subsets: Vec<u16> = (0..1u16 << 13).filter(|n| n.count_ones() <= 6).collect();
        subsets.sort_by_key(|n| (n.count_ones(), *n));
        let mut rank = vec![u32::MAX; 1 << 13];
        for (i, &n) in subsets.iter().enumerate() {
            rank[n as usize] = i as u32;
        }
        let nsum = (0..1u32 << 13).map(|n| (0..13).filter(|c| n >> c & 1 == 1).sum()).collect();
        let mut bonus = [0u32; 64];
        for (m, b) in bonus.iter_mut().enumerate() {
            *b = (0..5).filter(|j| m >> j & 1 == 1).map(|j| PLUS[j]).sum();
        }
        let mut r = SoloRound {
            deck,
            subsets,
            rank,
            nsum,
            bonus,
            buckets: Vec::new(),
            cv: Vec::new(),
            sv: Vec::new(),
            max_score: 0,
        };
        // Best possible: the seven largest numbers present, doubled, every modifier, bonus.
        let top: Vec<u32> = (0..13u32).rev().filter(|&c| deck.numbers[c as usize] > 0).take(7).collect();
        r.max_score = (top.iter().sum::<u32>() << 1) + r.bonus[(deck.mods & 0x1f) as usize] + 15;
        r.build_buckets();
        r.cv = vec![Vs::default(); r.subsets.len() * 64 * 32];
        r.sv = vec![Vs::default(); r.cv.len() * SUBS];
        r
    }

    #[inline]
    fn index(&self, r: u32, m: u8, d: u8, h: u8, f: u8) -> usize {
        ((r as usize * 64 + m as usize) * 8 + (d * 2 + h) as usize) * 4 + f as usize
    }

    fn build_buckets(&mut self) {
        let dk = self.deck;
        let mut buckets: Vec<Vec<u32>> = vec![Vec::new(); 2 * 24];
        for (r, &n) in self.subsets.iter().enumerate() {
            if (0..13).any(|c| n >> c & 1 == 1 && dk.numbers[c] == 0) {
                continue;
            }
            for m in 0..64u8 {
                if m & !dk.mods != 0 {
                    continue;
                }
                for d in 0..=dk.second_chances {
                    for h in 0..=(d > 0) as u8 {
                        for f in 0..=dk.flip_threes {
                            let idx = self.index(r as u32, m, d, h, f);
                            let base = n.count_ones() + m.count_ones() + d as u32 + f as u32;
                            for (code, &(k, z)) in KZ.iter().enumerate() {
                                // Inside a Flip Three at least one Flip Three was drawn.
                                if (k > 0 && f == 0) || z > dk.freezes {
                                    continue;
                                }
                                let level = (base + z as u32) as usize * 2 + (1 - h) as usize;
                                buckets[level].push((idx as u32) << 3 | code as u32);
                            }
                        }
                    }
                }
            }
        }
        self.buckets = buckets;
    }

    #[inline]
    fn score(&self, n: u16, m: u8) -> u32 {
        (self.nsum[n as usize] << (m & X2 != 0) as u32)
            + self.bonus[(m & 0x1f) as usize]
            + if n.count_ones() == 7 { 15 } else { 0 }
    }

    /// Expected value of one draw from a position with `k` cards left in a Flip Three
    /// (`k = 0`: a Hit from a choice), given every later position's value.
    #[allow(clippy::too_many_arguments)]
    #[inline]
    fn draw(&self, n: u16, m: u8, h: u8, d: u8, f: u8, z: u8, k: u8, cv: &[Vs], sv: &[Vs], leaf: &[Vs]) -> Vs {
        let dk = &self.deck;
        let held = n.count_ones();
        // Value after a card that does not end the round by itself.
        let after = |n2: u16, m2: u8, h2: u8, d2: u8, f2: u8, z2: u8| -> Vs {
            let r2 = self.rank[n2 as usize];
            if k == 0 || k == 1 {
                if z2 > 0 {
                    leaf[self.score(n2, m2) as usize]
                } else {
                    cv[self.index(r2, m2, d2, h2, f2)]
                }
            } else {
                sv[self.index(r2, m2, d2, h2, f2) * SUBS + kz_code(k - 1, z2) - 1]
            }
        };
        let mut acc = Vs::default();
        let mut cards = 0u32;
        let mut add = |w: u32, v: Vs| {
            acc.v += w as f64 * v.v;
            acc.s += w as f64 * v.s;
        };
        for (c, &copies) in dk.numbers.iter().enumerate() {
            let copies = copies as u32;
            if copies == 0 {
                continue;
            }
            let bit = 1u16 << c;
            if n & bit != 0 {
                let w = copies - 1;
                if w > 0 {
                    cards += w;
                    add(w, if h == 1 { after(n, m, 0, d, f, z) } else { leaf[0] });
                }
            } else {
                cards += copies;
                let n2 = n | bit;
                add(copies, if held + 1 == 7 { leaf[self.score(n2, m) as usize] } else { after(n2, m, h, d, f, z) });
            }
        }
        for j in 0..6 {
            let bit = 1u8 << j;
            if dk.mods & bit != 0 && m & bit == 0 {
                cards += 1;
                add(1, after(n, m | bit, h, d, f, z));
            }
        }
        let sc = (dk.second_chances - d) as u32;
        if sc > 0 {
            cards += sc;
            add(sc, after(n, m, 1, d + 1, f, z));
        }
        let fz = (dk.freezes - z) as u32;
        if fz > 0 {
            cards += fz;
            add(fz, if k == 0 { leaf[self.score(n, m) as usize] } else { after(n, m, h, d, f, z + 1) });
        }
        let ft = (dk.flip_threes - f) as u32;
        if ft > 0 {
            cards += ft;
            let v = if k == 0 { self.draw(n, m, h, d, f + 1, 0, 3, cv, sv, leaf) } else { after(n, m, h, d, f + 1, z) };
            add(ft, v);
        }
        if cards == 0 {
            // Out of cards (only in tiny test decks): the round ends as a stay.
            return leaf[self.score(n, m) as usize];
        }
        Vs { v: acc.v / cards as f64, s: acc.s / cards as f64 }
    }

    #[inline]
    fn decode(&self, idx: usize) -> (u16, u8, u8, u8, u8) {
        let f = (idx & 3) as u8;
        let dh = (idx >> 2 & 7) as u8;
        let m = (idx >> 5 & 63) as u8;
        let r = idx >> 11;
        (self.subsets[r], m, dh & 1, dh >> 1, f)
    }

    /// (Hit, Stay) at choice position `idx` (Stay = Hit when staying is not allowed).
    fn actions(&self, idx: usize, leaf: &[Vs]) -> (Vs, Vs, bool) {
        let (n, m, h, d, f) = self.decode(idx);
        let hit = self.draw(n, m, h, d, f, 0, 0, &self.cv, &self.sv, leaf);
        let can_stay = n != 0 || m != 0 || h == 1;
        let stay = if can_stay { leaf[self.score(n, m) as usize] } else { hit };
        (hit, stay, can_stay)
    }

    /// Values every position for round-score utility `leaf[x]` (`x` up to
    /// [`Self::max_score`]); returns the value at the start of a round. With `rule`,
    /// Hit/Stay follows `rule(hand key)` (`true` = Hit) wherever staying is allowed;
    /// otherwise the better action, staying on ties.
    pub fn solve(&mut self, leaf: &[Vs], rule: Option<&(dyn Fn(u32) -> bool + Sync)>) -> Vs {
        assert!(leaf.len() > self.max_score as usize, "leaf values up to the best score");
        let cvp = Shared(self.cv.as_mut_ptr());
        let svp = Shared(self.sv.as_mut_ptr());
        for b in self.buckets.iter().rev() {
            let this = &*self;
            let (cvp, svp) = (&cvp, &svp);
            b.par_iter().with_min_len(4096).for_each(|&code| {
                let idx = (code >> 3) as usize;
                let kz = (code & 7) as usize;
                // SAFETY: every position is written once per pass, by the only task
                // holding its code; reads only touch positions of earlier buckets, which
                // no task is writing (every transition draws a card, or uses up the
                // Second Chance, so it leads to an earlier bucket).
                let (cv, sv) = unsafe {
                    (std::slice::from_raw_parts(cvp.0, this.cv.len()), std::slice::from_raw_parts(svp.0, this.sv.len()))
                };
                let (n, m, h, d, f) = this.decode(idx);
                let v = if kz == 0 {
                    let hit = this.draw(n, m, h, d, f, 0, 0, cv, sv, leaf);
                    if n == 0 && m == 0 && h == 0 {
                        hit
                    } else {
                        let stay = leaf[this.score(n, m) as usize];
                        let take = match rule {
                            Some(r) => r(hand_key(n, m, h == 1)),
                            None => hit.v > stay.v,
                        };
                        if take { hit } else { stay }
                    }
                } else {
                    let (k, z) = KZ[kz];
                    this.draw(n, m, h, d, f, z, k, cv, sv, leaf)
                };
                unsafe {
                    if kz == 0 {
                        *cvp.0.add(idx) = v;
                    } else {
                        *svp.0.add(idx * SUBS + kz - 1) = v;
                    }
                }
            });
        }
        self.cv[self.index(0, 0, 0, 0, 0)]
    }

    /// After [`Self::solve`]: (Hit, Stay) for hand `key` holding only these cards (no
    /// Second Chance used or discarded, no Flip Three drawn), or `None` if the hand
    /// cannot occur.
    pub fn action_values(&self, key: u32, leaf: &[Vs]) -> Option<(Vs, Vs)> {
        let n = (key & 0x1fff) as u16;
        let m = (key >> 13 & 0x3f) as u8;
        let h = (key >> 19 & 1) as u8;
        let r = self.rank[n as usize];
        if r == u32::MAX || m & !self.deck.mods != 0 || (h == 1 && self.deck.second_chances == 0) {
            return None;
        }
        let (hit, stay, can) = self.actions(self.index(r, m, h, h, 0), leaf);
        can.then_some((hit, stay))
    }

    /// After [`Self::solve`]: Hit (bit set) or Stay for every hand as in
    /// [`Self::action_values`], over engine hand keys.
    pub fn decision_bits(&self, leaf: &[Vs]) -> Vec<u32> {
        let mut bits = vec![0u32; KEY_WORDS];
        let words: Vec<(usize, u32)> = (0..KEY_WORDS)
            .into_par_iter()
            .map(|w| {
                let mut word = 0u32;
                for b in 0..32 {
                    let key = (w * 32 + b) as u32;
                    if let Some((hit, stay)) = self.action_values(key, leaf)
                        && hit.v > stay.v
                    {
                        word |= 1 << b;
                    }
                }
                (w, word)
            })
            .collect();
        for (w, word) in words {
            bits[w] = word;
        }
        bits
    }

    /// Positions in the model.
    pub fn positions(&self) -> usize {
        self.buckets.iter().map(Vec::len).sum()
    }
}

/// The solo game in Model S.
pub struct SoloGame {
    pub target: u32,
    /// Expected rounds to reach the target from each total below it.
    pub rounds: Vec<f64>,
    /// Chance of a scoreless round from each total (playing as solved).
    pub scoreless: Vec<f64>,
    /// Optimal Hit/Stay by total (only when solved without a rule), as in
    /// [`SoloRound::decision_bits`].
    pub tables: Vec<Vec<u32>>,
}

/// Solve the solo game, or value a fixed rule `rule(total, hand key)` (`true` = Hit).
/// `log` gets (totals done, passes so far).
pub fn solve_game(
    round: &mut SoloRound,
    target: u32,
    rule: Option<&(dyn Fn(u32, u32) -> bool + Sync)>,
    log: &mut dyn FnMut(u32, u32),
) -> SoloGame {
    let mut r = vec![0.0f64; target as usize + round.max_score as usize + 1];
    let mut scoreless = vec![0.0; target as usize];
    let mut tables = Vec::new();
    let mut passes = 0;
    let mut leaf = vec![Vs::default(); round.max_score as usize + 1];
    for t in (0..target).rev() {
        let (a, b) = (r[t as usize + 1], r[t as usize + 2]);
        let mut guess = if t + 2 < target { 2.0 * a - b } else { a.max(1.0) };
        loop {
            leaf[0] = Vs { v: -guess, s: 1.0 };
            for (x, l) in leaf.iter_mut().enumerate().skip(1) {
                *l = Vs { v: -r[(t + x as u32).min(target) as usize], s: 0.0 };
            }
            let tr = rule.map(|f| move |key: u32| f(t, key));
            let root = round.solve(&leaf, tr.as_ref().map(|f| f as &(dyn Fn(u32) -> bool + Sync)));
            passes += 1;
            // R = 1 - v(R): Newton on g(R) = R - 1 + v(R), with dv/dR = -slope. With a
            // fixed rule v is linear in R, so one step is exact.
            let next = guess - (guess - 1.0 + root.v) / (1.0 - root.s);
            let done = rule.is_some() || (next - guess).abs() < 1e-11 * next.max(1.0);
            guess = next;
            if done {
                scoreless[t as usize] = root.s;
                break;
            }
        }
        r[t as usize] = guess;
        if rule.is_none() {
            leaf[0] = Vs { v: -guess, s: 1.0 };
            tables.push(round.decision_bits(&leaf));
        }
        log(target - t, passes);
    }
    tables.reverse();
    r.truncate(target as usize);
    SoloGame { target, rounds: r, scoreless, tables }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn points(round: &SoloRound) -> Vec<Vs> {
        (0..=round.max_score).map(|x| Vs { v: x as f64, s: 0.0 }).collect()
    }

    /// Without action cards the round is the single-round model: the same optimum.
    #[test]
    fn matches_the_single_round_solver_without_action_cards() {
        let mut deck = SoloDeck::full();
        deck.second_chances = 0;
        deck.flip_threes = 0;
        deck.freezes = 0;
        let mut round = SoloRound::new(deck);
        let leaf = points(&round);
        let v = round.solve(&leaf, None).v;
        let mut d = crate::Deck::full();
        d.second_chances = 0;
        let want = crate::solve_with(crate::Hand::default(), d, &crate::Objective::points()).start_value();
        assert!((v - want).abs() < 1e-9, "{v} vs {want}");
    }

    /// With Second Chances (and no Freeze or Flip Three) Model S is the single-round
    /// model too.
    #[test]
    fn matches_the_single_round_solver_with_second_chances() {
        let mut deck = SoloDeck::full();
        deck.flip_threes = 0;
        deck.freezes = 0;
        let mut round = SoloRound::new(deck);
        let leaf = points(&round);
        let v = round.solve(&leaf, None).v;
        let want = crate::solve_with(crate::Hand::default(), crate::Deck::full(), &crate::Objective::points()).start_value();
        assert!((v - want).abs() < 1e-9, "{v} vs {want}");
    }
}
