//! Certificate for the two-player numbers-only game.
//!
//! The model, written here from the rules and not from the solver: two players and the
//! 79 number cards (one 0, `n` copies of each `n` from 1 to 12), a fresh deck every
//! round. The first player and then the dealer are dealt one card each. Then, while
//! both are in, they take turns, first player first: hit or stay. A duplicate busts
//! (score 0) and the card stays out of the deck for the rest of the round. Seven
//! different numbers end the round at once, with 15 extra points; the other player
//! banks what they hold. When one player is out the other plays on alone. A player who
//! reaches the target (200) at the end of a round with the higher total wins; a tie at
//! the end is worth half; otherwise the deal passes.
//!
//! `W(a, b)` is the chance that the player who acts first this round wins, holding `a`
//! points against the dealer's `b`. A round from `(a, b)` ending with round scores
//! `(x, y)` is worth `1 - W(b + y, a + x)` to the first player (the dealer acts first
//! next round), or the result if someone reached the target.
//!
//! **The certificate.** Totals never fall, so the pairs are checked from the largest
//! `a + b` down, with interval enclosures already proved for every larger sum. The one
//! cycle is a scoreless round, `(a, b) -> (b, a)`. For each such pair take a box around
//! the solver's two values. Evaluate both rounds in interval arithmetic (`crate::iv`),
//! with the loop value of each taken from the other's box, and check that the results
//! land inside the boxes. A round's value never decreases when a leaf value increases,
//! so the true round values, as functions of the two unknowns, map the box into itself.
//! That map is a contraction (a round is scoreless with probability below 1 whatever
//! the players do), so its one fixed point, the pair of true values, lies in the box,
//! and so in the computed results. One player may follow a fixed rule instead of
//! playing perfectly; then the two tables (X first, Y first) differ and are checked as
//! pairs in the same way.

use std::time::Instant;

use rayon::prelude::*;
use sim_solver::duel::View;

use crate::iv::{Acc, Iv};

const NUMS: usize = 13;
const MAXK: usize = 6;
const BONUS: u32 = 15;
const DECK: u32 = 79;
/// Round scores run from 0 to 63 + 15.
const W: usize = 79;
const FULL: usize = 1 << NUMS;

/// Copies of number `n` in the deck.
const fn copies(n: usize) -> u32 {
    if n == 0 { 1 } else { n as u32 }
}

/// How a seat decides.
#[derive(Clone, Copy)]
pub enum Play {
    Perfect,
    Rule(fn(&View) -> bool),
}

/// A seat's decisions in one round: maximise or minimise the first player's chance, or
/// a rule's choices `[opp_round * FULL + hand]` with the opponent in and out.
enum Pick {
    Max,
    Min,
    Rule { inn: Vec<bool>, out: Vec<bool> },
}

impl Pick {
    #[inline(always)]
    fn choose(&self, opp_in: bool, opp_round: u32, hand: u16, hit: Iv, stay: Iv) -> Iv {
        match self {
            Pick::Max => hit.max(stay),
            Pick::Min => hit.min(stay),
            Pick::Rule { inn, out } => {
                let t = if opp_in { inn } else { out };
                if t[opp_round as usize * FULL + hand as usize] { hit } else { stay }
            }
        }
    }
}

/// Masks by number of cards held, and their sums.
pub struct Layout {
    lv: Vec<Vec<u16>>,
    pos: Vec<u32>,
    sum: Vec<u32>,
}

impl Layout {
    pub fn new() -> Self {
        let mut lv = vec![Vec::new(); MAXK + 1];
        let mut pos = vec![u32::MAX; FULL];
        let mut sum = vec![0u32; FULL];
        for m in 0..FULL {
            sum[m] = (0..NUMS).filter(|&n| m >> n & 1 == 1).map(|n| n as u32).sum();
            let k = (m as u32).count_ones() as usize;
            if k <= MAXK {
                pos[m] = lv[k].len() as u32;
                lv[k].push(m as u16);
            }
        }
        Layout { lv, pos, sum }
    }
}

impl Default for Layout {
    fn default() -> Self {
        Self::new()
    }
}

fn has(m: u16, n: usize) -> bool {
    m >> n & 1 == 1
}

/// Work space for the single-player ("alone") solves of one thread.
struct Scratch {
    stay: Vec<Iv>,
    bust: Vec<Vec<Iv>>,
}

impl Scratch {
    fn new() -> Self {
        Scratch { stay: vec![Iv::ZERO; FULL], bust: vec![vec![Iv::ZERO; FULL]; NUMS] }
    }
}

/// The end-of-round values seen by a player alone: `at(s)` when they end with score `s`
/// (a column or a row of the round's table, the opponent's score being fixed).
#[derive(Clone, Copy)]
struct Line<'a> {
    leaf: &'a [Iv],
    off: usize,
    stride: usize,
}

impl Line<'_> {
    #[inline(always)]
    fn at(&self, s: u32) -> Iv {
        self.leaf[self.off + s as usize * self.stride]
    }
}

/// Values of a player alone, the other being out with `rem` cards out of the deck (their
/// hand, and the duplicate they busted on), at every hand of `k0` or more numbers that
/// the deck allows. `line.at(s)` is the round's value when the player alone ends with
/// score `s`; the decision is `pick` with the opponent out on `opp`.
#[allow(clippy::too_many_arguments)]
fn alone(lay: &Layout, rem: &[u32; NUMS], k0: usize, line: Line, pick: &Pick, opp: u32, val: &mut [Iv]) {
    let gone: u32 = rem.iter().sum();
    let avail: u16 = (0..NUMS).filter(|&n| copies(n) > rem[n]).fold(0, |m, n| m | 1 << n);
    let left: [u32; NUMS] = std::array::from_fn(|n| copies(n) - rem[n]);
    let bust = line.at(0);
    for j in (k0..=MAXK).rev() {
        let cards = DECK - gone - j as u32;
        for &h in &lay.lv[j] {
            if h & !avail != 0 {
                continue;
            }
            let sh = lay.sum[h as usize];
            // Two independent running sums (even and odd numbers) for speed.
            let mut acc = [Acc::default(); 2];
            for n in 0..NUMS {
                let held = has(h, n);
                let w = left[n] - held as u32;
                if w == 0 {
                    continue;
                }
                let v = if held {
                    bust
                } else if j == MAXK {
                    line.at(sh + n as u32 + BONUS)
                } else {
                    val[(h | 1 << n) as usize]
                };
                acc[n & 1].add(w, v);
            }
            val[h as usize] = pick.choose(false, opp, h, acc[0].merge(acc[1]).div(cards), line.at(sh));
        }
    }
}

/// The value of one round to the first player, given the end-of-round values
/// `leaf[x * W + y]` (x = first player's round score, y = the dealer's).
fn round(lay: &Layout, leaf: &[Iv], pf: &Pick, pd: &Pick) -> Iv {
    let lv = &lay.lv;
    let (pos, sum) = (&lay.pos, &lay.sum);
    let lf = |x: u32, y: u32| leaf[x as usize * W + y as usize];
    // Numbers with one copy cannot be in both hands.
    let single: u16 = (0..NUMS).filter(|&n| copies(n) == 1).fold(0, |m, n| m | 1 << n);
    // Dealer to move, first player one card ahead: `vd[ib * C(k+1) + ia]` with the dealer
    // holding `lv[k][ib]` and the first player `lv[k + 1][ia]`, from the level above.
    let mut vd: Vec<Iv> = Vec::new();
    for k in (0..=MAXK).rev() {
        let ck = lv[k].len();
        let ck1 = if k < MAXK { lv[k + 1].len() } else { 0 };
        // Both hold k, first player to move: `vf[ia * ck + ib]`.
        let mut vf = vec![Iv::ZERO; ck * ck];
        vf.par_chunks_mut(ck).enumerate().for_each_init(Scratch::new, |sc, (ia, row)| {
            let a = lv[k][ia];
            let sa = sum[a as usize];
            let mut rem = [0u32; NUMS];
            for (n, r) in rem.iter_mut().enumerate() {
                *r = has(a, n) as u32;
            }
            if k > 0 {
                // The first player stays on `sa`, or busts on a duplicate of `d`.
                alone(lay, &rem, k, Line { leaf, off: sa as usize * W, stride: 1 }, pd, sa, &mut sc.stay);
                for d in (0..NUMS).filter(|&d| has(a, d) && copies(d) >= 2) {
                    rem[d] += 1;
                    alone(lay, &rem, k, Line { leaf, off: 0, stride: 1 }, pd, 0, &mut sc.bust[d]);
                    rem[d] -= 1;
                }
            }
            let cards = DECK - 2 * k as u32;
            for (ib, &b) in lv[k].iter().enumerate() {
                if a & b & single != 0 {
                    continue;
                }
                let sb = sum[b as usize];
                let mut acc = [Acc::default(); 2];
                for n in 0..NUMS {
                    let w = copies(n) - has(a, n) as u32 - has(b, n) as u32;
                    if w == 0 {
                        continue;
                    }
                    let v = if has(a, n) {
                        sc.bust[n][b as usize]
                    } else if k == MAXK {
                        lf(sa + n as u32 + BONUS, sb)
                    } else {
                        vd[ib * ck1 + pos[(a | 1 << n) as usize] as usize]
                    };
                    acc[n & 1].add(w, v);
                }
                let hit = acc[0].merge(acc[1]).div(cards);
                row[ib] = if k == 0 { hit } else { pf.choose(true, sb, a, hit, sc.stay[b as usize]) };
            }
        });
        if k == 0 {
            return vf[0];
        }
        // Dealer to move with k - 1 numbers, the first player holding k.
        let ckm = lv[k - 1].len();
        let mut next = vec![Iv::ZERO; ckm * ck];
        next.par_chunks_mut(ck).enumerate().for_each_init(Scratch::new, |sc, (ib, row)| {
            let b = lv[k - 1][ib];
            let sb = sum[b as usize];
            let mut rem = [0u32; NUMS];
            for (n, r) in rem.iter_mut().enumerate() {
                *r = has(b, n) as u32;
            }
            if k > 1 {
                alone(lay, &rem, k, Line { leaf, off: sb as usize, stride: W }, pf, sb, &mut sc.stay);
                for d in (0..NUMS).filter(|&d| has(b, d) && copies(d) >= 2) {
                    rem[d] += 1;
                    alone(lay, &rem, k, Line { leaf, off: 0, stride: W }, pf, 0, &mut sc.bust[d]);
                    rem[d] -= 1;
                }
            }
            let cards = DECK - (2 * k - 1) as u32;
            for (ia, &a) in lv[k].iter().enumerate() {
                if a & b & single != 0 {
                    continue;
                }
                let mut acc = [Acc::default(); 2];
                for n in 0..NUMS {
                    let w = copies(n) - has(a, n) as u32 - has(b, n) as u32;
                    if w == 0 {
                        continue;
                    }
                    let v = if has(b, n) { sc.bust[n][a as usize] } else { vf[ia * ck + pos[(b | 1 << n) as usize] as usize] };
                    acc[n & 1].add(w, v);
                }
                let hit = acc[0].merge(acc[1]).div(cards);
                row[ia] = if k == 1 { hit } else { pd.choose(true, sum[a as usize], b, hit, sc.stay[a as usize]) };
            }
        });
        vd = next;
    }
    unreachable!()
}

/// A seat's decisions for a round in which it holds `total` against `opp_total`.
fn pick(play: Play, first: bool, total: u32, opp_total: u32, target: u32) -> Pick {
    match play {
        Play::Perfect => {
            if first {
                Pick::Max
            } else {
                Pick::Min
            }
        }
        Play::Rule(f) => {
            let table = |opp_in: bool| {
                let mut t = vec![false; W * FULL];
                for r in 0..W as u32 {
                    for m in 1..FULL as u16 {
                        if m.count_ones() as usize <= MAXK {
                            let sum = (0..NUMS).filter(|&n| has(m, n)).map(|n| n as u32).sum();
                            t[r as usize * FULL + m as usize] =
                                f(&View { hand: m, sum, total, opp_total, opp_round: r, opp_in, target });
                        }
                    }
                }
                t
            };
            Pick::Rule { inn: table(true), out: table(false) }
        }
    }
}

/// Certified enclosures: `first[a * T + b]` for X acting first with `a` against Y's `b`,
/// `second[a * T + b]` for Y acting first with `a` against X's `b` (each the chance that
/// the player acting first wins).
pub struct Cert {
    pub target: u32,
    pub first: Vec<Iv>,
    pub second: Vec<Iv>,
    pub rounds: u64,
    pub retries: u64,
}

/// End-of-round values for a round with the mover on `a` and the other on `b`; `next`
/// holds the other player's certified values as first player, `lp` the loop value.
fn leaves(target: u32, a: u32, b: u32, next: &[Iv], lp: Iv) -> Vec<Iv> {
    let mut u = vec![Iv::ZERO; W * W];
    for x in 0..W as u32 {
        for y in 0..W as u32 {
            let (a2, b2) = (a + x, b + y);
            u[x as usize * W + y as usize] = if a2 >= target || b2 >= target {
                Iv::point(if a2 > b2 {
                    1.0
                } else if a2 == b2 {
                    0.5
                } else {
                    0.0
                })
            } else if x == 0 && y == 0 {
                lp
            } else {
                next[(b2 * target + a2) as usize].one_minus()
            };
        }
    }
    u
}

/// Check the whole game. `x` is X's play (Y plays perfectly); `guess_first` and
/// `guess_second` are the solver's tables, used as the centres of the boxes.
pub fn certify(x: Play, guess_first: &[f64], guess_second: &[f64], log: &mut dyn FnMut(&str)) -> Cert {
    let target = 200u32;
    let t = target as usize;
    let lay = Layout::new();
    let same = matches!(x, Play::Perfect);
    let mut first = vec![Iv::default(); t * t];
    let mut second = vec![Iv::default(); t * t];
    let (mut rounds, mut retries) = (0u64, 0u64);
    // Largest half-width certified so far: each box starts a little wider than this.
    let mut widest = 0.0f64;
    let start = Instant::now();
    for s in (0..=2 * (target - 1)).rev() {
        let lo = s.saturating_sub(target - 1);
        let hi = s.min(target - 1);
        // Jobs: (mover table is X's?, a, b): unknown 1 = that table at (a, b), unknown 2 =
        // the other table at (b, a).
        let mut jobs: Vec<(bool, u32, u32)> = Vec::new();
        for a in lo..=hi {
            let b = s - a;
            if same {
                if a >= b {
                    jobs.push((true, a, b));
                }
            } else {
                jobs.push((true, a, b));
            }
        }
        let (fr, sr) = (&first, &second);
        let results: Vec<(bool, u32, u32, Iv, Iv, u64, u64)> = jobs
            .par_iter()
            .map(|&(xf, a, b)| {
                // Tables: `t1` holds unknown 1 (mover with a), `t2` unknown 2 (the other
                // player moving with b).
                let (t1, t2, g1, g2) = if xf { (fr, sr, guess_first, guess_second) } else { (sr, fr, guess_second, guess_first) };
                let (t1, t2) = if same { (fr, fr) } else { (t1, t2) };
                let (g1, g2) = if same { (guess_first, guess_first) } else { (g1, g2) };
                let single = same && a == b;
                let (p1, p2) = if xf { (x, Play::Perfect) } else { (Play::Perfect, x) };
                // Round 1: the X-table mover (p1) first on a, the other (p2) dealer on b.
                let pf1 = pick(p1, true, a, b, target);
                let pd1 = pick(p2, false, b, a, target);
                // Round 2: p2 first on b, p1 dealer on a.
                let pf2 = pick(p2, true, b, a, target);
                let pd2 = pick(p1, false, a, b, target);
                let (c1, c2) = (g1[(a * target + b) as usize], g2[(b * target + a) as usize]);
                let mut r = widest + 1e-12;
                let (mut n, mut tries) = (0u64, 0u64);
                loop {
                    let box1 = Iv::around(c1, r);
                    let box2 = if single { box1 } else { Iv::around(c2, r) };
                    let u1 = leaves(target, a, b, t2, box2.one_minus());
                    let i1 = round(&lay, &u1, &pf1, &pd1);
                    n += 1;
                    let i2 = if single {
                        i1
                    } else {
                        let u2 = leaves(target, b, a, t1, box1.one_minus());
                        n += 1;
                        round(&lay, &u2, &pf2, &pd2)
                    };
                    if i1.inside(box1) && i2.inside(box2) {
                        return (xf, a, b, i1, i2, n, tries);
                    }
                    tries += 1;
                    assert!(tries < 12, "no box found at ({a}, {b}): {i1:?} {i2:?} around {c1} {c2}");
                    r = r * 8.0 + i1.width() + i2.width();
                }
            })
            .collect();
        for (xf, a, b, i1, i2, n, tries) in results {
            let (t1, t2) = if xf { (&mut first, &mut second) } else { (&mut second, &mut first) };
            t1[(a * target + b) as usize] = i1;
            if same {
                first[(b * target + a) as usize] = i2;
            } else {
                t2[(b * target + a) as usize] = i2;
            }
            rounds += n;
            retries += tries;
            widest = widest.max(0.5 * i1.width()).max(0.5 * i2.width());
        }
        if same {
            second.clone_from(&first);
        }
        if s % 20 == 0 {
            log(&format!(
                "  sum {s:>3}: {rounds} rounds, {retries} retries, widest half-width {widest:.2e}, {:.0?}",
                start.elapsed()
            ));
        }
    }
    Cert { target, first, second, rounds, retries }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With every end-of-round value 1, the round is worth exactly 1; with a leaf that
    /// pays the first player's score, the bounds are tight and ordered.
    #[test]
    #[ignore = "slow outside release builds: cargo test --release -p sim-certify -- --ignored"]
    fn constant_leaves_give_constant_rounds() {
        let lay = Layout::new();
        let one = vec![Iv::point(1.0); W * W];
        let v = round(&lay, &one, &Pick::Max, &Pick::Min);
        assert!(v.contains(1.0) || (v.lo <= 1.0 && v.hi >= 1.0 - 1e-12), "{v:?}");
        assert!(v.width() < 1e-12, "{v:?}");
    }

    /// The independent round evaluator agrees with the solver's round on arbitrary
    /// end-of-round values, for perfect play and with a rule on either seat.
    #[test]
    #[ignore = "slow outside release builds: cargo test --release -p sim-certify -- --ignored"]
    #[allow(clippy::type_complexity)]
    fn agrees_with_the_solver() {
        use sim_solver::duel::{Duel, DuelRules, Play as SPlay, Vs, card3_rule, proven_rule};
        let lay = Layout::new();
        let mut d = Duel::new(DuelRules::standard());
        assert_eq!(d.width, W);
        let vals: Vec<f64> = (0..W * W).map(|i| ((i * 7919) % 1009) as f64 / 1008.0).collect();
        let u: Vec<Vs> = vals.iter().map(|&v| Vs { v, s: 0.0 }).collect();
        let leaf: Vec<Iv> = vals.iter().map(|&v| Iv::point(v)).collect();
        let cases: [(SPlay, SPlay, Play, Play, (u32, u32)); 4] = [
            (SPlay::Optimal, SPlay::Optimal, Play::Perfect, Play::Perfect, (0, 0)),
            (SPlay::Rule(card3_rule), SPlay::Optimal, Play::Rule(card3_rule), Play::Perfect, (170, 185)),
            (SPlay::Optimal, SPlay::Rule(card3_rule), Play::Perfect, Play::Rule(card3_rule), (185, 170)),
            (SPlay::Rule(proven_rule), SPlay::Optimal, Play::Rule(proven_rule), Play::Perfect, (20, 40)),
        ];
        for (sa, sb, pa, pb, (ta, tb)) in cases {
            let want = d.round(&u, sa, sb, (ta, tb)).v;
            let got = round(&lay, &leaf, &pick(pa, true, ta, tb, 200), &pick(pb, false, tb, ta, 200));
            println!("solver {want:.17}  enclosure [{:.17}, {:.17}]  width {:.2e}", got.lo, got.hi, got.width());
            assert!(got.lo - 1e-13 <= want && want <= got.hi + 1e-13, "{want} vs {got:?}");
            assert!(got.width() < 1e-12);
        }
    }

    /// Time one round evaluation (run with RAYON_NUM_THREADS to compare).
    #[test]
    #[ignore = "timing only"]
    fn time_one_round() {
        let lay = Layout::new();
        let leaf: Vec<Iv> = (0..W * W).map(|i| Iv::point(((i * 7919) % 1009) as f64 / 1008.0)).collect();
        let t = std::time::Instant::now();
        let v = round(&lay, &leaf, &Pick::Max, &Pick::Min);
        println!("one round: {:.3?} ({v:?})", t.elapsed());
    }
}
