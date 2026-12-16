//! Exact solution of the two-player numbers-only game.
//!
//! Model: two players and the 79 number cards only (no action or modifier cards), with a
//! fresh deck every round; otherwise the real rules. The player left of the dealer is
//! dealt first and acts first, turns alternate, a duplicate busts, seven different
//! numbers end the round at once with a bonus, the first to reach the target at the
//! end of a round with the higher total wins (a tie is worth half) and the deal passes.
//! Everything is face up, so this is a zero-sum game of perfect information with
//! chance moves: it has a value, and backward induction finds optimal strategies.
//!
//! Game level: `W(a, b)` is the first player's chance of winning when the first player
//! of this round has `a` points and the dealer `b`. A round at `(a, b)` is solved with
//! the end-of-round value `U(x, y) = 1 - W(b + y, a + x)` (the dealer acts first next
//! round), or the result if someone reached the target. Totals never fall, so pairs are
//! solved from the largest sum `a + b` down. The only cycle is a round where both score
//! nothing: `(a, b) -> (b, a)`. Each such pair is solved with Newton's method on the
//! two unknowns, using the round value's slope in the loop value (tracked alongside every
//! value): the round value is piecewise linear in it, so two steps are exact.
//!
//! Round level, for one `(a, b)`: hands are sets of numbers (with seven the round
//! ends). While both players are in, it is the first player's turn exactly when both
//! hold the same number of cards. Five tables, each over pairs of hands:
//! - both in, first player to move (`f_eq`) or second player to move (`f_off`);
//! - second player alone after the first stayed (`as_eq`) or busted (`ab_eq`, summed
//!   over the duplicate drawn, which also leaves the deck);
//! - first player alone after the second stayed (`bs_off`) or busted (`bb_off`).
//!
//! The "alone" tables are single-player solves, one per opposing hand (and duplicate),
//! keeping only the entries the two-player tables need.

use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, mpsc};

/// How one player decides Hit or Stay.
#[derive(Clone, Copy)]
pub enum Play {
    Optimal,
    /// Hit iff `f(view)` (asked only with at least one card).
    Rule(fn(&View) -> bool),
}

/// What a rule sees when it decides: its own hand and both players' positions.
#[derive(Clone, Copy, Debug)]
pub struct View {
    /// Numbers held (bit n = number n).
    pub hand: u16,
    /// Their sum.
    pub sum: u32,
    /// Banked totals before this round.
    pub total: u32,
    pub opp_total: u32,
    /// Points in front of the opponent this round (0 after a bust).
    pub opp_round: u32,
    /// The opponent is still in the round.
    pub opp_in: bool,
    pub target: u32,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DuelRules {
    /// Copies of each number card (index = value).
    pub counts: Vec<u8>,
    /// Different numbers that end the round with a bonus.
    pub seven: u32,
    pub bonus: u32,
    pub target: u32,
}

impl DuelRules {
    pub fn standard() -> Self {
        DuelRules { counts: (0..13u8).map(|n| n.max(1)).collect(), seven: 7, bonus: 15, target: 200 }
    }
}

/// A value and its derivative in the loop value `U(0, 0)`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
#[repr(C)]
pub struct Vs {
    pub v: f64,
    pub s: f64,
}

impl Vs {
    #[inline]
    fn add(&mut self, w: f64, o: Vs) {
        self.v += w * o.v;
        self.s += w * o.s;
    }

    #[inline]
    fn scale(self, k: f64) -> Vs {
        Vs { v: self.v * k, s: self.s * k }
    }
}

/// A sum of weighted [`Vs`] values held in one SSE2 register. Each lane does exactly the
/// scalar multiply and add of [`Vs::add`] (Rust never fuses them), so the result is
/// bit-for-bit the same as summing with [`Vs::add`] from [`Vs::default`].
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
struct Acc(std::arch::x86_64::__m128d);

#[cfg(target_arch = "x86_64")]
impl Acc {
    #[inline(always)]
    fn zero() -> Acc {
        // SAFETY: SSE2 is part of x86-64.
        unsafe { Acc(std::arch::x86_64::_mm_setzero_pd()) }
    }

    #[inline(always)]
    fn add(&mut self, w: f64, o: &Vs) {
        use std::arch::x86_64::{_mm_add_pd, _mm_loadu_pd, _mm_mul_pd, _mm_set1_pd};
        // SAFETY: SSE2 is part of x86-64, and `Vs` is `repr(C)`: two adjacent f64s.
        unsafe { self.0 = _mm_add_pd(self.0, _mm_mul_pd(_mm_set1_pd(w), _mm_loadu_pd((o as *const Vs).cast::<f64>()))) }
    }

    #[inline(always)]
    fn get(self) -> Vs {
        let mut out = Vs::default();
        // SAFETY: SSE2 is part of x86-64, and `Vs` is `repr(C)`: two adjacent f64s.
        unsafe { std::arch::x86_64::_mm_storeu_pd((&mut out as *mut Vs).cast::<f64>(), self.0) };
        out
    }
}

#[cfg(not(target_arch = "x86_64"))]
#[derive(Clone, Copy)]
struct Acc(Vs);

#[cfg(not(target_arch = "x86_64"))]
impl Acc {
    #[inline(always)]
    fn zero() -> Acc {
        Acc(Vs::default())
    }

    #[inline(always)]
    fn add(&mut self, w: f64, o: &Vs) {
        self.0.add(w, *o);
    }

    #[inline(always)]
    fn get(self) -> Vs {
        self.0
    }
}

#[inline]
fn bit(m: u16, n: usize) -> bool {
    m >> n & 1 == 1
}

/// Tables for single-player ("alone") solves when the numbers in some set are used up,
/// so that only hands without them can occur. Levels are by cards held; within a level
/// the possible hands keep their `by_pop` order.
struct AloneTabs {
    /// Possible hands by level.
    hands: Vec<Vec<u16>>,
    /// Position of a possible hand within its level (`u32::MAX` if it cannot occur).
    at: Vec<u32>,
    /// Draw terms per hand at each level: the numbers neither held nor used up. Every
    /// possible hand at a level has the same number of them.
    terms: Vec<usize>,
    /// `term[p][i * terms[p] + j]` = hand i's j-th term (numbers in increasing order):
    /// 16 times the position in level p + 1 of the hand it leads to (or at the top level,
    /// of the score the round then ends with), plus the number. So `term & !15` is the
    /// byte offset of the (value, slope) pair it reads and `term & 15` the number.
    term: Vec<Vec<u32>>,
    /// Each hand's sum, and the copies of its numbers in the full deck less the cards held.
    sums: Vec<Vec<u32>>,
    csum: Vec<Vec<i32>>,
}

const TERM_MASK: u32 = 0x00ff_ffff;
const _: () = assert!(std::mem::size_of::<[f64; 2]>() == 16);

impl AloneTabs {
    fn new(gone: u16, nums: usize, maxk: usize, by_pop: &[Vec<u16>], counts: &[i32], sum: &[u32], bonus: u32) -> Self {
        let hands: Vec<Vec<u16>> = by_pop.iter().map(|lv| lv.iter().copied().filter(|&m| m & gone == 0).collect()).collect();
        let mut at = vec![u32::MAX; 1 << nums];
        for lv in &hands {
            for (i, &m) in lv.iter().enumerate() {
                at[m as usize] = i as u32;
            }
        }
        let free: Vec<usize> = (0..nums).filter(|&n| !bit(gone, n)).collect();
        let (mut terms, mut term, mut sums, mut csum) = (vec![], vec![], vec![], vec![]);
        for (p, lv) in hands.iter().enumerate() {
            let t = free.len().saturating_sub(p);
            let mut tm = Vec::with_capacity(t * lv.len());
            for &m in lv {
                for &n in free.iter().filter(|&&n| !bit(m, n)) {
                    let to = if p == maxk { sum[m as usize] + n as u32 + bonus } else { at[(m | 1 << n) as usize] };
                    // Every term points inside the next level (or inside a 256-wide score
                    // row at the top level): the solve reads these without bounds checks.
                    assert!((to as usize) < if p == maxk { 256 } else { hands[p + 1].len() } && to < 1 << 27);
                    tm.push(to << 4 | n as u32);
                }
            }
            assert_eq!(tm.len(), t * lv.len());
            assert!(lv.iter().all(|&m| sum[m as usize] < 256));
            terms.push(t);
            term.push(tm);
            sums.push(lv.iter().map(|&m| sum[m as usize]).collect());
            csum.push(lv.iter().map(|&m| (0..nums).filter(|&n| bit(m, n)).map(|n| counts[n]).sum::<i32>() - p as i32).collect());
        }
        AloneTabs { hands, at, terms, term, sums, csum }
    }

    /// The solved value of `hand` at level `p` (zero if it cannot occur).
    #[inline]
    fn get(&self, rows: &Rows, p: usize, hand: u16) -> Vs {
        match self.at[hand as usize] {
            u32::MAX => Vs::default(),
            q => {
                let [v, s] = rows.r[p][q as usize];
                Vs { v, s }
            }
        }
    }
}

/// Work space for one alone solve: (value, slope) by level and hand, and the end-of-round
/// values by the solving player's score.
struct Rows {
    r: Vec<Vec<[f64; 2]>>,
    u: [[f64; 2]; 256],
}

impl Rows {
    fn new(c: &[usize]) -> Self {
        Rows { r: c.iter().map(|&n| vec![[0.0; 2]; n]).collect(), u: [[0.0; 2]; 256] }
    }
}

/// How the alone player decides.
#[derive(Clone, Copy)]
enum Pick<'a> {
    /// Optimal for the first player (hit when hitting is worth more).
    Max,
    /// Optimal for the dealer (hit when hitting leaves the first player less).
    Min,
    /// A rule's decisions, by hand.
    Rule(&'a [bool]),
}

/// What one level of an alone solve needs besides its own hands.
struct Level<'a> {
    /// Bits set in each 16-bit mask (a table: faster than counting without POPCNT).
    pc: &'a [u8; 1 << 16],
    src: &'a [[f64; 2]],
    u: &'a [[f64; 2]; 256],
    wt: &'a [f64; 16],
    removed: u16,
    extra: usize,
    /// 1 / cards left in the deck.
    k: f64,
    pick: Pick<'a>,
}

/// One level of an alone solve with `T` terms per hand. Per hand, the same floating-point
/// operations in the same order as a hand-by-hand solve: start from the duplicates that
/// bust, add each number not held in increasing order, scale, then hit or stay.
#[inline(always)]
fn alone_level<const T: usize>(out: &mut [[f64; 2]], t: &AloneTabs, p: usize, lv: &Level) {
    let u0 = lv.u[0];
    let terms = &t.term[p];
    assert_eq!(terms.len(), T * out.len());
    // Hand i's terms (none when every number is held or used up).
    let hand_terms = (0..out.len()).map(|i| &terms[i * T..(i + 1) * T]);
    let rows = out.iter_mut().zip(&t.hands[p]).zip(&t.csum[p]).zip(&t.sums[p]).zip(hand_terms);
    for ((((o, &m), &cs), &sm), tr) in rows {
        let mut danger = cs - lv.pc[(m & lv.removed) as usize] as i32;
        if lv.extra != usize::MAX {
            danger -= (m >> lv.extra & 1) as i32;
        }
        let (hv, hs) = draws(danger, u0, tr, lv);
        let st = lv.u[sm as usize & 255];
        let hit = match lv.pick {
            Pick::Max => hv > st[0],
            Pick::Min => hv < st[0],
            Pick::Rule(dec) => dec[m as usize],
        };
        // Branch-free choice (the decision is hard to predict): all ones or all zeros.
        let keep = (hit as u64).wrapping_neg();
        let pick = |h: f64, s: f64| f64::from_bits(h.to_bits() & keep | s.to_bits() & !keep);
        *o = [pick(hv, st[0]), pick(hs, st[1])];
    }
}

/// The value and slope of hitting with `danger` duplicates left and draw terms `tr`:
/// `0 + danger * u0`, plus each term's weight times the (value, slope) it leads to, in
/// order, then times `k`. Value and slope are the two lanes of one 2-wide vector; each
/// lane does exactly the scalar multiply and add (no fused multiply-add).
#[inline(always)]
fn draws(danger: i32, u0: [f64; 2], tr: &[u32], lv: &Level) -> (f64, f64) {
    #[cfg(target_arch = "x86_64")]
    {
        use std::arch::x86_64::{_mm_add_pd, _mm_loadu_pd, _mm_mul_pd, _mm_set1_pd, _mm_setzero_pd, _mm_storeu_pd};
        // SAFETY: SSE2 is part of x86-64. `AloneTabs::new` checked that every term points
        // inside the next level (or a 256-wide score row), and the caller asserted that
        // `src` is at least that long, so each 16-byte load is in bounds.
        unsafe {
            let u0v = _mm_loadu_pd(u0.as_ptr());
            let mut acc = _mm_add_pd(_mm_setzero_pd(), _mm_mul_pd(_mm_set1_pd(danger as f64), u0v));
            let base = lv.src.as_ptr().cast::<u8>();
            for &e in tr {
                let w = _mm_set1_pd(*lv.wt.get_unchecked((e & 15) as usize));
                let x = _mm_loadu_pd(base.add((e & !15) as usize).cast::<f64>());
                acc = _mm_add_pd(acc, _mm_mul_pd(w, x));
            }
            let mut out = [0.0; 2];
            _mm_storeu_pd(out.as_mut_ptr(), _mm_mul_pd(acc, _mm_set1_pd(lv.k)));
            (out[0], out[1])
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let (mut av, mut as_) = (0.0 + danger as f64 * u0[0], 0.0 + danger as f64 * u0[1]);
        for &e in tr {
            let w = lv.wt[(e & 15) as usize];
            let x = lv.src[(e >> 4) as usize];
            av += w * x[0];
            as_ += w * x[1];
        }
        (av * lv.k, as_ * lv.k)
    }
}

/// [`alone_level`] for any number of terms.
#[inline(always)]
fn alone_level_any(out: &mut [[f64; 2]], t: &AloneTabs, p: usize, lv: &Level) {
    match t.terms[p] {
        0 => alone_level::<0>(out, t, p, lv),
        1 => alone_level::<1>(out, t, p, lv),
        2 => alone_level::<2>(out, t, p, lv),
        3 => alone_level::<3>(out, t, p, lv),
        4 => alone_level::<4>(out, t, p, lv),
        5 => alone_level::<5>(out, t, p, lv),
        6 => alone_level::<6>(out, t, p, lv),
        7 => alone_level::<7>(out, t, p, lv),
        8 => alone_level::<8>(out, t, p, lv),
        9 => alone_level::<9>(out, t, p, lv),
        10 => alone_level::<10>(out, t, p, lv),
        11 => alone_level::<11>(out, t, p, lv),
        12 => alone_level::<12>(out, t, p, lv),
        13 => alone_level::<13>(out, t, p, lv),
        14 => alone_level::<14>(out, t, p, lv),
        15 => alone_level::<15>(out, t, p, lv),
        16 => alone_level::<16>(out, t, p, lv),
        _ => unreachable!("at most 16 numbers"),
    }
}

/// One single-player solve: fills `rows.r[p][i]` for every possible hand of every level
/// from `kmin` up. `rows.u` holds the end-of-round values by the player's score, `wt[n]`
/// the copies of each number left in the deck, `left` the cards in the deck before the
/// player's own, and `removed`/`extra` the cards the other player took out (for the count
/// of duplicates).
#[allow(clippy::too_many_arguments)]
fn solve_alone(t: &AloneTabs, rows: &mut Rows, pc: &[u8; 1 << 16], wt: &[f64; 16], removed: u16, extra: usize, left: i32, kmin: usize, maxk: usize, pick: Pick) {
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("avx2") {
        // SAFETY: the processor has AVX2 (checked just above).
        return unsafe { solve_alone_avx2(t, rows, pc, wt, removed, extra, left, kmin, maxk, pick) };
    }
    solve_alone_any(t, rows, pc, wt, removed, extra, left, kmin, maxk, pick);
}

/// [`solve_alone`] compiled for AVX2. Only the instruction encoding changes: Rust never
/// fuses a multiply and an add, so the results are the same bits.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[allow(clippy::too_many_arguments)]
fn solve_alone_avx2(t: &AloneTabs, rows: &mut Rows, pc: &[u8; 1 << 16], wt: &[f64; 16], removed: u16, extra: usize, left: i32, kmin: usize, maxk: usize, pick: Pick) {
    solve_alone_any(t, rows, pc, wt, removed, extra, left, kmin, maxk, pick);
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn solve_alone_any(t: &AloneTabs, rows: &mut Rows, pc: &[u8; 1 << 16], wt: &[f64; 16], removed: u16, extra: usize, left: i32, kmin: usize, maxk: usize, pick: Pick) {
    let Rows { r, u } = rows;
    for p in (kmin..=maxk).rev() {
        let len = t.hands[p].len();
        let (lower, upper) = r.split_at_mut(p + 1);
        let out = &mut lower[p][..len];
        let cards = left - p as i32;
        if cards <= 0 {
            for (o, &sm) in out.iter_mut().zip(&t.sums[p]) {
                *o = u[sm as usize & 255];
            }
            continue;
        }
        let src: &[[f64; 2]] = if p == maxk { &u[..] } else { &upper[0] };
        assert!(src.len() >= if p == maxk { 256 } else { t.hands[p + 1].len() });
        let lv = Level { pc, src, u, wt, removed, extra, k: 1.0 / cards as f64, pick };
        alone_level_any(out, t, p, &lv);
    }
}

/// Index layouts and work buffers for round solves.
pub struct Duel {
    pub rules: DuelRules,
    /// Smallest piece of a round's parallel loops: 1 spreads a round over every core,
    /// `usize::MAX` keeps it on the calling thread (when many rounds run side by side).
    min_len: usize,
    nums: usize,
    /// Most numbers a stored hand holds (`seven - 1`).
    maxk: usize,
    counts: Vec<i32>,
    /// Masks by number of cards held.
    by_pop: Vec<Vec<u16>>,
    /// Position of a mask in its `by_pop` list.
    idx: Vec<u32>,
    sum: Vec<u32>,
    /// `by_pop[k].len()`.
    c: Vec<usize>,
    off_base: Vec<usize>,
    /// Width of a row of the end-of-round table.
    pub width: usize,
    /// Alone-solve tables for each set of used-up numbers that can arise, and the index
    /// into it by set.
    alone: Arc<Vec<AloneTabs>>,
    alone_of: Arc<Vec<u8>>,
    /// Largest sum of a stored hand.
    max_sum: usize,
    /// Dealer-to-move draws, by the dealer's level k: `off_terms[k][ib * (nums - k) + j]` =
    /// the dealer's j-th number not held (increasing), in the top 8 bits, and below them
    /// the position in level k + 1 of the hand it leads to.
    off_terms: Arc<Vec<Vec<u32>>>,
    /// Bits set in each 16-bit mask.
    pc: Arc<[u8; 1 << 16]>,
    /// A rule's decisions, `[opp_round << nums | hand]`: first player alone, first player
    /// with the dealer in, dealer alone, dealer with the first player in.
    dec: [Vec<bool>; 4],
    f_off: Vec<Vs>,
    bs_off: Vec<Vs>,
    bb_off: Vec<Vs>,
}

impl Duel {
    pub fn new(rules: DuelRules) -> Self {
        let nums = rules.counts.len();
        assert!((1..=16).contains(&nums) && rules.seven >= 2 && rules.seven as usize <= nums);
        let maxk = rules.seven as usize - 1;
        let mut by_pop = vec![Vec::new(); maxk + 1];
        let mut idx = vec![u32::MAX; 1 << nums];
        let mut sum = vec![0u32; 1 << nums];
        for m in 0..(1u32 << nums) {
            sum[m as usize] = (0..nums as u32).filter(|n| m >> n & 1 == 1).sum();
            let k = m.count_ones() as usize;
            if k <= maxk {
                idx[m as usize] = by_pop[k].len() as u32;
                by_pop[k].push(m as u16);
            }
        }
        let c: Vec<usize> = by_pop.iter().map(Vec::len).collect();
        let mut off_base = vec![0; maxk + 1];
        for k in 0..maxk {
            off_base[k + 1] = off_base[k] + c[k + 1] * c[k];
        }
        // Largest round score: the `seven` largest numbers plus the bonus.
        let mut vals: Vec<u32> = (0..nums as u32).collect();
        vals.sort_unstable_by(|a, b| b.cmp(a));
        let width = vals[..rules.seven as usize].iter().sum::<u32>() as usize + rules.bonus as usize + 1;
        assert!(width <= 256);
        let max_sum = vals[..maxk].iter().sum::<u32>() as usize;
        let counts: Vec<i32> = rules.counts.iter().map(|&x| x as i32).collect();
        assert!(counts.iter().all(|&x| x >= 1), "every number needs at least one copy");
        let mut off_terms: Vec<Vec<u32>> = vec![Vec::new(); maxk];
        for (k, terms) in off_terms.iter_mut().enumerate() {
            for &nb in &by_pop[k] {
                for n in (0..nums).filter(|&n| !bit(nb, n)) {
                    terms.push((n as u32) << 24 | idx[(nb | 1 << n) as usize]);
                }
            }
        }
        // Every set of used-up numbers an alone solve can meet: the other player's hand,
        // plus the duplicate they busted on.
        let (mut alone, mut alone_of) = (Vec::new(), vec![u8::MAX; 1 << nums]);
        for lv in &by_pop[1..] {
            for &h in lv {
                for extra in std::iter::once(usize::MAX).chain((0..nums).filter(|&d| bit(h, d) && counts[d] >= 2)) {
                    let g = gone_set(&counts, h, extra);
                    if alone_of[g as usize] == u8::MAX {
                        alone_of[g as usize] = u8::try_from(alone.len()).expect("too many used-up sets");
                        alone.push(AloneTabs::new(g, nums, maxk, &by_pop, &counts, &sum, rules.bonus));
                    }
                }
            }
        }
        let noff = off_base[maxk];
        Duel {
            counts,
            rules,
            min_len: 1,
            nums,
            maxk,
            by_pop,
            idx,
            sum,
            c,
            off_base,
            width,
            alone: Arc::new(alone),
            alone_of: Arc::new(alone_of),
            max_sum,
            off_terms: Arc::new(off_terms),
            pc: Arc::new((0..1u32 << 16).map(|m| m.count_ones() as u8).collect::<Vec<u8>>().try_into().expect("65536 entries")),
            dec: Default::default(),
            f_off: vec![Vs::default(); noff],
            bs_off: vec![Vs::default(); noff],
            bb_off: vec![Vs::default(); noff],
        }
    }

    /// Another solver for the same rules with its own work buffers, sharing the read-only
    /// tables (so that many solvers side by side keep one copy in the caches).
    pub fn sibling(&self) -> Self {
        Duel {
            rules: self.rules.clone(),
            min_len: self.min_len,
            nums: self.nums,
            maxk: self.maxk,
            counts: self.counts.clone(),
            by_pop: self.by_pop.clone(),
            idx: self.idx.clone(),
            sum: self.sum.clone(),
            c: self.c.clone(),
            off_base: self.off_base.clone(),
            width: self.width,
            alone: Arc::clone(&self.alone),
            alone_of: Arc::clone(&self.alone_of),
            max_sum: self.max_sum,
            off_terms: Arc::clone(&self.off_terms),
            pc: Arc::clone(&self.pc),
            dec: Default::default(),
            f_off: vec![Vs::default(); self.f_off.len()],
            bs_off: vec![Vs::default(); self.bs_off.len()],
            bb_off: vec![Vs::default(); self.bb_off.len()],
        }
    }

    /// Spread each round over every core (the default), or keep it on the calling thread
    /// when many rounds run side by side.
    pub fn set_spread(&mut self, spread: bool) {
        self.min_len = if spread { 1 } else { usize::MAX };
    }

    /// Fill the decision tables of a rule player (`slot` 0 = first player, 2 = dealer).
    fn rule_tables(&mut self, slot: usize, f: fn(&View) -> bool, total: u32, opp_total: u32) {
        let Duel { nums, maxk, ref by_pop, ref sum, max_sum, min_len, ref mut dec, .. } = *self;
        let target = self.rules.target;
        let full = 1usize << nums;
        for (i, opp_in) in [(0, false), (1, true)] {
            let tab = &mut dec[slot + i];
            tab.resize((max_sum + 1) * full, false);
            tab.par_chunks_mut(full).enumerate().with_min_len(min_len).for_each(|(r, row)| {
                for lv in &by_pop[1..=maxk] {
                    for &m in lv {
                        row[m as usize] = f(&View { hand: m, sum: sum[m as usize], total, opp_total, opp_round: r as u32, opp_in, target });
                    }
                }
            });
        }
    }

    /// Value of one round to the first player, given the end-of-round table
    /// `u[x * width + y]` (x = first player's round score, y = dealer's) with slopes.
    /// `totals` = (first player's, dealer's) banked totals, seen only by rules.
    pub fn round(&mut self, u: &[Vs], pa: Play, pb: Play, totals: (u32, u32)) -> Vs {
        assert_eq!(u.len(), self.width * self.width);
        let (ta, tb) = totals;
        if let Play::Rule(f) = pa {
            self.rule_tables(0, f, ta, tb);
        }
        if let Play::Rule(f) = pb {
            self.rule_tables(2, f, tb, ta);
        }
        let Duel { nums, maxk, ref counts, ref by_pop, ref idx, ref sum, ref c, ref off_base, width, min_len, ref alone, ref alone_of, ref dec, ref pc, .. } = *self;
        let bonus = self.rules.bonus;
        let total: i32 = counts.iter().sum();
        let none = usize::MAX;
        // Draw weights for an alone solve: copies of each number left, the other player
        // holding `h` (and having busted on `extra`).
        let weights = |h: u16, extra: usize| {
            let mut wt = [0f64; 16];
            for (n, w) in wt.iter_mut().enumerate().take(nums) {
                *w = (counts[n] - bit(h, n) as i32 - (n == extra) as i32) as f64;
            }
            wt
        };
        let tabs = |h: u16, extra: usize| &alone[alone_of[gone_set(counts, h, extra) as usize] as usize];
        let full = 1usize << nums;
        let pick_a = |r: u32| match pa {
            Play::Optimal => Pick::Max,
            Play::Rule(_) => Pick::Rule(&dec[0][r as usize * full..][..full]),
        };
        let pick_b = |r: u32| match pb {
            Play::Optimal => Pick::Min,
            Play::Rule(_) => Pick::Rule(&dec[2][r as usize * full..][..full]),
        };

        // Dealer alone, for the row of first-player hand `ia` at level k (both hold k, the
        // first player stops): `as_row[ib]` after the first player stayed, `ab_row[ib]`
        // summed over the duplicates they could bust on. Computed per row of the both-in
        // table that uses it, instead of being stored for the whole round.
        let dealer_row = |rows: &mut Rows, k: usize, ia: usize, as_row: &mut [Vs], ab_row: &mut [Vs]| {
            let na = by_pop[k][ia];
            let sa = sum[na as usize];
            // The first player stayed with `sa` points.
            for y in 0..width {
                let e = u[sa as usize * width + y];
                rows.u[y] = [e.v, e.s];
            }
            let t = tabs(na, none);
            solve_alone(t, rows, pc, &weights(na, none), na, none, total - na.count_ones() as i32, k, maxk, pick_b(sa));
            for (ib, &nb) in by_pop[k].iter().enumerate() {
                as_row[ib] = t.get(rows, k, nb);
            }
            // The first player busted on a duplicate of `d`, scoring nothing.
            ab_row.fill(Vs::default());
            for y in 0..width {
                let e = u[y];
                rows.u[y] = [e.v, e.s];
            }
            for d in (0..nums).filter(|&d| bit(na, d) && counts[d] >= 2) {
                let t = tabs(na, d);
                solve_alone(t, rows, pc, &weights(na, d), na, d, total - na.count_ones() as i32 - 1, k, maxk, pick_b(0));
                for (ib, &nb) in by_pop[k].iter().enumerate() {
                    let left = counts[d] - 1 - bit(nb, d) as i32;
                    if left > 0 {
                        ab_row[ib].add(left as f64, t.get(rows, k, nb));
                    }
                }
            }
        };
        let widest = c.iter().copied().max().unwrap_or(0);
        // First player alone: entries where the dealer holds k and the first player k + 1
        // (where the dealer stops). Rows by the dealer's hand.
        for k in 1..maxk {
            let (lo, hi) = (off_base[k], off_base[k + 1]);
            self.bs_off[lo..hi].par_chunks_mut(c[k + 1]).zip(self.bb_off[lo..hi].par_chunks_mut(c[k + 1])).enumerate().with_min_len(min_len).for_each_init(
                || Rows::new(c),
                |rows, (ib, (bs_row, bb_row))| {
                    let nb = by_pop[k][ib];
                    let sb = sum[nb as usize];
                    for x in 0..width {
                        let e = u[x * width + sb as usize];
                        rows.u[x] = [e.v, e.s];
                    }
                    let t = tabs(nb, none);
                    solve_alone(t, rows, pc, &weights(nb, none), nb, none, total - nb.count_ones() as i32, k + 1, maxk, pick_a(sb));
                    for (ia, &na) in by_pop[k + 1].iter().enumerate() {
                        bs_row[ia] = t.get(rows, k + 1, na);
                    }
                    bb_row.fill(Vs::default());
                    for x in 0..width {
                        let e = u[x * width];
                        rows.u[x] = [e.v, e.s];
                    }
                    for d in (0..nums).filter(|&d| bit(nb, d) && counts[d] >= 2) {
                        let t = tabs(nb, d);
                        solve_alone(t, rows, pc, &weights(nb, d), nb, d, total - nb.count_ones() as i32 - 1, k + 1, maxk, pick_a(0));
                        for (ia, &na) in by_pop[k + 1].iter().enumerate() {
                            let left = counts[d] - 1 - bit(na, d) as i32;
                            if left > 0 {
                                bb_row[ia].add(left as f64, t.get(rows, k + 1, na));
                            }
                        }
                    }
                },
            );
        }
        // Numbers with at most one copy: two hands cannot both hold one.
        let single: u16 = (0..nums).filter(|&n| counts[n] <= 1).fold(0, |m, n| m | 1 << n);
        let dealer_row = &dealer_row;
        // Row `ia` of the both-in table at level k (both hold k, first player to move; row =
        // the first player's hand, column = the dealer's). `f_off_k` is the dealer-to-move
        // table at level k, unused at the top level.
        let eq_row = |rows: &mut Rows, asr: &mut [Vs], abr: &mut [Vs], k: usize, ia: usize, f_off_k: &[Vs], out: &mut [Vs]| {
            let ck = c[k];
            let na = by_pop[k][ia];
            let sa = sum[na as usize];
            let cards = (total - 2 * k as i32) as f64;
            let (asq, abq) = (&mut asr[..ck], &mut abr[..ck]);
            if k > 0 {
                dealer_row(rows, k, ia, asq, abq);
            }
            // The numbers the first player can draw, and where each leads: a row of the
            // dealer-to-move table, or at the top level a row of end-of-round values.
            let (mut ns, mut nt) = ([0usize; 16], 0);
            let mut src: [&[Vs]; 16] = [&[]; 16];
            for n in (0..nums).filter(|&n| !bit(na, n)) {
                ns[nt] = n;
                src[nt] = if k < maxk {
                    let q = idx[(na | 1 << n) as usize] as usize;
                    &f_off_k[q * ck..(q + 1) * ck]
                } else {
                    &u[(sa + n as u32 + bonus) as usize * width..][..width]
                };
                nt += 1;
            }
            for (ib, &nb) in by_pop[k].iter().enumerate() {
                if na & nb & single != 0 {
                    out[ib] = Vs::default();
                    continue;
                }
                let at = if k < maxk { ib } else { sum[nb as usize] as usize };
                let mut total = Acc::zero();
                for j in 0..nt {
                    let n = ns[j];
                    total.add((counts[n] - bit(nb, n) as i32) as f64, &src[j][at]);
                }
                let acc = total.get();
                out[ib] = if k == 0 {
                    acc.scale(1.0 / cards)
                } else {
                    let b = abq[ib];
                    let hit = Vs { v: (acc.v + b.v) / cards, s: (acc.s + b.s) / cards };
                    let stay = asq[ib];
                    match pa {
                        Play::Optimal => if hit.v > stay.v { hit } else { stay },
                        Play::Rule(_) => if dec[1][sum[nb as usize] as usize * full + na as usize] { hit } else { stay },
                    }
                };
            }
        };
        let off_terms = &self.off_terms;
        // Rows of the dealer-to-move table handled together, so that the strided reads of
        // `bs_off`/`bb_off` come in runs.
        const BLOCK: usize = 16;
        // Both in, from the fullest hands down: the dealer-to-move table at level k needs
        // the both-in table at level k + 1, which needs the dealer-to-move table at level
        // k + 1. The both-in table at level k + 1 is read only here, and row by row (row =
        // the first player's hand in both), so each block of its rows is computed into a
        // buffer just before use instead of being stored. Per entry these are the same
        // floating-point operations in the same order as one pass over the numbers, except
        // that a draw that cannot happen (a single-copy number the other player holds) adds
        // weight 0 times a value of 0. Adding a zero to a sum that starts at +0 never
        // changes it, so the results are identical.
        for k in (0..maxk).rev() {
            // Dealer to move: first player holds k + 1 (rows), dealer k (columns).
            let (lo, hi) = (off_base[k], off_base[k + 1]);
            let (ck, ck1) = (c[k], c[k + 1]);
            let (f_off_lo, f_off_hi) = self.f_off.split_at_mut(hi);
            let f_off_up: &[Vs] = if k + 1 < maxk { &f_off_hi[..off_base[k + 2] - hi] } else { &[] };
            let (bs, bb) = (&self.bs_off[lo..hi], &self.bb_off[lo..hi]);
            let tk = nums - k;
            let terms = &off_terms[k];
            // Cards left in the deck, the same for every possible pair of hands.
            let cards = (total - (2 * k + 1) as i32) as f64;
            let eq_row = &eq_row;
            f_off_lo[lo..].par_chunks_mut(BLOCK * ck).enumerate().with_min_len(min_len).for_each_init(
                || (Rows::new(c), vec![Vs::default(); widest], vec![Vs::default(); widest], vec![Vs::default(); BLOCK * widest]),
                |(rows, asr, abr, up), (blk, out)| {
                    let ia0 = blk * BLOCK;
                    let nrows = out.len() / ck;
                    for r in 0..nrows {
                        eq_row(rows, asr, abr, k + 1, ia0 + r, f_off_up, &mut up[r * ck1..(r + 1) * ck1]);
                    }
                    let (mut nas, mut wa) = ([0u16; BLOCK], [[0f64; 16]; BLOCK]);
                    for r in 0..nrows {
                        let na = by_pop[k + 1][ia0 + r];
                        nas[r] = na;
                        for n in 0..nums {
                            wa[r][n] = (counts[n] - bit(na, n) as i32) as f64;
                        }
                    }
                    for (ib, &nb) in by_pop[k].iter().enumerate() {
                        let tr = &terms[ib * tk..(ib + 1) * tk];
                        for r in 0..nrows {
                            let (na, ia) = (nas[r], ia0 + r);
                            let o = &mut out[r * ck + ib];
                            if na & nb & single != 0 {
                                *o = Vs::default();
                                continue;
                            }
                            let row = &up[r * ck1..(r + 1) * ck1];
                            let mut draw = Acc::zero();
                            for &e in tr {
                                draw.add(wa[r][(e >> 24) as usize & 15], &row[(e & TERM_MASK) as usize]);
                            }
                            let acc = draw.get();
                            *o = if k == 0 {
                                acc.scale(1.0 / cards)
                            } else {
                                let j = ib * ck1 + ia;
                                let b = bb[j];
                                let hit = Vs { v: (acc.v + b.v) / cards, s: (acc.s + b.s) / cards };
                                let stay = bs[j];
                                match pb {
                                    Play::Optimal => if hit.v < stay.v { hit } else { stay },
                                    Play::Rule(_) => if dec[3][sum[na as usize] as usize * full + nb as usize] { hit } else { stay },
                                }
                            };
                        }
                    }
                },
            );
        }
        // Both hold nothing: the first player's opening draw.
        let (mut asr, mut abr, mut first) = ([Vs::default()], [Vs::default()], [Vs::default()]);
        eq_row(&mut Rows::new(c), &mut asr, &mut abr, 0, 0, &self.f_off[off_base[0]..off_base[1]], &mut first);
        first[0]
    }
}

/// Numbers used up when the other player holds `h` and busted on `extra` (or `usize::MAX`).
fn gone_set(counts: &[i32], h: u16, extra: usize) -> u16 {
    (0..counts.len()).filter(|&n| counts[n] - bit(h, n) as i32 - (n == extra) as i32 <= 0).fold(0, |m, n| m | 1 << n)
}

/// Game values: `first[a * target + b]` = chance that X wins when X acts first this
/// round with `a` points against Y's `b`; `second` the same with Y first.
pub struct GameValues {
    pub target: u32,
    pub first: Vec<f64>,
    pub second: Vec<f64>,
}

impl GameValues {
    pub fn x_first(&self, a: u32, b: u32) -> f64 {
        self.first[(a * self.target + b) as usize]
    }

    pub fn y_first(&self, a: u32, b: u32) -> f64 {
        self.second[(a * self.target + b) as usize]
    }

    /// X's chance of winning a whole game from 0-0, averaged over who starts.
    pub fn x_share(&self) -> f64 {
        0.5 * (self.x_first(0, 0) + 1.0 - self.y_first(0, 0))
    }
}

/// Options for [`solve_game_with`]. The default spreads each round over every core.
#[derive(Clone, Copy, Default)]
pub struct SolveOpts<'a> {
    /// Start Newton from this table of similar values (such as the optimal-play values
    /// when one player follows a rule). Changes only the number of round solves.
    pub hint: Option<&'a [f64]>,
    /// 0: diagonal by diagonal, [`SMALL_WORKERS`] pairs at a time, each round spread over
    /// every core. N > 0 (fastest): N threads each solve whole pairs, one round per
    /// thread, each pair starting as soon as the two it depends on are done (no waiting
    /// at the end of a diagonal). Each thread keeps its own buffers, about 0.17 GB for
    /// the standard deck. On a 16-core desktop, 32 threads ran at 0.025 s per round
    /// against 0.037 s spread.
    pub threads: usize,
    /// Stop after the diagonal `a + b = lowest_sum` (for timing tests; 0 = solve all).
    pub lowest_sum: u32,
    /// Carry on from a checkpoint instead of starting at the top diagonal.
    pub resume: Option<Resume<'a>>,
    /// Called after every diagonal `a + b = s` with `s` a positive multiple of 10, with
    /// the next diagonal to solve (`s - 1`) and both tables so far, to save a checkpoint.
    pub checkpoint: Option<&'a Checkpoint<'a>>,
}

/// A checkpoint callback: next diagonal to solve, then both tables so far.
pub type Checkpoint<'a> = dyn Fn(u32, &[f64], &[f64]) + 'a;

/// Where a stopped [`solve_game_with`] left off: both tables as passed to its checkpoint
/// callback and the next diagonal `a + b` to solve. Resuming gives bit-identical values.
#[derive(Clone, Copy)]
pub struct Resume<'a> {
    pub first: &'a [f64],
    pub second: &'a [f64],
    pub next_sum: u32,
}


/// Pairs solved side by side on short diagonals, each round spread over every core.
pub const SMALL_WORKERS: usize = 4;

/// `(a, b, v1, v2, round solves)` from [`solve_pair`].
type PairResult = (u32, u32, f64, f64, u64);

/// End-of-round table for a round with `a` (first) vs `b` (dealer); `next` holds the
/// values with the dealer first; `lv` is the loop value U(0, 0).
/// Read access to a table of game values: plain, or shared between threads.
trait Tab: Sync {
    fn at(&self, i: usize) -> f64;
}

impl Tab for [f64] {
    #[inline]
    fn at(&self, i: usize) -> f64 {
        self[i]
    }
}

impl Tab for [AtomicU64] {
    #[inline]
    fn at(&self, i: usize) -> f64 {
        f64::from_bits(self[i].load(Ordering::Relaxed))
    }
}

fn fill<T: Tab + ?Sized>(u: &mut [Vs], w: usize, target: u32, a: u32, b: u32, next: &T, lv: f64) {
    for x in 0..w as u32 {
        for y in 0..w as u32 {
            let (a2, b2) = (a + x, b + y);
            let v = if a2 >= target || b2 >= target {
                if a2 > b2 { 1.0 } else if a2 == b2 { 0.5 } else { 0.0 }
            } else if x == 0 && y == 0 {
                lv
            } else {
                1.0 - next.at((b2 * target + a2) as usize)
            };
            u[x as usize * w + y as usize] = Vs { v, s: (x == 0 && y == 0 && a2 < target) as u32 as f64 };
        }
    }
}

/// Solve the pair `(a, b)`: returns `v1` = X-first at `(a, b)`, `v2` = Y-first at `(b, a)`
/// (with `same`, the single table at `(b, a)`), and the number of round solves. Each is the
/// other's loop value, found by Newton's method from the neighbouring values one point up.
#[allow(clippy::too_many_arguments)]
fn solve_pair<T: Tab + ?Sized>(duel: &mut Duel, u: &mut [Vs], a: u32, b: u32, tabs: (&T, &T), x: Play, y: Play, same: bool, hint: Option<&[f64]>) -> (f64, f64, u64) {
    let (first, second) = tabs;
    let target = duel.rules.target;
    let w = duel.width;
    let next_y: &T = if same { first } else { second };
    let at = |tab: &T, i: u32, j: u32| tab.at((i * target + j) as usize);
    let hat = |h: &[f64], i: u32, j: u32| h[(i * target + j) as usize];
    // Starting guess for the value at (i, j): the solved neighbour (i + 1, j), or with a
    // hint table, the hint at (i, j) moved by the neighbour's difference from its hint.
    let guess = |tab: &T, i: u32, j: u32| match (hint, i + 1 < target) {
        (Some(h), true) => hat(h, i, j) + at(tab, i + 1, j) - hat(h, i + 1, j),
        (Some(h), false) => hat(h, i, j),
        (None, true) => at(tab, i + 1, j),
        (None, false) => 0.5,
    };
    let (mut v1, mut v2) = (guess(first, a, b), guess(next_y, b, a));
    let single = same && a == b;
    let mut solves = 0u64;
    for _ in 0..30 {
        fill(u, w, target, a, b, next_y, 1.0 - v2);
        let r1 = duel.round(u, x, y, (a, b));
        solves += 1;
        if single {
            // v = R(1 - v): Newton on v - R(1 - v).
            let f = v1 - r1.v;
            let dv = -f / (1.0 + r1.s);
            v1 += dv;
            v2 = v1;
            if dv.abs() < 1e-13 {
                break;
            }
            continue;
        }
        fill(u, w, target, b, a, first, 1.0 - v1);
        let r2 = if same { duel.round(u, x, y, (b, a)) } else { duel.round(u, y, x, (b, a)) };
        solves += 1;
        let (f1, f2) = (v1 - r1.v, v2 - r2.v);
        let det = 1.0 - r1.s * r2.s;
        let dv1 = (-f1 + r1.s * f2) / det;
        let dv2 = (-f2 + r2.s * f1) / det;
        v1 += dv1;
        v2 += dv2;
        if dv1.abs() + dv2.abs() < 1e-13 {
            break;
        }
    }
    (v1, v2, solves)
}

/// Solve the game between X (playing `x`) and Y (playing `y`). With `x` and `y` both
/// optimal the two tables are the same and are solved once. `log` gets progress lines.
pub fn solve_game(rules: DuelRules, x: Play, y: Play, log: &mut dyn FnMut(&str)) -> GameValues {
    solve_game_with(rules, x, y, &SolveOpts::default(), log)
}

/// [`solve_game`] with options. The values do not depend on the hint, the workers or the
/// order in which pairs are solved.
pub fn solve_game_with(rules: DuelRules, x: Play, y: Play, opts: &SolveOpts, log: &mut dyn FnMut(&str)) -> GameValues {
    let target = rules.target;
    let hint = opts.hint;
    let threads = opts.threads;
    if let Some(h) = hint {
        assert_eq!(h.len(), (target * target) as usize);
    }
    let t = target as usize;
    let same = matches!((x, y), (Play::Optimal, Play::Optimal));
    let base = Duel::new(rules.clone());
    let mut duels: Vec<Duel> = (1..threads.max(SMALL_WORKERS)).map(|_| base.sibling()).collect();
    duels.insert(0, base);
    let w = duels[0].width;
    let (mut first, mut second, top) = match opts.resume {
        Some(r) => {
            assert_eq!((r.first.len(), r.second.len()), (t * t, t * t));
            (r.first.to_vec(), r.second.to_vec(), r.next_sum.min(2 * (target - 1)))
        }
        None => (vec![f64::NAN; t * t], vec![f64::NAN; t * t], 2 * (target - 1)),
    };
    if threads > 0 {
        wavefront(&mut duels[..threads], &mut first, &mut second, top, x, y, same, opts, log);
    } else {
        let start = std::time::Instant::now();
        let mut solves = 0u64;
        for s in (0..=top).rev() {
            let lo = s.saturating_sub(target - 1);
            let hi = s.min(target - 1);
            // With `same`, (a, b) with a < b is solved with its partner (b, a).
            let pairs: Vec<(u32, u32)> = (lo..=hi).map(|a| (a, s - a)).filter(|&(a, b)| !(same && a < b)).collect();
            let (fr, sr) = (&first[..], &second[..]);
            let k = SMALL_WORKERS.min(pairs.len()).max(1);
            let results: Vec<PairResult> = duels
                .par_iter_mut()
                .take(k)
                .enumerate()
                .flat_map_iter(|(j, duel)| {
                    duel.set_spread(true);
                    let mut u = vec![Vs::default(); w * w];
                    pairs
                        .iter()
                        .skip(j)
                        .step_by(k)
                        .map(|&(a, b)| {
                            let (v1, v2, n) = solve_pair(duel, &mut u, a, b, (fr, sr), x, y, same, hint);
                            (a, b, v1, v2, n)
                        })
                        .collect::<Vec<_>>()
                })
                .collect();
            for (a, b, v1, v2, n) in results {
                solves += n;
                first[(a * target + b) as usize] = v1;
                if same {
                    first[(b * target + a) as usize] = v2;
                } else {
                    second[(b * target + a) as usize] = v2;
                }
            }
            if s % 20 == 0 || s == opts.lowest_sum {
                log(&format!("  sum {s:>3} done: {solves} round solves, {:.0?}", start.elapsed()));
            }
            if let Some(save) = opts.checkpoint.filter(|_| s > 0 && s % 10 == 0) {
                save(s - 1, &first, &second);
            }
            if s == opts.lowest_sum {
                break;
            }
        }
    }
    if same {
        second.clone_from(&first);
    }
    GameValues { target, first, second }
}

/// What the wavefront workers send to the calling thread.
enum Event {
    /// Every diagonal down to this one is done, after this many round solves.
    Done(u32, u64, std::time::Duration),
    /// A checkpoint: next diagonal to solve and both tables.
    Save(u32, Vec<f64>, Vec<f64>),
}

/// Shared state of the wavefront, under one lock.
struct Wave {
    /// Pairs whose dependencies are done, highest diagonal first.
    ready: std::collections::BinaryHeap<(u32, u32, u32)>,
    done: Vec<bool>,
    queued: Vec<bool>,
    /// Pairs still to solve on each diagonal.
    left: Vec<u32>,
    /// Every diagonal from here up is done.
    through: u32,
    remaining: usize,
    solves: u64,
    /// A worker panicked: the others stop, and the panic reaches the caller.
    failed: bool,
}

/// Marks the wavefront as failed if its worker unwinds, so the others do not wait forever.
struct FailGuard<'a>(&'a Mutex<Wave>, &'a Condvar);

impl Drop for FailGuard<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let mut st = self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            st.failed = true;
            drop(st);
            self.1.notify_all();
        }
    }
}

/// Solve every pair from diagonal `top` down to `opts.lowest_sum`, one round per thread,
/// starting each pair as soon as the two it depends on are done. Pair (a, b) reads the
/// values of pairs (a + i, b + j) with i + j >= 1; those are done once (a + 1, b) and
/// (a, b + 1) are, since they in turn read the rest. So every pair reads only finished
/// values, and the order does not change any value.
#[allow(clippy::too_many_arguments)]
fn wavefront(duels: &mut [Duel], first: &mut [f64], second: &mut [f64], top: u32, x: Play, y: Play, same: bool, opts: &SolveOpts, log: &mut dyn FnMut(&str)) {
    let target = duels[0].rules.target;
    let t = target as usize;
    let w = duels[0].width;
    let lowest = opts.lowest_sum.min(top);
    let hint = opts.hint;
    let norm = |a: u32, b: u32| if same && a < b { (b, a) } else { (a, b) };
    // A pair to solve: inside the table, between the diagonals, and (with `same`) a >= b.
    let valid = |a: u32, b: u32| a < target && b < target && (lowest..=top).contains(&(a + b)) && !(same && a < b);
    let deps = |a: u32, b: u32| [norm(a + 1, b), norm(a, b + 1)].into_iter().filter(move |&(c, d)| c < target && d < target && c + d <= top);
    let fa: Vec<AtomicU64> = first.iter().map(|v| AtomicU64::new(v.to_bits())).collect();
    let sa: Vec<AtomicU64> = second.iter().map(|v| AtomicU64::new(v.to_bits())).collect();
    let mut left = vec![0u32; 2 * t];
    let mut remaining = 0;
    let mut ready = std::collections::BinaryHeap::new();
    let mut queued = vec![false; t * t];
    for a in 0..target {
        for b in 0..target {
            if valid(a, b) {
                left[(a + b) as usize] += 1;
                remaining += 1;
                if a + b == top {
                    ready.push((top, a, b));
                    queued[(a * target + b) as usize] = true;
                }
            }
        }
    }
    let state = Mutex::new(Wave { ready, done: vec![false; t * t], queued, left, through: top + 1, remaining, solves: 0, failed: false });
    let wake = Condvar::new();
    let start = std::time::Instant::now();
    let (tx, rx) = mpsc::channel::<Event>();
    let saving = opts.checkpoint.is_some();
    std::thread::scope(|scope| {
        for duel in duels.iter_mut() {
            let (tx, state, wake, fa, sa) = (tx.clone(), &state, &wake, &fa, &sa);
            scope.spawn(move || {
                let _guard = FailGuard(state, wake);
                duel.set_spread(false);
                let mut u = vec![Vs::default(); w * w];
                loop {
                    let job = {
                        let mut st = state.lock().expect("wavefront lock");
                        loop {
                            if st.failed {
                                break None;
                            }
                            if let Some((_, a, b)) = st.ready.pop() {
                                break Some((a, b));
                            }
                            if st.remaining == 0 {
                                break None;
                            }
                            st = wake.wait(st).expect("wavefront lock");
                        }
                    };
                    let Some((a, b)) = job else { break };
                    let (v1, v2, n) = solve_pair(duel, &mut u, a, b, (&fa[..], &sa[..]), x, y, same, hint);
                    fa[(a * target + b) as usize].store(v1.to_bits(), Ordering::Relaxed);
                    if same {
                        fa[(b * target + a) as usize].store(v2.to_bits(), Ordering::Relaxed);
                    } else {
                        sa[(b * target + a) as usize].store(v2.to_bits(), Ordering::Relaxed);
                    }
                    let mut st = state.lock().expect("wavefront lock");
                    st.done[(a * target + b) as usize] = true;
                    st.solves += n;
                    st.remaining -= 1;
                    st.left[(a + b) as usize] -= 1;
                    while st.through > lowest && st.left[st.through as usize - 1] == 0 {
                        st.through -= 1;
                        let s = st.through;
                        if s % 20 == 0 || s == lowest {
                            let _ = tx.send(Event::Done(s, st.solves, start.elapsed()));
                        }
                        if saving && s > 0 && s % 10 == 0 {
                            let snap = |tab: &[AtomicU64]| tab.iter().map(|v| f64::from_bits(v.load(Ordering::Relaxed))).collect();
                            let _ = tx.send(Event::Save(s - 1, snap(fa), snap(sa)));
                        }
                    }
                    // Pairs that read this one: one step down from (a, b), and with `same`
                    // also from its partner (b, a).
                    let mut kids = vec![(a.wrapping_sub(1), b), (a, b.wrapping_sub(1))];
                    if same {
                        kids.extend([(b.wrapping_sub(1), a), (b, a.wrapping_sub(1))]);
                    }
                    for (c, d) in kids.into_iter().map(|(c, d)| norm(c, d)) {
                        if valid(c, d) && !st.queued[(c * target + d) as usize] && deps(c, d).all(|(e, f)| st.done[(e * target + f) as usize]) {
                            st.queued[(c * target + d) as usize] = true;
                            st.ready.push((c + d, c, d));
                        }
                    }
                    drop(st);
                    wake.notify_all();
                }
            });
        }
        drop(tx);
        for ev in rx {
            match ev {
                Event::Done(s, n, el) => log(&format!("  sum {s:>3} done: {n} round solves, {el:.0?}")),
                Event::Save(next, f, s) => {
                    if let Some(save) = opts.checkpoint {
                        save(next, &f, &s);
                    }
                }
            }
        }
    });
    for (dst, src) in first.iter_mut().zip(&fa) {
        *dst = f64::from_bits(src.load(Ordering::Relaxed));
    }
    for (dst, src) in second.iter_mut().zip(&sa) {
        *dst = f64::from_bits(src.load(Ordering::Relaxed));
    }
}

/// The single-round rule proved optimal in the numbers-only model without the bonus:
/// hit iff s (s - k) < 650 - (sum of squares), k = non-zero cards held. It plays for
/// points only, ignoring the totals.
pub fn proven_rule(v: &View) -> bool {
    let m = v.hand;
    let (mut s, mut k, mut q) = (0i64, 0i64, 0i64);
    for n in 1..13 {
        if m >> n & 1 == 1 {
            s += n;
            k += 1;
            q += n * n;
        }
    }
    s * (s - k) < 650 - q
}

/// The strategy card's endgame rules with one opponent (as `sim_engine::endgame`): stay if
/// banking reaches the target, beats an opponent who is out and leads one still in by
/// more than `lead`; hit if an opponent who is out has reached the target and is not
/// behind. `None` when neither applies.
pub fn endgame(v: &View, lead: u32) -> Option<bool> {
    let mine = v.total + v.sum;
    let opp = v.opp_total + v.opp_round;
    let (active, done) = if v.opp_in { (opp, 0) } else { (0, opp) };
    if mine >= v.target && mine > done && mine > active + lead {
        return Some(false);
    }
    if done >= v.target && done >= mine {
        return Some(true);
    }
    None
}

/// Threshold rule: with k numbers, hit while they add up to less than `stay[k - 1]`.
fn below(v: &View, stay: &[u32; 6]) -> bool {
    let k = v.hand.count_ones() as usize;
    (1..=6).contains(&k) && v.sum < stay[k - 1]
}

/// The strategy card in this game (numbers only, so no Second Chance or targets): stay at
/// 25, 27, 29, 31, 40 with 2 to 6 numbers, with the endgame rules (margin 20).
pub fn card_rule(v: &View) -> bool {
    endgame(v, 20).unwrap_or_else(|| below(v, &[13, 25, 27, 29, 31, 40]))
}

/// The strategy card's two-player line: stay at 25, 25, 25, 27, 36 with 2 to 6 numbers,
/// with the endgame rules (margin 20).
pub fn card2_rule(v: &View) -> bool {
    endgame(v, 20).unwrap_or_else(|| below(v, &[13, 25, 25, 25, 27, 36]))
}

/// Endgame rule E3 with one opponent (as `sim_engine::behind_near_target`): your projected
/// total is within `within` points of the target and the opponent's is at least yours.
pub fn behind_near_target(v: &View, within: u32) -> bool {
    let mine = v.total + v.sum;
    mine + within >= v.target && v.opp_total + v.opp_round >= mine
}

/// The strategy card's two-player line as it stands: [`card2_rule`] plus endgame rule E3
/// at 20 points, checked after the other endgame rules as on the card.
pub fn card3_rule(v: &View) -> bool {
    endgame(v, 20).unwrap_or_else(|| behind_near_target(v, 20) || below(v, &[13, 25, 25, 25, 27, 36]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    /// Memo key: both hands, both statuses, the deck, whose turn.
    type Key = (u16, u16, u8, u8, Vec<i32>, bool);

    /// Independent brute force over the full round state, for a small deck.
    struct Naive<'a> {
        r: &'a DuelRules,
        u: &'a [f64],
        w: usize,
        pa: Play,
        pb: Play,
        /// Banked totals (first player, dealer), seen only by rules.
        totals: (u32, u32),
        memo: HashMap<Key, f64>,
    }

    /// Status: 0 in, 1 stayed, 2 busted.
    impl Naive<'_> {
        fn score(&self, m: u16, st: u8) -> u32 {
            if st == 2 {
                return 0;
            }
            let s: u32 = (0..16).filter(|n| m >> n & 1 == 1).sum();
            s + if m.count_ones() == self.r.seven { self.r.bonus } else { 0 }
        }

        fn value(&mut self, na: u16, nb: u16, sa: u8, sb: u8, deck: Vec<i32>, a_turn: bool) -> f64 {
            let over = (sa != 0 && sb != 0) || na.count_ones() == self.r.seven || nb.count_ones() == self.r.seven;
            if over {
                let (x, y) = (self.score(na, sa), self.score(nb, sb));
                return self.u[x as usize * self.w + y as usize];
            }
            // Skip a player who is out.
            let a_turn = if a_turn && sa != 0 { false } else if !a_turn && sb != 0 { true } else { a_turn };
            let key = (na, nb, sa, sb, deck.clone(), a_turn);
            if let Some(&v) = self.memo.get(&key) {
                return v;
            }
            let (mine, play) = if a_turn { (na, self.pa) } else { (nb, self.pb) };
            let sum = |m: u16| (0..16).filter(|n| m >> n & 1 == 1).sum::<u32>();
            let (theirs, their_st) = if a_turn { (nb, sb) } else { (na, sa) };
            let (total, opp_total) = if a_turn { self.totals } else { (self.totals.1, self.totals.0) };
            let view = View {
                hand: mine,
                sum: sum(mine),
                total,
                opp_total,
                opp_round: if their_st == 2 { 0 } else { sum(theirs) },
                opp_in: their_st == 0,
                target: self.r.target,
            };
            let total: i32 = deck.iter().sum();
            let mut hit = 0.0;
            for n in 0..deck.len() {
                if deck[n] == 0 {
                    continue;
                }
                let mut d = deck.clone();
                d[n] -= 1;
                let p = deck[n] as f64 / total as f64;
                let bust = mine >> n & 1 == 1;
                let v = match (a_turn, bust) {
                    (true, true) => self.value(na, nb, 2, sb, d, false),
                    (true, false) => self.value(na | 1 << n, nb, sa, sb, d, false),
                    (false, true) => self.value(na, nb, sa, 2, d, true),
                    (false, false) => self.value(na, nb | 1 << n, sa, sb, d, true),
                };
                hit += p * v;
            }
            let v = if mine == 0 {
                hit
            } else {
                let stay = if a_turn { self.value(na, nb, 1, sb, deck, false) } else { self.value(na, nb, sa, 1, deck, true) };
                match (play, a_turn) {
                    (Play::Optimal, true) => hit.max(stay),
                    (Play::Optimal, false) => hit.min(stay),
                    (Play::Rule(f), _) => if f(&view) { hit } else { stay },
                }
            };
            self.memo.insert(key, v);
            v
        }
    }

    fn small() -> DuelRules {
        DuelRules { counts: vec![1, 1, 2, 3, 2], seven: 4, bonus: 5, target: 14 }
    }

    fn lowish(v: &View) -> bool {
        v.sum < 5
    }

    /// Uses every part of the view: the endgame rules, then a threshold.
    fn ending(v: &View) -> bool {
        endgame(v, 2).unwrap_or(v.sum < 4 + v.hand.count_ones())
    }

    #[test]
    fn round_matches_brute_force() {
        let r = small();
        let mut duel = Duel::new(r.clone());
        let w = duel.width;
        // An arbitrary end-of-round table.
        let u: Vec<f64> = (0..w * w).map(|i| ((i * 7919) % 101) as f64 / 100.0).collect();
        let uvs: Vec<Vs> = u.iter().map(|&v| Vs { v, s: 0.0 }).collect();
        let cases = [
            (Play::Optimal, Play::Optimal),
            (Play::Rule(lowish), Play::Optimal),
            (Play::Optimal, Play::Rule(lowish)),
            (Play::Rule(ending), Play::Optimal),
            (Play::Optimal, Play::Rule(ending)),
        ];
        for totals in [(0, 0), (6, 9), (9, 6), (12, 11)] {
            for (pa, pb) in cases {
                let got = duel.round(&uvs, pa, pb, totals).v;
                let mut naive = Naive { r: &r, u: &u, w, pa, pb, totals, memo: HashMap::new() };
                let deck: Vec<i32> = r.counts.iter().map(|&c| c as i32).collect();
                let want = naive.value(0, 0, 0, 0, deck, true);
                assert!((got - want).abs() < 1e-12, "{totals:?}: {got} vs {want}");
            }
        }
    }

    #[test]
    fn card3_adds_e3_to_the_two_player_line() {
        // 10 + 11 + 12 = 33 with three numbers: the two-player line stays.
        let v = View { hand: 1 << 10 | 1 << 11 | 1 << 12, sum: 33, total: 160, opp_total: 195, opp_round: 0, opp_in: false, target: 200 };
        assert!(!card2_rule(&v));
        // Projected 193, within 20 of 200, and the opponent has 195: E3 says hit.
        assert!(card3_rule(&v));
        // The opponent at 190 is behind: E3 does not apply.
        assert!(!card3_rule(&View { opp_total: 190, ..v }));
        // Still in with 2 points this round: 197 is ahead of 193, so hit.
        assert!(card3_rule(&View { opp_total: 195, opp_round: 2, opp_in: true, ..v }));
        // Too far from the target for E3.
        assert!(!card3_rule(&View { total: 140, opp_total: 175, ..v }));
        // Banking reaches 200 and leads by more than 20: the stay rule comes first.
        assert!(!card3_rule(&View { total: 170, opp_total: 150, opp_round: 0, opp_in: true, ..v }));
    }

    #[test]
    fn slope_is_the_chance_of_a_scoreless_round() {
        let r = small();
        let mut duel = Duel::new(r.clone());
        let w = duel.width;
        let base: Vec<f64> = (0..w * w).map(|i| ((i * 31) % 17) as f64 / 16.0).collect();
        let at = |duel: &mut Duel, l: f64| {
            let u: Vec<Vs> = base.iter().enumerate().map(|(i, &v)| if i == 0 { Vs { v: l, s: 1.0 } } else { Vs { v, s: 0.0 } }).collect();
            duel.round(&u, Play::Optimal, Play::Optimal, (0, 0))
        };
        let (r1, r2) = (at(&mut duel, 0.30), at(&mut duel, 0.30 + 1e-7));
        assert!(((r2.v - r1.v) / 1e-7 - r1.s).abs() < 1e-6, "{} vs {}", (r2.v - r1.v) / 1e-7, r1.s);
        assert!(r1.s > 0.0 && r1.s < 1.0);
    }

    #[test]
    fn game_matches_value_iteration() {
        let r = small();
        let t = r.target as usize;
        let optimal = solve_game(r.clone(), Play::Optimal, Play::Optimal, &mut |_| {});
        // Two threads send most diagonals down the whole-pair-per-thread path.
        for (x, y, hint, threads) in [
            (Play::Optimal, Play::Optimal, None, 0),
            (Play::Optimal, Play::Optimal, None, 2),
            (Play::Rule(lowish), Play::Optimal, None, 32),
            (Play::Rule(ending), Play::Optimal, None, 2),
            (Play::Rule(ending), Play::Optimal, Some(&optimal.first[..]), 2),
        ] {
            let g = solve_game_with(r.clone(), x, y, &SolveOpts { hint, threads, ..Default::default() }, &mut |_| {});
            // Plain value iteration with the brute-force round.
            let (mut wx, mut wy) = (vec![0.5; t * t], vec![0.5; t * t]);
            let w = Duel::new(r.clone()).width;
            for _ in 0..60 {
                let (ox, oy) = (wx.clone(), wy.clone());
                for (tab, other, pa, pb) in [(&mut wx, &oy, x, y), (&mut wy, &ox, y, x)] {
                    for a in 0..t as u32 {
                        for b in 0..t as u32 {
                            let mut u = vec![0.0; w * w];
                            for xa in 0..w as u32 {
                                for yb in 0..w as u32 {
                                    let (a2, b2) = (a + xa, b + yb);
                                    u[xa as usize * w + yb as usize] = if a2 >= r.target || b2 >= r.target {
                                        if a2 > b2 { 1.0 } else if a2 == b2 { 0.5 } else { 0.0 }
                                    } else {
                                        1.0 - other[(b2 as usize) * t + a2 as usize]
                                    };
                                }
                            }
                            let mut naive = Naive { r: &r, u: &u, w, pa, pb, totals: (a, b), memo: HashMap::new() };
                            let deck: Vec<i32> = r.counts.iter().map(|&c| c as i32).collect();
                            tab[a as usize * t + b as usize] = naive.value(0, 0, 0, 0, deck, true);
                        }
                    }
                }
            }
            for i in 0..t * t {
                assert!((g.first[i] - wx[i]).abs() < 1e-9, "first {i}: {} vs {}", g.first[i], wx[i]);
                assert!((g.second[i] - wy[i]).abs() < 1e-9, "second {i}: {} vs {}", g.second[i], wy[i]);
            }
        }
    }

    #[test]
    fn resuming_from_a_checkpoint_is_bit_identical() {
        let r = small();
        for (x, threads) in [(Play::Rule(lowish), 2), (Play::Optimal, 0)] {
            let full = solve_game_with(r.clone(), x, Play::Optimal, &SolveOpts { threads, ..Default::default() }, &mut |_| {});
            let saved = std::cell::RefCell::new(None);
            let save = |next: u32, f: &[f64], s: &[f64]| *saved.borrow_mut() = Some((next, f.to_vec(), s.to_vec()));
            let opts = SolveOpts { threads, lowest_sum: 10, checkpoint: Some(&save), ..Default::default() };
            solve_game_with(r.clone(), x, Play::Optimal, &opts, &mut |_| {});
            let (next_sum, f, s) = saved.into_inner().expect("a checkpoint at sum 10");
            assert_eq!(next_sum, 9);
            let resume = Some(Resume { first: &f, second: &s, next_sum });
            let g = solve_game_with(r.clone(), x, Play::Optimal, &SolveOpts { threads, resume, ..Default::default() }, &mut |_| {});
            for i in 0..full.first.len() {
                assert_eq!(full.first[i].to_bits(), g.first[i].to_bits(), "first {i}");
                assert_eq!(full.second[i].to_bits(), g.second[i].to_bits(), "second {i}");
            }
        }
    }
}
