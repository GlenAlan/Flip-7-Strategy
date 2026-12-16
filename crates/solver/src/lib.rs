//! Exact single-round hit/stay solver.
//!
//! Model (the default [`Objective::points`] reproduces the original Python prototype):
//! - Maximise the expected utility of your round score. By default utility = points;
//!   pass a win-probability curve to play for the win instead (see `sim-strategies`).
//! - Optional [`Hazards`]: after each card you take, before your next decision, other
//!   players may end your round (Freeze, or someone else collecting seven numbers: you
//!   bank what you have) or make you flip three cards.
//! - The deck is known: by default a full deck minus your own cards; pass any
//!   remaining deck to account for cards visible elsewhere (card counting).
//! - Freeze and Flip Three are played on opponents, so for you they are "null" draws
//!   (you just choose again) and are left out of the deck.
//! - A Second Chance drawn while holding one is given away; a duplicate discarded with
//!   a Second Chance is not tracked; at most one copy of each modifier is held.
//!
//! State: numbers held (13 bits), modifiers held (6 bits), Second Chance held,
//! Second Chances drawn so far. Values are computed bottom-up: every successor of a
//! state has a numerically larger card mask, or the same mask with fewer Second
//! Chances / no Second Chance held, so one ordered sweep suffices.

pub const NUMBERS: usize = 13;
/// Modifier bits: +2, +4, +6, +8, +10, x2.
pub const MODS: usize = 6;
const X2_BIT: usize = 5;
const PLUS: [u32; 5] = [2, 4, 6, 8, 10];
const MASK_BITS: u32 = (NUMBERS + MODS) as u32;
const MASKS: usize = 1 << MASK_BITS;
const NUM_MASK: u32 = (1 << NUMBERS) - 1;

use rayon::prelude::*;

pub mod duel;
pub mod solo;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Hand {
    /// Bit `n` = holds number `n`.
    pub numbers: u16,
    /// Bits as [`MODS`].
    pub mods: u8,
    pub second_chance: bool,
}

impl Hand {
    pub fn of_numbers(nums: &[u8]) -> Self {
        Hand { numbers: nums.iter().fold(0, |m, &n| m | 1 << n), ..Hand::default() }
    }

    fn mask(&self) -> u32 {
        self.numbers as u32 | (self.mods as u32) << NUMBERS
    }

    pub fn number_sum(&self) -> u32 {
        (0..NUMBERS as u32).filter(|n| self.numbers >> n & 1 == 1).sum()
    }

    pub fn score(&self) -> u32 {
        score(self.mask())
    }
}

/// Cards left in the draw pile (null cards excluded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Deck {
    pub numbers: [u8; NUMBERS],
    pub mods: [u8; MODS],
    pub second_chances: u8,
}

impl Deck {
    /// A full deck: n copies of n (one 0), one of each modifier, three Second Chances.
    pub fn full() -> Self {
        let mut numbers = [0u8; NUMBERS];
        for (n, c) in numbers.iter_mut().enumerate() {
            *c = (n as u8).max(1);
        }
        Deck { numbers, mods: [1; MODS], second_chances: 3 }
    }

    /// `decks` full decks shuffled together (one per 18 players).
    pub fn for_decks(decks: u8) -> Self {
        let mut d = Deck::full();
        for c in d.numbers.iter_mut().chain(d.mods.iter_mut()) {
            *c *= decks;
        }
        d.second_chances *= decks;
        d
    }

    /// A full deck minus the cards in `hand`.
    pub fn full_minus(hand: &Hand) -> Self {
        let mut d = Deck::full();
        for (n, c) in d.numbers.iter_mut().enumerate() {
            if hand.numbers >> n & 1 == 1 {
                *c -= 1;
            }
        }
        for (i, c) in d.mods.iter_mut().enumerate() {
            if hand.mods >> i & 1 == 1 {
                *c = 0;
            }
        }
        d.second_chances -= hand.second_chance as u8;
        d
    }
}

#[inline]
fn score(mask: u32) -> u32 {
    let nums = mask & NUM_MASK;
    let mods = mask >> NUMBERS;
    let mut s: u32 = (0..NUMBERS as u32).filter(|n| nums >> n & 1 == 1).sum();
    if mods >> X2_BIT & 1 == 1 {
        s *= 2;
    }
    for (i, v) in PLUS.iter().enumerate() {
        if mods >> i & 1 == 1 {
            s += v;
        }
    }
    if nums.count_ones() == 7 {
        s += 15;
    }
    s
}

/// Largest round score the default utility table covers (one deck: 171).
pub const MAX_POINTS: usize = 256;

/// What can happen to you between your decisions (per turn cycle).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Hazards {
    /// Chance that after you take a card (and survive it), your round ends before your
    /// next decision with your hand banked: you are frozen, or someone else collects
    /// seven numbers.
    pub stop: f64,
    /// Chance that someone makes you flip three cards before your next decision.
    pub flip_three: f64,
}

/// What the solver maximises.
#[derive(Clone, Debug, PartialEq)]
pub struct Objective {
    /// Utility of ending the round with `p` points (`p` past the end uses the last entry).
    pub utility: Vec<f64>,
    pub hazards: Hazards,
}

impl Objective {
    /// Expected points, nothing interferes: the original model.
    pub fn points() -> Self {
        Objective { utility: (0..MAX_POINTS).map(|p| p as f64).collect(), hazards: Hazards::default() }
    }

    pub fn with_hazards(mut self, hazards: Hazards) -> Self {
        self.hazards = hazards;
        self
    }

    #[inline]
    pub fn u(&self, points: u32) -> f64 {
        self.utility[(points as usize).min(self.utility.len() - 1)]
    }
}

impl Default for Objective {
    fn default() -> Self {
        Self::points()
    }
}

/// Value of one state: playing optimally (or by the given policy) from here, and
/// hitting exactly once from here.
#[derive(Clone, Copy, Debug, Default)]
struct Entry {
    value: f64,
    hit: f64,
}

/// Values only needed while solving the group below.
#[derive(Clone, Copy, Debug, Default)]
struct Aux {
    /// Value after drawing into this state, before your next decision (hazards applied).
    cont: f64,
    /// Value when forced to draw one / two more cards from here, then deciding.
    f1: f64,
    f2: f64,
}

/// Values of every state reachable from a start hand.
///
/// States are grouped by how many cards are held (the popcount of the card mask).
/// Every draw adds exactly one card or keeps the same mask, so a group depends only on
/// the next group up and on itself: groups are solved top-down, each in parallel.
pub struct Solution {
    start: Hand,
    deck: Deck,
    objective: Objective,
    /// (Second Chances seen, held) combinations per mask: `(sc_total + 1) * 2`.
    slots: usize,
    /// mask -> index within its group (`u32::MAX` = unreachable).
    pos: Vec<u32>,
    /// Per group: `slots` entries per mask, slot = `seen * 2 + held`.
    groups: Vec<Vec<Entry>>,
}

impl Solution {
    fn entry(&self, hand: &Hand, seen: u32) -> Entry {
        let mask = hand.mask();
        let p = self.pos[mask as usize];
        assert!(p != u32::MAX, "hand is not reachable from the start hand");
        let slot = (seen * 2 + hand.second_chance as u32) as usize;
        self.groups[mask.count_ones() as usize][p as usize * self.slots + slot]
    }

    /// Expected utility (by default: points) from `hand`, a superset of the start hand,
    /// when playing optimally. `seen` = Second Chances drawn since the start hand.
    pub fn value(&self, hand: &Hand, seen: u32) -> f64 {
        self.entry(hand, seen).value
    }

    /// Expected utility if you hit once from `hand` and play optimally after.
    pub fn hit_value(&self, hand: &Hand, seen: u32) -> f64 {
        self.entry(hand, seen).hit
    }

    pub fn should_hit(&self, hand: &Hand, seen: u32) -> bool {
        hand.numbers.count_ones() < 7 && self.hit_value(hand, seen) > self.objective.u(hand.score())
    }

    /// Hit/stay for every hand key `numbers | mods << 13 | second_chance << 19` (the
    /// engine's `hand_key` layout), one bit per key. Hands not reachable from the start
    /// hand stay. A held Second Chance is assumed to be the only one drawn so far.
    pub fn decision_bits(&self) -> Vec<u32> {
        const WORDS: usize = (1 << 20) / 32;
        let mut bits = vec![0u32; WORDS];
        bits.par_chunks_mut(512).enumerate().for_each(|(ci, chunk)| {
            for (wi, w) in chunk.iter_mut().enumerate() {
                let base = ((ci * 512 + wi) * 32) as u32;
                for b in 0..32 {
                    if self.key_hits(base + b) {
                        *w |= 1 << b;
                    }
                }
            }
        });
        bits
    }

    fn key_hits(&self, key: u32) -> bool {
        let mask = key & (MASKS as u32 - 1);
        if self.pos[mask as usize] == u32::MAX {
            return false;
        }
        let mut held = key >> MASK_BITS & 1 == 1;
        let mut seen = (held && !self.start.second_chance) as u32;
        if seen > self.deck.second_chances as u32 {
            (held, seen) = (false, 0);
        }
        let hand = Hand { numbers: (mask & NUM_MASK) as u16, mods: (mask >> NUMBERS) as u8, second_chance: held };
        self.should_hit(&hand, seen)
    }

    /// Expected points of the start position (from an empty hand: of the whole round).
    pub fn start_value(&self) -> f64 {
        if self.start.mask() == 0 && !self.start.second_chance {
            // You always take the first card.
            self.hit_value(&self.start, 0)
        } else {
            self.value(&self.start, 0)
        }
    }

    pub fn deck(&self) -> &Deck {
        &self.deck
    }
}

/// What to do in each state: `None` = play optimally, `Some(f)` = hit iff `f(hand)`.
type Policy<'a> = Option<&'a (dyn Fn(&Hand) -> bool + Sync)>;

/// Solve optimal play (expected points) from `start` with `deck` remaining.
pub fn solve(start: Hand, deck: Deck) -> Solution {
    run(start, deck, None, &Objective::points())
}

/// Solve optimal play for any objective.
pub fn solve_with(start: Hand, deck: Deck, objective: &Objective) -> Solution {
    run(start, deck, None, objective)
}

/// Expected points of a fixed policy (`hit(hand)` = take a card), played from an empty
/// hand with a full deck. The first card is always taken.
pub fn evaluate(hit: &(dyn Fn(&Hand) -> bool + Sync)) -> f64 {
    evaluate_with(hit, &Objective::points())
}

/// Expected utility of a fixed policy under `objective`, from an empty hand.
pub fn evaluate_with(hit: &(dyn Fn(&Hand) -> bool + Sync), objective: &Objective) -> f64 {
    run(Hand::default(), Deck::full(), Some(hit), objective).start_value()
}

struct Ctx<'a> {
    obj: &'a Objective,
    deck: Deck,
    start_mask: u32,
    start_held: bool,
    sc_total: u32,
    slots: usize,
    pos: &'a [u32],
    policy: Policy<'a>,
}

fn run(start: Hand, deck: Deck, policy: Policy, objective: &Objective) -> Solution {
    let sc_total = deck.second_chances as u32;
    let slots = (sc_total as usize + 1) * 2;
    let start_mask = start.mask();

    // Reachable masks (supersets of the start, at most 7 numbers), grouped by size.
    let mut order: Vec<Vec<u32>> = vec![Vec::new(); MASK_BITS as usize + 1];
    let mut pos = vec![u32::MAX; MASKS];
    for mask in 0..MASKS as u32 {
        if mask & start_mask == start_mask && (mask & NUM_MASK).count_ones() <= 7 {
            let g = &mut order[mask.count_ones() as usize];
            pos[mask as usize] = g.len() as u32;
            g.push(mask);
        }
    }

    let ctx = Ctx { obj: objective, deck, start_mask, start_held: start.second_chance, sc_total, slots, pos: &pos, policy };
    let mut groups: Vec<Vec<Entry>> = order.iter().map(|g| vec![Entry::default(); g.len() * slots]).collect();
    // Without hazards the value after a draw is just the next state's value, so the
    // auxiliary values are only computed (and stored) when there are hazards.
    let hz = objective.hazards;
    let (any_hazard, f3) = (hz.stop > 0.0 || hz.flip_three > 0.0, hz.flip_three > 0.0);
    let mut aux_next: Vec<Aux> = Vec::new();
    for k in (0..=MASK_BITS as usize).rev() {
        let (lower, upper) = groups.split_at_mut(k + 1);
        let next: &[Entry] = upper.first().map(Vec::as_slice).unwrap_or(&[]);
        let masks = &order[k];
        if !any_hazard {
            lower[k]
                .par_chunks_mut(slots)
                .zip(masks.par_iter())
                .with_min_len(64)
                .for_each(|(out, &mask)| solve_mask::<false, false>(&ctx, mask, out, &mut [], next, &[]));
            continue;
        }
        let mut aux = vec![Aux::default(); masks.len() * slots];
        lower[k].par_chunks_mut(slots).zip(aux.par_chunks_mut(slots)).zip(masks.par_iter()).with_min_len(64).for_each(
            |((out, aux), &mask)| {
                if f3 {
                    solve_mask::<true, true>(&ctx, mask, out, aux, next, &aux_next)
                } else {
                    solve_mask::<true, false>(&ctx, mask, out, aux, next, &aux_next)
                }
            },
        );
        aux_next = aux;
    }
    Solution { start, deck, objective: objective.clone(), slots, pos, groups }
}

/// Running sums over the possible next cards. The forced-draw sums are only needed
/// when there is a Flip Three hazard (`F3`), and skipping them halves the work.
#[derive(Clone, Copy, Default)]
struct Sums<const F3: bool> {
    cards: u32,
    cont: f64,
    value: f64,
    f1: f64,
    f2: f64,
}

impl<const F3: bool> Sums<F3> {
    #[inline]
    fn add(&mut self, cnt: u32, e: Entry, a: Aux) {
        let w = cnt as f64;
        self.cards += cnt;
        self.cont += w * a.cont;
        if F3 {
            self.value += w * e.value;
            self.f1 += w * a.f1;
            self.f2 += w * a.f2;
        }
    }

    #[inline]
    fn add_terminal(&mut self, cnt: u32, u: f64) {
        self.add(cnt, Entry { value: u, hit: u }, Aux { cont: u, f1: u, f2: u });
    }

    /// Finish one state: (entry, aux) from the sums, the stay utility and the policy.
    #[inline]
    fn finish(&self, stay: f64, hz: Hazards, decide: impl FnOnce(f64) -> f64) -> (Entry, Aux) {
        let t = self.cards as f64;
        let hit = if self.cards == 0 { stay } else { self.cont / t };
        let value = decide(hit);
        if self.cards == 0 || !F3 {
            let cont = if hz.stop == 0.0 { value } else { hz.stop * stay + (1.0 - hz.stop) * value };
            return (Entry { value, hit }, Aux { cont, f1: value, f2: value });
        }
        let (f1, f2, f3) = (self.value / t, self.f1 / t, self.f2 / t);
        let cont = hz.stop * stay + hz.flip_three * f3 + (1.0 - hz.stop - hz.flip_three) * value;
        (Entry { value, hit }, Aux { cont, f1, f2 })
    }
}

/// Fill the `slots` entries of one mask, given the solved group above it.
#[inline]
fn solve_mask<const HZ: bool, const F3: bool>(
    c: &Ctx,
    mask: u32,
    out: &mut [Entry],
    aux: &mut [Aux],
    next: &[Entry],
    next_aux: &[Aux],
) {
    let stay = c.obj.u(score(mask));
    if (mask & NUM_MASK).count_ones() == 7 {
        out.fill(Entry { value: stay, hit: stay });
        if HZ {
            aux.fill(Aux { cont: stay, f1: stay, f2: stay });
        }
        return;
    }
    let bust = c.obj.u(0);
    // Without hazards the continuation is the state's value (see `run`).
    let plain = |e: Entry| Aux { cont: e.value, f1: e.value, f2: e.value };
    let up = |bit: u32, slot: usize| {
        let i = c.pos[(mask | bit) as usize] as usize * c.slots + slot;
        (next[i], if HZ { next_aux[i] } else { plain(next[i]) })
    };
    // Seen descending, then not-held before held: same-mask successors come first.
    for seen in (0..=c.sc_total).rev() {
        for held in [false, true] {
            // Without the start's Second Chance, "held" needs one drawn since.
            if held && !c.start_held && seen == 0 {
                continue;
            }
            let slot = (seen * 2 + held as u32) as usize;
            let mut sums = Sums::<F3>::default();
            for n in 0..NUMBERS {
                let bit = 1u32 << n;
                let has = mask & bit != 0;
                let drawn_since_start = has && c.start_mask & bit == 0;
                let cnt = c.deck.numbers[n] as u32 - drawn_since_start as u32;
                if cnt == 0 {
                    continue;
                }
                if !has {
                    let (e, a) = up(bit, slot);
                    sums.add(cnt, e, a);
                } else if held {
                    // Duplicate: discard it with the Second Chance.
                    let s0 = seen as usize * 2;
                    sums.add(cnt, out[s0], if HZ { aux[s0] } else { plain(out[s0]) });
                } else {
                    sums.add_terminal(cnt, bust);
                }
            }
            for (i, &copies) in c.deck.mods.iter().enumerate() {
                let bit = 1u32 << (NUMBERS + i);
                if mask & bit == 0 && copies > 0 {
                    let (e, a) = up(bit, slot);
                    sums.add(copies as u32, e, a);
                }
            }
            let sc_left = c.sc_total - seen;
            if sc_left > 0 {
                let s1 = (seen as usize + 1) * 2 + 1;
                sums.add(sc_left, out[s1], if HZ { aux[s1] } else { plain(out[s1]) });
            }
            let (e, a) = sums.finish(stay, c.obj.hazards, |hit| match c.policy {
                None => stay.max(hit),
                Some(f) => {
                    let hand = Hand { numbers: (mask & NUM_MASK) as u16, mods: (mask >> NUMBERS) as u8, second_chance: held };
                    if mask == 0 || f(&hand) { hit } else { stay }
                }
            });
            out[slot] = e;
            if HZ {
                aux[slot] = a;
            }
        }
    }
}

// ---- one-step look-ahead ----------------------------------------------------------------

/// One-step look-ahead in the single-round model: `(gain, loss)` where `gain` is the
/// total points one more card would add, summed over the cards that are safe to draw,
/// and `loss` is the points you hold times the number of cards that would bust you.
/// Hitting once and then stopping beats stopping now exactly when `gain > loss`
/// (both sides are the expectations multiplied by the number of cards left).
/// Holding a Second Chance, a duplicate costs nothing, so `loss` is 0.
pub fn lookahead(hand: &Hand, deck: &Deck) -> (u64, u64) {
    let k = hand.numbers.count_ones();
    let now = hand.score() as u64;
    let doubled = hand.mods >> X2_BIT & 1 == 1;
    let mult = if doubled { 2 } else { 1 };
    let plus: u64 = PLUS.iter().enumerate().filter(|(i, _)| hand.mods >> i & 1 == 1).map(|(_, &v)| v as u64).sum();
    let sum = hand.number_sum() as u64;
    let (mut gain, mut loss) = (0u64, 0u64);
    for (n, &c) in deck.numbers.iter().enumerate() {
        let c = c as u64;
        if c == 0 {
            continue;
        }
        if hand.numbers >> n & 1 == 1 {
            if !hand.second_chance {
                loss += c * now;
            }
        } else {
            let after = (sum + n as u64) * mult + plus + if k + 1 == 7 { 15 } else { 0 };
            gain += c * (after - now);
        }
    }
    for (i, &c) in deck.mods.iter().enumerate() {
        if c > 0 && hand.mods >> i & 1 == 0 {
            gain += c as u64 * if i == X2_BIT { sum * mult } else { PLUS[i] as u64 };
        }
    }
    (gain, loss)
}

/// The one-step look-ahead decision with a full deck minus your own hand.
pub fn lookahead_hit(hand: &Hand) -> bool {
    let (gain, loss) = lookahead(hand, &Deck::full_minus(hand));
    hand.numbers == 0 || gain > loss
}

// ---- fast in-game solver --------------------------------------------------------------

/// A hand as the engine sees it mid-round.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LiveHand {
    pub numbers: u16,
    /// Number of x2 cards held.
    pub doubles: u8,
    /// Sum of +N cards held.
    pub bonus: u8,
    pub second_chance: bool,
}

impl LiveHand {
    /// Score holding number set `numbers` (`count` of them), with `doubles` x2 cards and
    /// `bonus` from +N cards in total.
    #[inline]
    fn score_with(numbers: u32, count: u32, doubles: u32, bonus: u32) -> u32 {
        let sum: u32 = (0..NUMBERS as u32).filter(|n| numbers >> n & 1 == 1).sum();
        (sum << doubles) + bonus + if count == 7 { 15 } else { 0 }
    }
}

/// Result of [`Decider::evaluate`], in utility units.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Eval {
    /// Hit once, then play optimally.
    pub hit: f64,
    /// Stay now.
    pub stay: f64,
    /// Forced to flip three cards now, then play optimally.
    pub flip_three: f64,
}

impl Eval {
    pub fn best(&self) -> f64 {
        self.hit.max(self.stay)
    }
}

/// Second Chance slots per state the in-game solver supports: up to 7 in the deck
/// (two decks hold 6).
const MAX_SLOTS: usize = 16;

/// Fast exact solve from a live hand against the actual remaining deck, for decisions
/// inside simulations (card counting). Only states reachable from the hand are solved,
/// so one call takes microseconds. [`Decider::evaluate`] treats modifier cards still in
/// the deck like action cards (drawn without changing your hand);
/// [`Decider::evaluate_with_mods`] tracks them exactly, at up to 64 times the cost.
/// Modifiers can only help the hand that draws them, so with a utility that never
/// decreases in points (and no hazards) the blank-modifier hit value is a lower bound:
/// "hit" from `evaluate` is also the exact answer.
#[derive(Clone, Default)]
pub struct Decider {
    /// Per free-card subset and slot: (entry, aux).
    buf: Vec<(Entry, Aux)>,
}

impl Decider {
    pub fn new() -> Self {
        Self::default()
    }

    /// `numbers_left[n]`: copies of `n` in the deck; `second_chances_left`: Second
    /// Chances in the deck. Modifiers left in the deck count as blanks.
    pub fn evaluate(&mut self, hand: LiveHand, numbers_left: &[u8; NUMBERS], second_chances_left: u32, obj: &Objective) -> Eval {
        self.evaluate_with_mods(hand, numbers_left, &[0; MODS], second_chances_left, obj)
    }

    /// As [`Decider::evaluate`], with `mods_left[i]` copies of modifier `i` (+2, +4, +6,
    /// +8, +10, x2) in the deck. Drawing a modifier adds it to the hand; further copies
    /// of the same modifier (only possible with several decks) then count as blanks.
    pub fn evaluate_with_mods(
        &mut self,
        hand: LiveHand,
        numbers_left: &[u8; NUMBERS],
        mods_left: &[u8; MODS],
        second_chances_left: u32,
        obj: &Objective,
    ) -> Eval {
        let held = hand.numbers as u32 & NUM_MASK;
        let k = held.count_ones();
        let (doubles, bonus) = (hand.doubles as u32, hand.bonus as u32);
        let stay0 = obj.u(LiveHand::score_with(held, k, doubles, bonus));
        if k >= 7 {
            return Eval { hit: stay0, stay: stay0, flip_three: stay0 };
        }
        // Free cards: numbers you do not hold (bits 0..fnum), then modifiers (above).
        let mut free = [0usize; NUMBERS + MODS];
        let mut count = [0u32; NUMBERS + MODS];
        let mut f = 0;
        let mut danger0 = 0u32;
        for (n, &c) in numbers_left.iter().enumerate() {
            if held >> n & 1 == 1 {
                danger0 += c as u32;
            } else if c > 0 {
                (free[f], count[f]) = (n, c as u32);
                f += 1;
            }
        }
        let fnum = f;
        for (i, &c) in mods_left.iter().enumerate() {
            if c > 0 {
                (free[f], count[f]) = (i, c as u32);
                f += 1;
            }
        }
        let num_bits = (1u32 << fnum) - 1;
        let room = 7 - k;
        let scl = second_chances_left.min(MAX_SLOTS as u32 / 2 - 1);
        let slots = (scl as usize + 1) * 2;
        let size = (1usize << f) * slots;
        if self.buf.len() < size {
            self.buf.resize(size, Default::default());
        }
        let bust = obj.u(0);
        let hz = obj.hazards;
        let start_held = hand.second_chance;
        let mut result = Eval { stay: stay0, ..Eval::default() };
        for m in (0..1u32 << f).rev() {
            let pc = (m & num_bits).count_ones();
            if pc > room {
                continue;
            }
            let mut nums = held;
            let mut danger = danger0;
            let (mut dbl, mut bon) = (doubles, bonus);
            for i in 0..f {
                if m >> i & 1 == 1 {
                    if i < fnum {
                        nums |= 1 << free[i];
                        danger += count[i] - 1;
                    } else if free[i] == X2_BIT {
                        dbl += 1;
                    } else {
                        bon += PLUS[free[i]];
                    }
                }
            }
            let stay = obj.u(LiveHand::score_with(nums, k + pc, dbl, bon));
            let base = m as usize * slots;
            if pc == room {
                let u = (Entry { value: stay, hit: stay }, Aux { cont: stay, f1: stay, f2: stay });
                self.buf[base..base + slots].fill(u);
                continue;
            }
            // Draws of a free card lead to other masks, already solved: sum them for
            // every slot at once (contiguous reads).
            let mut acc = [Sums::<true>::default(); MAX_SLOTS];
            for (i, &c) in count[..f].iter().enumerate() {
                if m >> i & 1 == 0 {
                    let off = (m as usize | 1 << i) * slots;
                    for (sl, sums) in acc[..slots].iter_mut().enumerate() {
                        let (e, a) = self.buf[off + sl];
                        sums.add(c, e, a);
                    }
                }
            }
            for seen in (0..=scl).rev() {
                for held_sc in [false, true] {
                    if held_sc && !start_held && seen == 0 {
                        continue;
                    }
                    let slot = (seen * 2 + held_sc as u32) as usize;
                    let mut sums = acc[slot];
                    if danger > 0 {
                        if held_sc {
                            let (e, a) = self.buf[base + seen as usize * 2];
                            sums.add(danger, e, a);
                        } else {
                            sums.add_terminal(danger, bust);
                        }
                    }
                    if scl > seen {
                        let (e, a) = self.buf[base + (seen as usize + 1) * 2 + 1];
                        sums.add(scl - seen, e, a);
                    }
                    let (e, a) = sums.finish(stay, hz, |hit| stay.max(hit));
                    if m == 0 && slot == start_held as usize {
                        result.hit = e.hit;
                        result.flip_three = if sums.cards == 0 { stay } else { sums.f2 / sums.cards as f64 };
                    }
                    self.buf[base + slot] = (e, a);
                }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Reference values from the Python prototype (scratch flip7_dp.py).
    const PY_OPTIMAL: f64 = 22.23177186224135;
    const PY_STAY25_SC: f64 = 22.133291328392293;
    const PY_STAY25: f64 = 21.017026145022953;

    fn close(a: f64, b: f64) -> bool {
        (a - b).abs() < 1e-9
    }

    #[test]
    fn matches_python_optimal_value() {
        let s = solve(Hand::default(), Deck::full());
        assert!(close(s.start_value(), PY_OPTIMAL), "{}", s.start_value());
    }

    #[test]
    fn matches_python_spot_decisions() {
        let s = solve(Hand::default(), Deck::full());
        let cases: [(&[u8], bool, f64); 4] = [
            (&[11, 12], false, 22.972015867069864),
            (&[6, 9, 10], false, 24.80425454431659),
            (&[2, 3, 4, 5, 6, 7], true, 38.00510039619329),
            (&[12, 11, 10, 9, 8, 7], false, 27.998523582051813),
        ];
        for (nums, hit, hv) in cases {
            let h = Hand::of_numbers(nums);
            assert_eq!(s.should_hit(&h, 0), hit, "{nums:?}");
            assert!(close(s.hit_value(&h, 0), hv), "{nums:?}: {}", s.hit_value(&h, 0));
        }
    }

    #[test]
    fn matches_python_policy_values() {
        let stay25 = evaluate(&|h: &Hand| h.number_sum() < 25);
        assert!(close(stay25, PY_STAY25), "{stay25}");
        let stay25_sc = evaluate(&|h: &Hand| h.second_chance || h.number_sum() < 25);
        assert!(close(stay25_sc, PY_STAY25_SC), "{stay25_sc}");
    }

    #[test]
    fn solving_from_a_midround_hand_agrees_with_the_full_solve() {
        let full = solve(Hand::default(), Deck::full());
        let h = Hand::of_numbers(&[3, 8, 10]);
        let part = solve(h, Deck::full_minus(&h));
        assert!(close(full.value(&h, 0), part.value(&h, 0)));
        assert_eq!(full.should_hit(&h, 0), part.should_hit(&h, 0));
    }

    #[test]
    fn hazards_and_utility_change_the_solution() {
        let base = solve(Hand::default(), Deck::full()).start_value();
        // Being stopped early costs expected points; so does Flip Three on balance.
        let hz = Objective::points().with_hazards(Hazards { stop: 0.1, flip_three: 0.0 });
        assert!(solve_with(Hand::default(), Deck::full(), &hz).start_value() < base);
        let hz = Objective::points().with_hazards(Hazards { stop: 0.0, flip_three: 0.1 });
        let v = solve_with(Hand::default(), Deck::full(), &hz).start_value();
        assert!(v != base && v.is_finite());
        // A step utility (only 30+ points count) makes you push harder.
        let step = Objective { utility: (0..MAX_POINTS).map(|p| (p >= 30) as u8 as f64).collect(), ..Objective::points() };
        let h = Hand::of_numbers(&[11, 12]);
        assert!(!solve(Hand::default(), Deck::full()).should_hit(&h, 0));
        assert!(solve_with(Hand::default(), Deck::full(), &step).should_hit(&h, 0));
    }

    #[test]
    fn decision_bits_match_should_hit() {
        let s = solve(Hand::default(), Deck::full());
        let bits = s.decision_bits();
        let get = |key: u32| bits[(key >> 5) as usize] >> (key & 31) & 1 == 1;
        for (nums, sc) in [(&[11u8, 12][..], false), (&[2, 3, 4, 5, 6, 7], false), (&[6, 9, 10], true), (&[5], false)] {
            let h = Hand { second_chance: sc, ..Hand::of_numbers(nums) };
            let key = h.numbers as u32 | (sc as u32) << 19;
            assert_eq!(get(key), s.should_hit(&h, sc as u32), "{nums:?}");
        }
        // Eight numbers can't happen: stay.
        assert!(!get(0xff));
    }

    #[test]
    fn decider_matches_the_full_solver_without_modifiers() {
        let objectives = [
            Objective::points(),
            Objective::points().with_hazards(Hazards { stop: 0.07, flip_three: 0.04 }),
            Objective { utility: (0..MAX_POINTS).map(|p| (p as f64 / 40.0).min(1.0).sqrt()).collect(), ..Objective::points() },
        ];
        let hands: [(&[u8], u8, bool); 5] =
            [(&[], 0, false), (&[7], 0, false), (&[3, 8, 10], 0, true), (&[1, 2, 4, 9], 1, false), (&[0, 5, 6, 11, 12], 0, true)];
        let mut d = Decider::new();
        for obj in &objectives {
            for &(nums, x2, sc) in &hands {
                let h = Hand { mods: x2 << X2_BIT, second_chance: sc, ..Hand::of_numbers(nums) };
                let mut deck = Deck::full_minus(&h);
                deck.mods = [0; MODS];
                deck.numbers[9] = deck.numbers[9].min(3); // something counted
                let full = solve_with(h, deck, obj);
                let live = LiveHand { numbers: h.numbers, doubles: x2, bonus: 0, second_chance: sc };
                let e = d.evaluate(live, &deck.numbers, deck.second_chances as u32, obj);
                assert!((e.hit - full.hit_value(&h, 0)).abs() < 1e-9, "{nums:?}: {} vs {}", e.hit, full.hit_value(&h, 0));
                assert!((e.stay - obj.u(h.score())).abs() < 1e-12);
            }
        }
    }

    #[test]
    fn decider_with_mods_matches_the_full_solver() {
        let objectives = [
            Objective::points(),
            Objective::points().with_hazards(Hazards { stop: 0.07, flip_three: 0.04 }),
            Objective { utility: (0..MAX_POINTS).map(|p| (p as f64 / 40.0).min(1.0).sqrt()).collect(), ..Objective::points() },
        ];
        // (numbers, modifier bits held, Second Chance)
        let hands: [(&[u8], u8, bool); 6] = [
            (&[], 0, false),
            (&[7], 0b100000, false),
            (&[3, 8, 10], 0b000101, true),
            (&[1, 2, 4, 9], 0, false),
            (&[0, 5, 6, 11, 12], 0b010000, true),
            (&[2, 3, 4, 5, 6, 7], 0b100011, false),
        ];
        let mut d = Decider::new();
        for obj in &objectives {
            for &(nums, mods, sc) in &hands {
                let h = Hand { mods, second_chance: sc, ..Hand::of_numbers(nums) };
                let mut deck = Deck::full_minus(&h);
                deck.numbers[9] = deck.numbers[9].min(3);
                if nums.len() == 4 {
                    deck.mods[1] = 0; // some modifiers already gone
                }
                let full = solve_with(h, deck, obj);
                let bonus: u8 = (0..5).filter(|i| mods >> i & 1 == 1).map(|i| PLUS[i] as u8).sum();
                let live = LiveHand { numbers: h.numbers, doubles: mods >> X2_BIT & 1, bonus, second_chance: sc };
                let e = d.evaluate_with_mods(live, &deck.numbers, &deck.mods, deck.second_chances as u32, obj);
                assert!((e.hit - full.hit_value(&h, 0)).abs() < 1e-9, "{nums:?}: {} vs {}", e.hit, full.hit_value(&h, 0));
                assert!((e.stay - obj.u(h.score())).abs() < 1e-12);
                // Blank modifiers never overstate the value of hitting (no hazards).
                if obj.hazards == Hazards::default() {
                    let blank = d.evaluate(live, &deck.numbers, deck.second_chances as u32, obj);
                    assert!(blank.hit <= e.hit + 1e-12, "{nums:?}");
                }
            }
        }
    }

    #[test]
    fn counting_cards_changes_the_decision() {
        // Holding 12 + 11 = 23 you stay with a full deck, but if most 11s and 12s are
        // already out of the deck the bust risk is small and hitting becomes right.
        let h = Hand::of_numbers(&[11, 12]);
        let mut deck = Deck::full_minus(&h);
        assert!(!solve(h, deck).should_hit(&h, 0));
        deck.numbers[11] = 1;
        deck.numbers[12] = 1;
        assert!(solve(h, deck).should_hit(&h, 0));
    }
}
