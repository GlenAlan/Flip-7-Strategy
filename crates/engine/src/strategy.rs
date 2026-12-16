//! Player strategies.
//!
//! [`Strategy`] is the general CPU interface: any Rust code can decide.
//! [`StrategySpec`] is the data-only subset that the GPU kernel also understands. Each
//! spec is encoded as four `u32` words per seat (kind and targeting rules, then three
//! parameters) plus optional table data uploaded to the GPU. The CPU implementations
//! here and `crates/gpu/src/sim.wgsl` must agree exactly; the GPU parity test checks it.
//! To add a GPU strategy: add a variant, give it a `kind` id in [`StrategySpec::gpu_words`],
//! and add the matching branch to `strategy_hit` in the WGSL kernel.

use std::fmt;
use std::sync::Arc;

use crate::cards::*;
use crate::game::{Player, State};
use crate::rng::Rng;

/// Decisions a player makes. Forced moves (no cards in front, or only one legal
/// target) are resolved by the engine without asking.
pub trait Strategy {
    /// Hit (`true`) or Stay (`false`). Only asked when staying is legal.
    fn hit(&mut self, state: &State, seat: usize, rng: &mut Rng) -> bool;

    /// Pick a seat from `candidates` (bit `i` set = seat `i` is legal) to receive
    /// `card`: Freeze, Flip Three, or a spare Second Chance. Only asked when there are
    /// at least two candidates.
    fn target(&mut self, state: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize;
}

impl<S: Strategy + ?Sized> Strategy for Box<S> {
    #[inline]
    fn hit(&mut self, state: &State, seat: usize, rng: &mut Rng) -> bool {
        (**self).hit(state, seat, rng)
    }
    #[inline]
    fn target(&mut self, state: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        (**self).target(state, seat, card, candidates, rng)
    }
}

// ---- targeting ----------------------------------------------------------------------

/// How to pick a target. All rules except `Random` avoid targeting yourself when anyone
/// else is eligible, and break ties toward the lowest seat.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
#[repr(u8)]
pub enum TargetRule {
    #[default]
    Random = 0,
    /// Highest projected total (banked total plus points in front of them this round).
    Leader = 1,
    /// Most points in front of them this round.
    MostAtRisk = 2,
    /// Fewest points in front of them this round.
    LeastProgress = 3,
    /// Lowest projected total.
    Trailing = 4,
    /// Highest banked total, whatever they have in front of them.
    Banked = 5,
    /// Highest banked total less the points in front of them: far ahead, and with the most
    /// still to gain this round. A Freeze banks the points in front of its target, so
    /// this is whom it hurts most (`sim levels --part targets`).
    BankedLessFront = 6,
}

impl TargetRule {
    pub const ALL: [TargetRule; 7] = [
        TargetRule::Random,
        TargetRule::Leader,
        TargetRule::MostAtRisk,
        TargetRule::LeastProgress,
        TargetRule::Trailing,
        TargetRule::Banked,
        TargetRule::BankedLessFront,
    ];

    pub fn name(self) -> &'static str {
        match self {
            TargetRule::Random => "random",
            TargetRule::Leader => "leader",
            TargetRule::MostAtRisk => "most-at-risk",
            TargetRule::LeastProgress => "least-progress",
            TargetRule::Trailing => "trailing",
            TargetRule::Banked => "most-banked",
            TargetRule::BankedLessFront => "banked-less-front",
        }
    }
}

/// Self Flip Three levels. At level `l`, play a Flip Three you draw on yourself when your
/// number cards add up to less than `SELF_FLIP_BELOW[l][k]`, with `k` numbers held.
/// Level 0 never does, level 1 only with no numbers, level 7 always. Levels 2 to 6 are the
/// hands where being forced to flip three costs you less than 0.05, 0.25, 0.5, 1 and 2
/// expected points (plain hands, rest of a fresh deck to come, from the exact solver; a
/// test in `sim-strategies` recomputes them).
pub const SELF_FLIP_BELOW: [[u8; 7]; 8] = [
    [0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0],
    [1, 2, 2, 4, 13, 24, 35],
    [1, 4, 4, 6, 15, 25, 36],
    [1, 6, 6, 7, 16, 26, 36],
    [1, 8, 8, 9, 17, 27, 37],
    [1, 12, 11, 12, 18, 28, 37],
    [255, 255, 255, 255, 255, 255, 255],
];
pub const SELF_FLIP_NAMES: [&str; 8] =
    ["never", "no-numbers", "cost<0.05", "cost<0.25", "cost<0.5", "cost<1", "cost<2", "always"];

/// Target rule per card: Freeze, Flip Three, spare Second Chance, plus when to play a
/// Flip Three on yourself instead (`self_flip`, a level 0-7 into [`SELF_FLIP_BELOW`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Targeting {
    pub freeze: TargetRule,
    pub flip_three: TargetRule,
    pub gift: TargetRule,
    pub self_flip: u8,
}

impl Targeting {
    pub const RANDOM: Targeting =
        Targeting { freeze: TargetRule::Random, flip_three: TargetRule::Random, gift: TargetRule::Random, self_flip: 0 };
    /// Freeze the leader, make the player with the most at stake flip three, give spare
    /// Second Chances to whoever is furthest behind.
    pub const SENSIBLE: Targeting = Targeting {
        freeze: TargetRule::Leader,
        flip_three: TargetRule::MostAtRisk,
        gift: TargetRule::Trailing,
        self_flip: 0,
    };

    /// Play a Flip Three on yourself (see [`SELF_FLIP_BELOW`])?
    #[inline]
    pub fn flips_self(&self, p: &crate::game::Player) -> bool {
        let k = p.number_count() as usize;
        k < 7 && p.number_sum() < SELF_FLIP_BELOW[self.self_flip as usize & 7][k] as u32
    }

    #[inline]
    pub fn rule_for(&self, card: Card) -> TargetRule {
        match card {
            FREEZE => self.freeze,
            FLIP_THREE => self.flip_three,
            _ => self.gift,
        }
    }

    fn word(&self) -> u32 {
        (self.freeze as u32) << 8 | (self.flip_three as u32) << 11 | (self.gift as u32) << 14 | (self.self_flip as u32 & 7) << 17
    }

    pub fn label(&self) -> String {
        let mut l = format!("freeze {}, flip3 {}, gift {}", self.freeze.name(), self.flip_three.name(), self.gift.name());
        if self.self_flip != 0 {
            l += &format!(", flip3 self {}", SELF_FLIP_NAMES[self.self_flip as usize & 7]);
        }
        l
    }
}

/// What `rule` ranks player `i` by: the highest value is the target.
#[inline]
pub fn rule_value(st: &State, i: usize, rule: TargetRule) -> u32 {
    let p = &st.players[i];
    match rule {
        TargetRule::Random | TargetRule::Leader => st.projected(i),
        TargetRule::MostAtRisk => p.round_score(),
        TargetRule::LeastProgress => 100_000 - p.round_score(),
        TargetRule::Trailing => 1_000_000 - st.projected(i),
        TargetRule::Banked => p.total,
        TargetRule::BankedLessFront => 100_000 + p.total - p.round_score(),
    }
}

/// Deterministic rule-based target choice (see [`TargetRule`]).
pub fn rule_target(st: &State, seat: usize, rule: TargetRule, candidates: u64) -> usize {
    let mut best = usize::MAX;
    let mut best_v = 0u32;
    for i in 0..st.cfg.n() {
        if candidates >> i & 1 == 0 || i == seat {
            continue;
        }
        let v = rule_value(st, i, rule);
        if best == usize::MAX || v > best_v {
            best = i;
            best_v = v;
        }
    }
    if best == usize::MAX { seat } else { best }
}

/// Endgame overrides shared by several strategies. `stay_rule`: stay if banking now
/// reaches the target and beats everyone's projected total. `chase_rule`: hit if a
/// player who is out of the round already beats the target and you.
#[inline]
/// `lead`: the stay rule also needs you `lead` points clear of every player still in the
/// round (their points are not banked yet); 0 = just ahead.
pub fn endgame(st: &State, seat: usize, stay_rule: bool, chase_rule: bool, lead: u32) -> Option<bool> {
    let mine = st.projected(seat);
    let mut best_active = 0;
    let mut best_done = 0;
    for i in 0..st.cfg.n() {
        if i == seat {
            continue;
        }
        let proj = st.projected(i);
        if st.players[i].is_active() {
            best_active = best_active.max(proj);
        } else {
            best_done = best_done.max(proj);
        }
    }
    if stay_rule && mine >= st.cfg.target && mine > best_done && mine > best_active + lead {
        return Some(false);
    }
    if chase_rule && best_done >= st.cfg.target && best_done >= mine {
        return Some(true);
    }
    None
}

/// Endgame rule E3: your projected total is within `within` points of the target and
/// another player's projected total is at least yours.
#[inline]
pub fn behind_near_target(st: &State, seat: usize, within: u32) -> bool {
    let mine = st.projected(seat);
    mine + within >= st.cfg.target && (0..st.cfg.n()).any(|i| i != seat && st.projected(i) >= mine)
}

// ---- tables -------------------------------------------------------------------------

/// Hand keys: numbers (13 bits) | modifiers held (6 bits) | Second Chance (1 bit).
pub const TABLE_KEYS: usize = 1 << 20;
pub const TABLE_WORDS: usize = TABLE_KEYS / 32;

#[inline]
pub fn hand_key(p: &Player) -> u32 {
    p.numbers as u32 | (p.mods as u32) << 13 | (p.second_chance as u32) << 19
}

#[inline]
fn bit(words: &[u32], key: u32) -> bool {
    words[(key >> 5) as usize] >> (key & 31) & 1 == 1
}

/// Hit/stay decision for every hand: one bit per [`hand_key`].
#[derive(Clone, PartialEq, Eq)]
pub struct DecisionTable {
    pub bits: Vec<u32>,
}

impl DecisionTable {
    pub fn from_fn(f: impl Fn(u32) -> bool) -> Self {
        let mut bits = vec![0u32; TABLE_WORDS];
        for key in 0..TABLE_KEYS as u32 {
            if f(key) {
                bits[(key >> 5) as usize] |= 1 << (key & 31);
            }
        }
        DecisionTable { bits }
    }

    #[inline]
    pub fn hit(&self, key: u32) -> bool {
        bit(&self.bits, key)
    }
}

impl fmt::Debug for DecisionTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ones: u32 = self.bits.iter().map(|w| w.count_ones()).sum();
        write!(f, "DecisionTable({ones} hit keys)")
    }
}

/// One [`DecisionTable`] per score situation: (your banked total, best opponent's
/// projected total), each in buckets of `bucket` points.
#[derive(Clone, PartialEq, Eq)]
pub struct WinTables {
    pub bucket: u32,
    pub na: u32,
    pub nb: u32,
    /// `na * nb` tables of [`TABLE_WORDS`] words, context-major.
    pub bits: Vec<u32>,
}

impl WinTables {
    #[inline]
    pub fn context(&self, mine: u32, best_other: u32) -> u32 {
        (mine / self.bucket).min(self.na - 1) * self.nb + (best_other / self.bucket).min(self.nb - 1)
    }

    #[inline]
    pub fn hit(&self, context: u32, key: u32) -> bool {
        bit(&self.bits[context as usize * TABLE_WORDS..], key)
    }
}

impl fmt::Debug for WinTables {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "WinTables({} x {} contexts, bucket {})", self.na, self.nb, self.bucket)
    }
}

/// Card-counting thresholds: hit while the chance the next card busts you is below
/// `theta[k * COUNT_S + s] / 65536`, where `k` = numbers held and `s` = points in
/// front of you / 2 (capped). Holding a Second Chance always hits. The endgame rules
/// (see [`endgame`]) come first.
pub const COUNT_K: usize = 8;
pub const COUNT_S: usize = 64;
/// `theta` value that always hits.
pub const THETA_ALWAYS: u32 = 65537;

#[derive(Clone, PartialEq, Eq)]
pub struct CountThresholds {
    pub theta: Vec<u32>,
}

impl fmt::Debug for CountThresholds {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CountThresholds")
    }
}

/// The pile the next cards come from: the deck, or the discard pile if the deck has no
/// drawable (non-action) cards left. Used by counting strategies.
#[inline]
pub fn next_pile(st: &State) -> &[u8; NUM_TYPES] {
    let non_action = st.deck_len - st.deck[FREEZE as usize] as u32 - st.deck[FLIP_THREE as usize] as u32;
    if non_action > 0 { &st.deck } else { &st.discard }
}

/// (copies of your numbers left, drawable cards left) in the pile you draw from next.
#[inline]
pub fn bust_odds(st: &State, p: &Player) -> (u32, u32) {
    let pile = next_pile(st);
    let mut total = 0u32;
    for (t, &c) in pile.iter().enumerate() {
        if t != FREEZE as usize && t != FLIP_THREE as usize {
            total += c as u32;
        }
    }
    let mut danger = 0u32;
    for (n, &c) in pile[..=MAX_NUMBER as usize].iter().enumerate() {
        if p.numbers >> n & 1 == 1 {
            danger += c as u32;
        }
    }
    (danger, total)
}

// ---- parametric strategy ------------------------------------------------------------

/// A small, tunable rule set (see `sim-strategies` search).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ParamStrategy {
    /// `stay_at[k - 1]`: with k number cards, stay once they add up to at least this.
    pub stay_at: [u8; 6],
    /// Always hit while holding a Second Chance.
    pub sc_hit: bool,
    /// Stay if banking now wins (reaches the target and beats everyone).
    pub endgame: bool,
    /// Hit if someone already out of the round has beaten the target and you.
    pub chase: bool,
    /// The endgame stay rule also needs this many points' lead over every player still in
    /// the round (0 = just ahead).
    pub lead: u8,
    /// Score adaptation: every threshold moves up by `adapt * gap / 20` points, where
    /// `gap` = best opponent's projected total minus your banked total, capped at +-60.
    /// Positive = take more risk when behind, less when ahead.
    pub adapt: i8,
    /// Endgame rule E3 ("don't stop behind"): hit when your projected total is within
    /// this many points of the target and someone else's projected total is at least
    /// yours (0 = off).
    pub push: u8,
    pub targeting: Targeting,
}

impl Default for ParamStrategy {
    /// "Stay at 25 whatever the number of cards, always hit with Second Chance", with
    /// endgame rules E1 and E2.
    fn default() -> Self {
        ParamStrategy {
            stay_at: [255, 25, 25, 25, 25, 25],
            sc_hit: true,
            endgame: true,
            chase: true,
            lead: 0,
            adapt: 0,
            push: 0,
            targeting: Targeting::SENSIBLE,
        }
    }
}

impl ParamStrategy {
    #[inline]
    pub fn hit(&self, st: &State, seat: usize) -> bool {
        self.hit_shifted(st, seat, 0)
    }

    /// [`Self::hit`] with every stay threshold moved up by `extra` points (for strategies
    /// that adjust the thresholds by a card count).
    #[inline]
    pub fn hit_shifted(&self, st: &State, seat: usize, extra: i32) -> bool {
        if let Some(h) = endgame(st, seat, self.endgame, self.chase, self.lead as u32) {
            return h;
        }
        if self.push > 0 && behind_near_target(st, seat, self.push as u32) {
            return true;
        }
        let p = &st.players[seat];
        if self.sc_hit && p.second_chance {
            return true;
        }
        let k = p.number_count() as usize;
        if k == 0 {
            return true;
        }
        if k >= 7 {
            return false;
        }
        let limit = self.stay_at[k - 1] as i32 + self.shift(st, seat) + extra;
        (p.number_sum() as i32) < limit
    }

    /// Threshold shift from [`Self::adapt`].
    #[inline]
    pub fn shift(&self, st: &State, seat: usize) -> i32 {
        if self.adapt == 0 {
            return 0;
        }
        let best_other = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.projected(i)).max().unwrap_or(0);
        let gap = (best_other as i32 - st.players[seat].total as i32).clamp(-60, 60);
        self.adapt as i32 * gap / 20
    }

    pub fn label(&self) -> String {
        format!(
            "stay at {:?}{}{}{}{}{}{}; {}",
            self.stay_at,
            if self.sc_hit { ", hit with 2nd chance" } else { "" },
            if self.endgame { ", endgame" } else { "" },
            if self.endgame && self.lead > 0 { format!(" (lead {})", self.lead) } else { String::new() },
            if self.chase { ", chase" } else { "" },
            if self.adapt != 0 { format!(", adapt {}", self.adapt) } else { String::new() },
            if self.push > 0 { format!(", push within {}", self.push) } else { String::new() },
            self.targeting.label()
        )
    }
}

// ---- GPU-compatible strategies ------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub enum StrategySpec {
    /// Placeholder: hit with a fixed probability, pick targets uniformly at random.
    Random { hit_chance: f32 },
    /// Look the decision up in a table (e.g. the solver's optimal play).
    Table { table: Arc<DecisionTable>, targeting: Targeting },
    /// Win-probability-aware tables, chosen by score situation, plus endgame rules.
    WinTable { tables: Arc<WinTables>, targeting: Targeting },
    /// Card counting: compare the bust odds of the actual remaining deck to a
    /// threshold, plus endgame rules.
    Count { thresholds: Arc<CountThresholds>, targeting: Targeting },
    /// Tunable rule set.
    Param(ParamStrategy),
}

impl Default for StrategySpec {
    fn default() -> Self {
        StrategySpec::Random { hit_chance: 0.5 }
    }
}

/// Hit probability as a 24-bit integer threshold, so CPU and GPU compare identically.
/// (Round half up via `+ 0.5` and truncation: exact in f64, and avoids a libm call.)
#[inline]
pub fn hit_threshold(p: f32) -> u32 {
    (p.clamp(0.0, 1.0) as f64 * (1u32 << 24) as f64 + 0.5) as u32
}

/// Index of the `n`-th set bit of `mask` (0-based, lowest seat first).
#[inline]
pub fn nth_set_bit(mut mask: u64, n: u32) -> usize {
    for _ in 0..n {
        mask &= mask - 1;
    }
    mask.trailing_zeros() as usize
}

impl StrategySpec {
    pub const KIND_RANDOM: u32 = 0;
    pub const KIND_TABLE: u32 = 1;
    pub const KIND_WIN_TABLE: u32 = 2;
    pub const KIND_COUNT: u32 = 3;
    pub const KIND_PARAM: u32 = 4;

    pub fn targeting(&self) -> Targeting {
        match self {
            StrategySpec::Random { .. } => Targeting::RANDOM,
            StrategySpec::Table { targeting, .. }
            | StrategySpec::WinTable { targeting, .. }
            | StrategySpec::Count { targeting, .. } => *targeting,
            StrategySpec::Param(p) => p.targeting,
        }
    }

    /// Table data the GPU needs for this strategy (uploaded once per distinct table).
    pub fn table_data(&self) -> Option<&[u32]> {
        match self {
            StrategySpec::Table { table, .. } => Some(&table.bits),
            StrategySpec::WinTable { tables, .. } => Some(&tables.bits),
            StrategySpec::Count { thresholds, .. } => Some(&thresholds.theta),
            _ => None,
        }
    }

    /// Encoding read by the GPU kernel; `offset` = where [`Self::table_data`] starts in
    /// the GPU table buffer (in words).
    pub fn gpu_words(&self, offset: u32) -> [u32; 4] {
        let t = self.targeting().word();
        match self {
            StrategySpec::Random { hit_chance } => [Self::KIND_RANDOM | t, hit_threshold(*hit_chance), 0, 0],
            StrategySpec::Table { .. } => [Self::KIND_TABLE | t, offset, 0, 0],
            StrategySpec::WinTable { tables, .. } => {
                [Self::KIND_WIN_TABLE | t, offset, tables.bucket | tables.na << 8 | tables.nb << 16, 0]
            }
            StrategySpec::Count { .. } => [Self::KIND_COUNT | t, offset, 0, 0],
            StrategySpec::Param(p) => {
                let s = p.stay_at.map(|v| v as u32);
                let flags = p.sc_hit as u32 | (p.endgame as u32) << 1 | (p.chase as u32) << 2;
                [
                    Self::KIND_PARAM | t,
                    s[0] | s[1] << 8 | s[2] << 16 | s[3] << 24,
                    s[4] | s[5] << 8 | flags << 16,
                    p.adapt as u8 as u32 | (p.lead as u32) << 8 | (p.push as u32) << 16,
                ]
            }
        }
    }

    pub fn label(&self) -> String {
        match self {
            StrategySpec::Random { hit_chance } => format!("Random (hit {:.0}%)", hit_chance * 100.0),
            StrategySpec::Table { .. } => "Optimal table".into(),
            StrategySpec::WinTable { .. } => "Win-aware tables".into(),
            StrategySpec::Count { .. } => "Card counting".into(),
            StrategySpec::Param(p) => format!("Param ({})", p.label()),
        }
    }
}

impl Strategy for StrategySpec {
    #[inline]
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let p = &st.players[seat];
        match self {
            StrategySpec::Random { hit_chance } => (rng.next_u32() >> 8) < hit_threshold(*hit_chance),
            StrategySpec::Table { table, .. } => table.hit(hand_key(p)),
            StrategySpec::WinTable { tables, .. } => {
                if let Some(h) = endgame(st, seat, true, true, 0) {
                    return h;
                }
                let mut best_other = 0;
                for i in 0..st.cfg.n() {
                    if i != seat {
                        best_other = best_other.max(st.projected(i));
                    }
                }
                tables.hit(tables.context(p.total, best_other), hand_key(p))
            }
            StrategySpec::Count { thresholds, .. } => {
                if let Some(h) = endgame(st, seat, true, true, 0) {
                    return h;
                }
                if p.second_chance {
                    return true;
                }
                let k = p.number_count() as usize;
                if k == 0 {
                    return true;
                }
                let (danger, total) = bust_odds(st, p);
                if total == 0 {
                    return false;
                }
                let s = (p.round_score() as usize / 2).min(COUNT_S - 1);
                danger * 65536 < thresholds.theta[k.min(COUNT_K - 1) * COUNT_S + s] * total
            }
            StrategySpec::Param(ps) => ps.hit(st, seat),
        }
    }

    #[inline]
    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let t = self.targeting();
        if card == FLIP_THREE && candidates >> seat & 1 == 1 && t.flips_self(&st.players[seat]) {
            return seat;
        }
        match t.rule_for(card) {
            TargetRule::Random => nth_set_bit(candidates, rng.below(candidates.count_ones())),
            rule => rule_target(st, seat, rule, candidates),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nth_bit() {
        assert_eq!(nth_set_bit(0b1011_0100, 0), 2);
        assert_eq!(nth_set_bit(0b1011_0100, 1), 4);
        assert_eq!(nth_set_bit(0b1011_0100, 3), 7);
    }

    #[test]
    fn thresholds_cover_extremes() {
        assert_eq!(hit_threshold(0.0), 0);
        assert_eq!(hit_threshold(1.0), 1 << 24);
        // (x >> 8) < 2^24 always holds, so p = 1 always hits.
        assert!((u32::MAX >> 8) < hit_threshold(1.0));
    }

    #[test]
    fn table_bits_round_trip() {
        let t = DecisionTable::from_fn(|k| k % 7 == 3);
        for k in [0u32, 3, 10, 17, 1 << 19, (1 << 20) - 1] {
            assert_eq!(t.hit(k), k % 7 == 3);
        }
    }
}
