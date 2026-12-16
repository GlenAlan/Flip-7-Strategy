//! Card counts a person can keep, on top of a rule set such as the strategy card.
//!
//! A rule set's stay thresholds assume a full deck (minus your own cards). A count
//! moves them: for each percentage point by which the estimated chance of busting on
//! the next card is below the full-deck chance, the stay point rises by `per_point`
//! points (and falls when the chance is above it). Two estimates:
//! - [`Memory::Table`]: remove only the cards face up on the table this round. No memory
//!   is needed: "count the copies of your numbers you can see".
//! - [`Memory::High`]: one running count, the high numbers (9 to 12) left since the last
//!   shuffle, and the size of the pile (which you can see, action cards included). Each
//!   number's copies are assumed to have gone at the rate of its group (high or
//!   everything else, action cards included).
//! - [`Memory::Track`]: exact counts of the numbers from `from` to 12 left since the last
//!   shuffle (13 - `from` counters) and the size of the pile; the other cards are assumed
//!   to have gone at their group's rate.
//! - [`Memory::Groups`]: one running count per group of numbers (for example 9-10 and
//!   11-12), and the size of the pile; each number's copies are assumed to have gone at
//!   the rate of its group, and everything outside the groups at the rate of the rest.
//!   One group 9-12 is [`Memory::High`]; groups of one number each are [`Memory::Track`].
//! - [`Memory::Tilt`]: one weighted running total, as in blackjack: the sum of a weight
//!   per number over the number cards left since the last shuffle (for example the face
//!   values, or +1 for high numbers and -1 for low ones). Each number's copies left are
//!   estimated by tilting the proportional estimate linearly in the weight until it
//!   matches the total: the conditional mean given the total, to a normal approximation.
//!   It is told the exact number of number cards left, which a player could only
//!   estimate from the size of the pile, so it is if anything generous to a single count.
//! - [`Memory::Full`]: the actual pile you draw from next (perfect memory of every card
//!   since the last shuffle).

use sim_engine::cards::{FLIP_THREE, FREEZE, MAX_NUMBER, NUM_TYPES, full_deck};
use sim_engine::strategy::{bust_odds, next_pile};

/// Cards in the pile you draw from next, of every kind (what a player can see).
fn pile_len(st: &State) -> u32 {
    if std::ptr::eq(next_pile(st), &st.deck) { st.deck_len } else { st.discard_len }
}

/// Drawable cards in front of you: numbers, modifiers and a Second Chance (not the
/// Freeze or Flip Three cards played on you).
fn own_drawable(p: &Player) -> u32 {
    p.number_count() + (p.mods & 0x1f).count_ones() + p.doubles as u32 + p.second_chance as u32
}

/// The high numbers for [`Memory::High`]: 9 to 12.
const HIGH_FROM: usize = 9;
use sim_engine::{Card, ParamStrategy, Player, Rng, State, Strategy, StrategySpec, Targeting};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Memory {
    Table,
    High,
    Track(u8),
    /// Inclusive ranges of numbers, each with its own running count.
    Groups(&'static [(u8, u8)]),
    /// A weight per number (0 to 12) for one weighted running total.
    Tilt(&'static [i8; 13]),
    Full,
    /// The 10s, 11s and 12s, with the whole-number table printed on the strategy card
    /// (`per_point` is not used).
    Card,
}

/// The table on page 3 of the strategy card, for 10, 20, ..., 90 cards left in the draw pile:
/// the usual count of 10s, 11s and 12s, and the points for each card more or fewer.
const CARD_USUAL: [[i32; 9]; 3] = [[9, 8, 7, 6, 5, 4, 3, 2, 1], [10, 9, 8, 7, 6, 4, 3, 2, 1], [11, 10, 8, 7, 6, 5, 4, 2, 1]];
const CARD_POINTS: [i32; 9] = [5, 2, 2, 1, 1, 1, 1, 1, 1];

/// The move of the stay point that the strategy card's table gives.
fn card_shift(st: &State, p: &Player) -> i32 {
    let column = ((pile_len(st) + 5) / 10).clamp(1, 9) as usize - 1;
    let full = full_deck(st.cfg.decks);
    (10..=12).filter(|&n| p.numbers >> n & 1 == 1).map(|n| (full[n] as i32 - next_pile(st)[n] as i32 - CARD_USUAL[n - 10][column]) * CARD_POINTS[column]).sum()
}

/// Face values: "add up the numbers that have gone".
pub const POINTS: [i8; 13] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
/// Hi-lo: +1 for 10 to 12, -1 for 0 to 6, 0 for 7 to 9.
pub const HI_LO: [i8; 13] = [-1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 1, 1, 1];

#[derive(Clone, Debug, PartialEq)]
pub struct CountCard {
    pub base: ParamStrategy,
    pub memory: Memory,
    /// Points of stay point per percentage point of bust chance; 0 = no count.
    pub per_point: f32,
    pub late: ScoreRule,
    /// Near the end of the game, the stay point moves by this chart instead of `late`.
    pub end: EndChart,
    spec: StrategySpec,
}

/// Rows of an [`EndChart`]: your banked total below 140, 140-159, 160-179, 180 or more.
pub const END_ROWS: [u16; 3] = [140, 160, 180];
/// Columns: the best opponent's projected total (banked plus the points in front of
/// them) below 150, 150-169, 170-189, 190-199, 200 or more.
pub const END_COLS: [u16; 4] = [150, 170, 190, 200];

/// An endgame chart: once anyone's projected total (yours included) reaches `near`,
/// the stay point moves by `shift[row][column]` (see [`END_ROWS`], [`END_COLS`]);
/// `near` = 0 means no chart.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EndChart {
    pub near: u16,
    pub shift: [[i8; 5]; 4],
}

impl EndChart {
    /// The cell for `seat`, or None away from the end (or without a chart).
    pub fn cell(&self, st: &State, seat: usize) -> Option<(usize, usize)> {
        if self.near == 0 {
            return None;
        }
        let me = st.projected(seat);
        let best = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.projected(i)).max().unwrap_or(0);
        if me.max(best) < self.near as u32 {
            return None;
        }
        let total = st.players[seat].total;
        let r = END_ROWS.iter().filter(|&&e| total >= e as u32).count();
        let c = END_COLS.iter().filter(|&&e| best >= e as u32).count();
        Some((r, c))
    }

    pub fn label(&self) -> String {
        let rows: Vec<String> = self.shift.iter().map(|r| r.iter().map(|x| format!("{x:+}")).collect::<Vec<_>>().join("/")).collect();
        format!("from {}: {}", self.near, rows.join(" | "))
    }
}

/// Late-game changes to the stay point from the banked totals (a shift of 0 is off).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ScoreRule {
    /// Ahead: your banked total is at least `ahead_from` and at least `ahead_by` more
    /// than every other player's; the stay point moves by `ahead_shift` (negative =
    /// stay sooner).
    pub ahead_from: u16,
    pub ahead_by: u16,
    pub ahead_shift: i8,
    /// Behind: the leader's banked total is at least `behind_from` and at least
    /// `behind_by` more than yours; the stay point moves by `behind_shift`.
    pub behind_from: u16,
    pub behind_by: u16,
    pub behind_shift: i8,
}

impl ScoreRule {
    pub fn shift(&self, st: &State, seat: usize) -> i32 {
        let me = st.players[seat].total as i32;
        let best = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.players[i].total as i32).max().unwrap_or(0);
        let mut s = 0;
        if self.ahead_shift != 0 && me >= self.ahead_from as i32 && me - best >= self.ahead_by as i32 {
            s += self.ahead_shift as i32;
        }
        if self.behind_shift != 0 && best >= self.behind_from as i32 && best - me >= self.behind_by as i32 {
            s += self.behind_shift as i32;
        }
        s
    }

    pub fn label(&self) -> String {
        let mut parts = Vec::new();
        if self.ahead_shift != 0 {
            parts.push(format!("{:+} with {}+ and {}+ ahead", self.ahead_shift, self.ahead_from, self.ahead_by));
        }
        if self.behind_shift != 0 {
            parts.push(format!("{:+} when the leader has {}+ and you are {}+ behind", self.behind_shift, self.behind_from, self.behind_by));
        }
        parts.join(", ")
    }
}

/// Cards that can bust you or be kept (everything but Freeze and Flip Three).
fn drawable(counts: &[u8; NUM_TYPES]) -> u32 {
    counts.iter().enumerate().filter(|&(t, _)| t != FREEZE as usize && t != FLIP_THREE as usize).map(|(_, &c)| c as u32).sum()
}

impl CountCard {
    pub fn new(base: ParamStrategy, memory: Memory, per_point: f32) -> Self {
        CountCard { base, memory, per_point, late: ScoreRule::default(), end: EndChart::default(), spec: StrategySpec::Param(base) }
    }

    /// The rule set with only the late-game score rule (no count).
    pub fn late_only(base: ParamStrategy, late: ScoreRule) -> Self {
        CountCard { late, ..CountCard::new(base, Memory::Table, 0.0) }
    }

    pub fn with_late(mut self, late: ScoreRule) -> Self {
        self.late = late;
        self
    }

    pub fn with_end(mut self, end: EndChart) -> Self {
        self.end = end;
        self
    }

    pub fn with_targeting(mut self, targeting: Targeting) -> Self {
        self.base.targeting = targeting;
        self.spec = StrategySpec::Param(self.base);
        self
    }

    /// The stay-point shift from the scores: the endgame chart near the end, otherwise
    /// the late-game score rule.
    pub fn score_shift(&self, st: &State, seat: usize) -> i32 {
        match self.end.cell(st, seat) {
            Some((r, c)) => self.end.shift[r][c] as i32,
            None => self.late.shift(st, seat),
        }
    }

    pub fn label(&self) -> String {
        let m = match self.memory {
            Memory::Table => "table count",
            Memory::High => "high-card count",
            Memory::Track(_) => "tracked numbers",
            Memory::Groups(_) => "group counts",
            Memory::Tilt(_) => "weighted total",
            Memory::Full => "full count",
            Memory::Card => "count with the card's table",
        };
        let count = if self.per_point == 0.0 { String::new() } else { format!(" + {m} x{}", self.per_point) };
        let late = if self.late == ScoreRule::default() { String::new() } else { format!(" + late: {}", self.late.label()) };
        let end = if self.end.near == 0 { String::new() } else { format!(" + endgame chart {}", self.end.label()) };
        format!("{}{count}{late}{end}", self.base.label())
    }

    /// (full-deck chance, the count's estimate) of busting on the next card, in percent.
    pub fn bust_chances(&self, st: &State, p: &Player) -> (f64, f64) {
        let full = full_deck(st.cfg.decks);
        let held = |n: usize| p.numbers >> n & 1 == 1;
        let danger_full: u32 = (0..=MAX_NUMBER as usize).filter(|&n| held(n)).map(|n| full[n] as u32 - 1).sum();
        let total_full = drawable(&full) - own_drawable(p);
        let chance_full = 100.0 * danger_full as f64 / total_full.max(1) as f64;
        let (danger, total) = match self.memory {
            Memory::Full => {
                let (d, t) = bust_odds(st, p);
                (d as f64, t as f64)
            }
            Memory::Table => {
                let d: u32 = (0..=MAX_NUMBER as usize).filter(|&n| held(n)).map(|n| (full[n] - st.table[n].min(full[n])) as u32).sum();
                (d as f64, drawable(&full).saturating_sub(drawable(&st.table)) as f64)
            }
            Memory::Track(from) => grouped(st, p, &|n| (n >= from as usize).then_some(n)),
            Memory::Card => grouped(st, p, &|n| (n >= 10).then_some(n)),
            Memory::Groups(groups) => grouped(st, p, &|n| groups.iter().position(|&(a, b)| (a as usize..=b as usize).contains(&n))),
            Memory::High => grouped(st, p, &|n| (n >= HIGH_FROM).then_some(0)),
            Memory::Tilt(w) => {
                let pile = next_pile(st);
                let left = drawable(pile);
                let nums = 0..=MAX_NUMBER as usize;
                // Copies not in your hand, and the proportional estimate of those left.
                let avail: Vec<f64> = nums.clone().map(|n| (full[n] - held(n) as u8) as f64).collect();
                let numbers_left: f64 = nums.clone().map(|n| pile[n] as f64).sum();
                let scale = numbers_left / avail.iter().sum::<f64>().max(1.0);
                let e: Vec<f64> = avail.iter().map(|a| a * scale).collect();
                let wf = |n: usize| w[n] as f64;
                let total_w: f64 = nums.clone().map(|n| wf(n) * pile[n] as f64).sum();
                let e_sum: f64 = e.iter().sum::<f64>().max(1e-9);
                let mean = nums.clone().map(|n| e[n] * wf(n)).sum::<f64>() / e_sum;
                let var: f64 = nums.clone().map(|n| e[n] * (wf(n) - mean).powi(2)).sum();
                let expected_w: f64 = nums.clone().map(|n| e[n] * wf(n)).sum();
                let beta = if var > 1e-9 { (total_w - expected_w) / var } else { 0.0 };
                let d = nums.filter(|&n| held(n)).map(|n| (e[n] * (1.0 + beta * (wf(n) - mean))).clamp(0.0, avail[n])).sum();
                (d, left as f64)
            }
        };
        (chance_full, 100.0 * danger / total.max(1.0))
    }
}

/// (copies of your numbers, drawable cards) estimated from running counts of groups of
/// numbers (`group_of` maps a number to its group, or `None` if it is not counted) and
/// the size of the pile, which you can see. Uncounted cards, action cards included, are
/// assumed to have gone at one common rate.
fn grouped(st: &State, p: &Player, group_of: &dyn Fn(usize) -> Option<usize>) -> (f64, f64) {
    let full = full_deck(st.cfg.decks);
    let pile = next_pile(st);
    let held = |n: usize| p.numbers >> n & 1 == 1;
    let groups = (0..=MAX_NUMBER as usize).filter_map(group_of).max().map_or(0, |g| g + 1);
    let (mut g_full, mut g_left, mut g_own) = (vec![0u32; groups], vec![0u32; groups], vec![0u32; groups]);
    for n in 0..=MAX_NUMBER as usize {
        if let Some(g) = group_of(n) {
            g_full[g] += full[n] as u32;
            g_left[g] += pile[n] as u32;
            g_own[g] += held(n) as u32;
        }
    }
    let all_full: u32 = full.iter().map(|&c| c as u32).sum();
    let rest_full = all_full - g_full.iter().sum::<u32>();
    let rest_left = pile_len(st).saturating_sub(g_left.iter().sum::<u32>());
    let rest_own = own_drawable(p).saturating_sub(g_own.iter().sum::<u32>());
    let fr = rest_left as f64 / rest_full.saturating_sub(rest_own).max(1) as f64;
    let rate = |n: usize| match group_of(n) {
        Some(g) => g_left[g] as f64 / g_full[g].saturating_sub(g_own[g]).max(1) as f64,
        None => fr,
    };
    let danger = (0..=MAX_NUMBER as usize).filter(|&n| held(n)).map(|n| (full[n] - 1) as f64 * rate(n)).sum();
    let actions_full = (full[FREEZE as usize] + full[FLIP_THREE as usize]) as f64;
    (danger, (pile_len(st) as f64 - actions_full * fr).max(1.0))
}

impl Strategy for CountCard {
    #[inline]
    fn hit(&mut self, st: &State, seat: usize, _rng: &mut Rng) -> bool {
        let p = &st.players[seat];
        let extra = if p.number_count() == 0 || self.per_point == 0.0 {
            0
        } else if self.memory == Memory::Card {
            card_shift(st, p)
        } else {
            let (full, est) = self.bust_chances(st, p);
            (self.per_point as f64 * (full - est)).round() as i32
        };
        self.base.hit_shifted(st, seat, extra + self.score_shift(st, seat))
    }

    #[inline]
    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.spec.target(st, seat, card, candidates, rng)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::Config;

    #[test]
    fn table_estimate_removes_visible_duplicates() {
        let cfg = Config::new(3);
        let mut st = State::new(cfg);
        st.start_round();
        // Seat 0 holds 12 and 5; seat 1 shows another 12.
        st.players[0].numbers = 1 << 12 | 1 << 5;
        st.players[0].front = 2;
        st.table[12] = 2;
        st.table[5] = 1;
        let c = CountCard::new(ParamStrategy::default(), Memory::Table, 1.0);
        let (full, est) = c.bust_chances(&st, &st.players[0]);
        // Full deck: 11 more 12s and 4 more 5s among the drawable cards minus your two.
        let drawable_full = drawable(&full_deck(1)) as f64;
        assert!((full - 100.0 * 15.0 / (drawable_full - 2.0)).abs() < 1e-9, "{full}");
        // The table shows one more 12, so one fewer danger card among one fewer card.
        assert!((est - 100.0 * 14.0 / (drawable_full - 3.0)).abs() < 1e-9, "{est}");
        assert!(est < full);
    }

    #[test]
    fn the_card_table_gives_the_example_on_the_card() {
        // 50 cards left, nine 12s and five 10s gone; you hold 12, 10 and 6.
        let mut st = State::new(Config::new(4));
        st.start_round();
        st.deck = full_deck(1);
        st.deck[12] = 3;
        st.deck[10] = 5;
        st.deck_len = 50;
        st.players[0].numbers = 1 << 12 | 1 << 10 | 1 << 6;
        assert_eq!(card_shift(&st, &st.players[0]), 3);
        // With ten cards left, one 12 more than usual moves the stay point by five.
        st.deck[12] = 0;
        st.deck[10] = 1;
        st.deck_len = 10;
        assert_eq!(card_shift(&st, &st.players[0]), 5);
    }

    #[test]
    fn the_endgame_chart_applies_near_the_end_by_your_total_and_the_leader() {
        let mut st = State::new(Config::new(4));
        st.start_round();
        for (seat, total) in [(0usize, 100u32), (1, 120), (2, 130), (3, 140)] {
            st.players[seat].total = total;
        }
        // Cell (r, c) shifts by 10r + c, so the shift names the cell.
        let mut shift = [[0i8; 5]; 4];
        for (r, row) in shift.iter_mut().enumerate() {
            for (c, x) in row.iter_mut().enumerate() {
                *x = (10 * r + c) as i8;
            }
        }
        let late = ScoreRule { ahead_from: 0, ahead_by: 20, ahead_shift: -3, behind_from: 140, behind_by: 20, behind_shift: 3 };
        let card = CountCard::late_only(ParamStrategy::default(), late).with_end(EndChart { near: 150, shift });
        // Nobody has 150 yet: no cell, and the score rule applies (the leader has 140, 40 ahead).
        assert_eq!(card.end.cell(&st, 0), None);
        assert_eq!(card.score_shift(&st, 0), 3);
        // The leader reaches 175: row "under 140", column "170-189".
        st.players[3].total = 175;
        assert_eq!(card.end.cell(&st, 0), Some((0, 2)));
        assert_eq!(card.score_shift(&st, 0), 2);
        // Your own total counts for "near" too, and puts you in the last row.
        st.players[3].total = 140;
        st.players[0].total = 185;
        assert_eq!(card.score_shift(&st, 0), 30);
        // Without a chart the score rule applies (45 ahead of everyone).
        assert_eq!(CountCard::late_only(ParamStrategy::default(), late).score_shift(&st, 0), -3);
    }

    /// A mid-pile state: seat 0 holds 12, 10 and 5; the pile has lost some cards.
    fn mid_pile() -> State {
        let cfg = Config::new(4);
        let mut st = State::new(cfg);
        st.start_round();
        st.players[0].numbers = 1 << 12 | 1 << 10 | 1 << 5;
        st.players[0].front = 3;
        let mut deck = full_deck(1);
        for n in [12usize, 10, 5] {
            deck[n] -= 1;
        }
        // Gone since the shuffle: six 12s, two 11s, one 10, three 9s, two 3s.
        for (n, k) in [(12usize, 6u8), (11, 2), (10, 1), (9, 3), (3, 2)] {
            deck[n] -= k;
        }
        st.deck = deck;
        st.deck_len = deck.iter().map(|&c| c as u32).sum();
        st
    }

    #[test]
    fn a_flip_three_in_front_does_not_change_the_reference() {
        let mut st = mid_pile();
        let before = CountCard::new(ParamStrategy::default(), Memory::Track(10), 1.0).bust_chances(&st, &st.players[0]);
        // A Flip Three played on seat 0 sits in front of it but is not a drawable card.
        st.players[0].front += 1;
        let after = CountCard::new(ParamStrategy::default(), Memory::Track(10), 1.0).bust_chances(&st, &st.players[0]);
        assert_eq!(before, after);
    }

    #[test]
    fn singleton_groups_match_tracked_numbers() {
        let st = mid_pile();
        let p = &st.players[0];
        let track = CountCard::new(ParamStrategy::default(), Memory::Track(10), 1.0).bust_chances(&st, p);
        let groups = CountCard::new(ParamStrategy::default(), Memory::Groups(&[(10, 10), (11, 11), (12, 12)]), 1.0).bust_chances(&st, p);
        let high = CountCard::new(ParamStrategy::default(), Memory::High, 1.0).bust_chances(&st, p);
        let one = CountCard::new(ParamStrategy::default(), Memory::Groups(&[(9, 12)]), 1.0).bust_chances(&st, p);
        assert!((track.1 - groups.1).abs() < 1e-9, "{track:?} {groups:?}");
        assert!((high.1 - one.1).abs() < 1e-9, "{high:?} {one:?}");
    }

    #[test]
    fn a_weighted_total_is_exact_on_a_fresh_pile_and_sees_missing_high_cards() {
        let mut st = mid_pile();
        let p = st.players[0];
        // Fresh pile (only your own cards gone): every count is exact.
        let mut deck = full_deck(1);
        for n in [12usize, 10, 5] {
            deck[n] -= 1;
        }
        st.deck = deck;
        st.deck_len = deck.iter().map(|&c| c as u32).sum();
        let full = CountCard::new(ParamStrategy::default(), Memory::Full, 1.0).bust_chances(&st, &p);
        for w in [&POINTS, &HI_LO] {
            let t = CountCard::new(ParamStrategy::default(), Memory::Tilt(w), 1.0).bust_chances(&st, &p);
            assert!((t.1 - full.1).abs() < 1e-9, "{t:?} {full:?}");
        }
        // The counts that see only the pile's size (action cards included) are exact too,
        // and so is the full-deck reference.
        for m in [Memory::High, Memory::Track(12), Memory::Track(10), Memory::Groups(&[(9, 10), (11, 12)])] {
            let t = CountCard::new(ParamStrategy::default(), m, 1.0).bust_chances(&st, &p);
            assert!((t.1 - full.1).abs() < 1e-9, "{m:?}: {t:?} {full:?}");
            assert!((t.0 - full.1).abs() < 1e-9, "{m:?}: reference {t:?} {full:?}");
        }
        // High cards gone: the estimate falls below the full-deck chance, but not as far
        // as the true chance, since one total cannot say which high numbers went.
        let st = mid_pile();
        let truth = CountCard::new(ParamStrategy::default(), Memory::Full, 1.0).bust_chances(&st, &p);
        for w in [&POINTS, &HI_LO] {
            let (full_deck_chance, est) = CountCard::new(ParamStrategy::default(), Memory::Tilt(w), 1.0).bust_chances(&st, &p);
            assert!(est < full_deck_chance && est > truth.1, "{w:?}: {est} vs {full_deck_chance}, truth {}", truth.1);
        }
    }
}
