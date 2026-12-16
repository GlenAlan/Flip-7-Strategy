//! The strategy card of the paper, and the card in three levels for players
//! (`docs/strategy-card.pdf`): simple, intermediate and advanced. The measurements
//! behind them are in `sim levels`.
//!
//! The paper's heuristic is the intermediate level. `card_for` is an earlier form of it,
//! which freezes the leader, counting the points in front of them. The levels use a better
//! rule found later (`sim levels --part targets`): freeze the opponent with the most banked,
//! at the simple level whatever is in front of them, at the others less the points in front
//! of them.

use sim_engine::{ParamStrategy, TargetRule, Targeting};

use crate::counting::{CountCard, EndChart, Memory, ScoreRule};

/// The strategy card of the paper (tuned for four players): stay at 25/27/29/31/40
/// with 2..6 numbers, hit with a Second Chance, endgame rules with a lead of 20, sensible
/// targets, Flip Three on yourself while holding no numbers. `four_player_card_e3` adds
/// endgame rule E3 (don't stop behind within `push` of the target), found by `sim distil`.
pub fn four_player_card() -> ParamStrategy {
    four_player_card_e3(0)
}

pub fn four_player_card_e3(push: u8) -> ParamStrategy {
    let mut p = ParamStrategy { stay_at: [255, 25, 27, 29, 31, 40], lead: 20, push, ..ParamStrategy::default() };
    p.targeting.self_flip = 1;
    p
}

/// The card for `n` players: the four-player card, but with two players the two-player
/// thresholds 25/25/25/27/36, and with three 25/26/27/29/40 (`sim levels --part tweaks`:
/// better at every kind of table). `push` as in [`four_player_card_e3`] (20 = with E3).
pub fn card_for(n: usize, push: u8) -> ParamStrategy {
    let mut p = four_player_card_e3(push);
    if n == 2 {
        p.stay_at = [255, 25, 25, 25, 27, 36];
    } else if n == 3 {
        p.stay_at = [255, 25, 26, 27, 29, 40];
    }
    p
}

/// Simple-level targets: Freeze and Flip Three on the leader, a spare Second Chance to
/// whoever is last.
pub const AT_LEADER: Targeting = Targeting { freeze: TargetRule::Leader, flip_three: TargetRule::Leader, gift: TargetRule::Trailing, self_flip: 0 };

/// The simple rules, added one at a time; `step` 0 is "free hits, stay at `at`".
pub fn simple_step(at: u8, step: usize) -> ParamStrategy {
    let mut p = ParamStrategy {
        stay_at: [255, at, at, at, at, at],
        sc_hit: true,
        endgame: false,
        chase: false,
        lead: 0,
        adapt: 0,
        push: 0,
        targeting: Targeting::RANDOM,
    };
    if step >= 1 {
        p.targeting = AT_LEADER;
    }
    if step >= 2 {
        p.endgame = true;
    }
    if step >= 3 {
        p.chase = true;
    }
    if step >= 4 {
        p.push = 20;
    }
    if step >= 5 {
        p.lead = 20;
    }
    if step >= 6 {
        p.targeting.freeze = TargetRule::Banked;
    }
    if step >= 7 {
        p.targeting.self_flip = 1;
    }
    if step >= 8 {
        p.targeting.flip_three = TargetRule::MostAtRisk;
    }
    if step >= 9 {
        p.targeting.freeze = TargetRule::BankedLessFront;
    }
    p
}

pub const SIMPLE_STEPS: [&str; 10] = [
    "free hits, stay at the threshold, random targets",
    "+ Freeze and Flip Three on the leader",
    "+ stay if banking now wins",
    "+ keep hitting if a finished player passed 200 ahead",
    "+ don't stop behind near 200 (E3)",
    "+ banking to win needs a 20-point margin",
    "+ Freeze whoever has the most banked instead",
    "+ Flip Three on yourself with no numbers",
    "+ Flip Three on whoever has most at risk instead",
    "+ Freeze by banked less the points in front",
];

/// Settings of the three levels, chosen from `sim levels --part design`.
pub const SIMPLE_AT: u8 = 27;
pub const SIMPLE_AT_2: u8 = 25;
pub const SIMPLE_LEVEL_STEP: usize = 6;

/// The simple level: one stay point (27, or 25 with two players), free hits, Freeze on
/// whoever has the most banked, Flip Three on the leader, endgame rules E1 (margin 20),
/// E2 and E3.
pub fn simple(n: usize) -> ParamStrategy {
    simple_step(if n == 2 { SIMPLE_AT_2 } else { SIMPLE_AT }, SIMPLE_LEVEL_STEP)
}

/// The intermediate level, and the heuristic of the paper: the strategy card with E3, and the Freeze on the opponent with
/// the most banked less the points in front of them. It always hits with two numbers: they
/// add up to at most 23, so the card's 25 says the same, but with the endgame chart an
/// exact 25 would stop with two now and then, which loses (`sim levels --part two`).
pub fn intermediate(n: usize) -> ParamStrategy {
    let mut p = card_for(n, 20);
    p.stay_at[1] = u8::MAX;
    p.targeting.freeze = TargetRule::BankedLessFront;
    p
}

/// The intermediate rules with the card's stay point of 25 for two numbers. The advanced
/// level starts from these: its count and score rule can bring the 25 down to 23 or less,
/// and stopping there gains about 0.2 points.
fn advanced_base(n: usize) -> ParamStrategy {
    let mut p = intermediate(n);
    p.stay_at[1] = card_for(n, 20).stay_at[1];
    p
}

/// The score rule of the advanced level (from `sim levels --part late`): stay 3 sooner
/// while 20 or more ahead of everyone; 3 later when the leader has 140 or more and is 20
/// or more ahead.
pub const ADVANCED_LATE: ScoreRule = ScoreRule { ahead_from: 0, ahead_by: 20, ahead_shift: -3, behind_from: 140, behind_by: 20, behind_shift: 3 };

/// The advanced level: the intermediate level, a count of the 10s, 11s and 12s, and the
/// score rule.
pub fn advanced(n: usize) -> CountCard {
    CountCard::new(advanced_base(n), Memory::Track(10), 0.5).with_late(ADVANCED_LATE)
}

/// The advanced level exactly as the strategy card prints it: the count by the table of
/// whole numbers on page 3.
pub fn advanced_printed(n: usize) -> CountCard {
    CountCard::new(advanced_base(n), Memory::Card, 0.5).with_late(ADVANCED_LATE)
}

/// The advanced level with the count extended to the 8s and 9s.
pub fn advanced_plus(n: usize) -> CountCard {
    CountCard::new(advanced_base(n), Memory::Track(8), 0.5).with_late(ADVANCED_LATE)
}

/// The endgame chart, an add-on to any level: once anyone's total with this round's
/// points is 150 or more, move the stay point by the cell for your banked total (rows:
/// under 140, 140-159, 160-179, 180+) and the leading opponent's total with this round's
/// points (columns: under 150, 150-169, 170-189, 190-199, 200+). On the advanced level it
/// replaces the score rule near the end; on the others use
/// `CountCard::late_only(level, ScoreRule::default()).with_end(END_CHART)`. Tuned on the
/// advanced level with four players (`sim levels --part chart`), starting from the best
/// strategy's choices.
pub const END_CHART: EndChart = EndChart { near: 150, shift: [[-4, 1, 4, 6, 20], [-4, -1, 0, 2, 20], [-8, -3, 6, 3, -6], [-11, -6, -6, -6, -3]] };
