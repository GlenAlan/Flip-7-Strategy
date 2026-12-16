use crate::cards::*;
use crate::game::*;
use crate::game::variant;
use crate::rng::Rng;
use crate::stats::{run_batch, run_parallel};
use crate::strategy::{Strategy, StrategySpec};

/// Test strategy: hit `hits` more times, then stay; prefer `target` when legal.
#[derive(Clone)]
struct T {
    hits: u32,
    target: usize,
}

impl Strategy for T {
    fn hit(&mut self, _: &State, _: usize, _: &mut Rng) -> bool {
        if self.hits > 0 {
            self.hits -= 1;
            true
        } else {
            false
        }
    }
    fn target(&mut self, _: &State, _: usize, _: Card, candidates: u64, _: &mut Rng) -> usize {
        if candidates >> self.target & 1 == 1 { self.target } else { candidates.trailing_zeros() as usize }
    }
}

#[derive(Default)]
struct Log(Vec<Event>);
impl Observer for Log {
    fn on(&mut self, _: &State, e: Event) {
        self.0.push(e);
    }
}

fn t(hits: u32, target: usize) -> T {
    T { hits, target }
}

/// Play one round of a 3-player game (dealer seat 0, so the deal order is 1, 2, 0)
/// with `cards` drawn in order. Returns the state and the event log.
fn round(strats: &mut [T], cards: &[Card]) -> (State, Vec<Event>) {
    let mut log = Log::default();
    let st = {
        let mut g = Game::new(Config::new(strats.len()), Rng::for_game(0, 0), strats, &mut log);
        g.script = cards.iter().rev().copied().collect();
        g.play_round();
        assert!(g.script.is_empty(), "unused scripted cards: {:?}", g.script);
        g.st.clone()
    };
    (st, log.0)
}

fn hand(numbers: &[u8]) -> u16 {
    numbers.iter().fold(0, |m, &n| m | 1 << n)
}

#[test]
fn rulebook_scoring_examples() {
    let p = Player { numbers: hand(&[3, 11, 5, 7, 10]), ..Player::default() };
    assert_eq!(p.round_score(), 36);
    assert_eq!(Player { doubles: 1, ..p }.round_score(), 72);
    assert_eq!(Player { bonus: 10, ..p }.round_score(), 46);
    let seven = Player { numbers: hand(&[3, 11, 5, 7, 10, 9, 4]), ..Player::default() };
    assert_eq!(seven.round_score(), 64);
    let p = Player { numbers: hand(&[11, 5, 12]), bonus: 4, ..Player::default() };
    assert_eq!(p.round_score(), 32);
    // x2 doubles numbers only, before adding modifiers.
    let p = Player { numbers: hand(&[5]), doubles: 1, bonus: 4, ..Player::default() };
    assert_eq!(p.round_score(), 14);
    // A lone x2 is worth nothing; a lone +N is worth N.
    assert_eq!(Player { doubles: 1, ..Player::default() }.round_score(), 0);
    assert_eq!(Player { bonus: 6, ..Player::default() }.round_score(), 6);
    assert_eq!(Player { status: Status::Busted, ..seven }.round_score(), 0);
}

#[test]
fn duplicate_number_busts() {
    let mut s = [t(0, 0), t(1, 0), t(0, 0)];
    let (st, log) = round(&mut s, &[5, 3, 4, 5]);
    assert_eq!(st.players[1].status, Status::Busted);
    assert!(log.contains(&Event::Bust { seat: 1, card: 5 }));
    assert_eq!(st.players[1].total, 0);
    assert_eq!(st.players[2].total, 3);
    assert_eq!(st.players[0].total, 4);
}

#[test]
fn second_chance_absorbs_one_duplicate() {
    let mut s = [t(0, 0), t(2, 0), t(0, 0)];
    let (st, log) = round(&mut s, &[SECOND_CHANCE, 3, 4, 5, 5]);
    let p = st.players[1];
    assert_eq!(p.status, Status::Stayed);
    assert!(!p.second_chance);
    assert_eq!(p.total, 5);
    assert!(log.contains(&Event::SecondChanceUsed { seat: 1, card: 5 }));
    // The Second Chance and the duplicate went to the discard pile.
    assert_eq!(st.discard[SECOND_CHANCE as usize], 1);
}

#[test]
fn seven_numbers_end_the_round_for_everyone() {
    let mut s = [t(0, 0), t(99, 0), t(99, 0)];
    let cards = [0, 12, 11, 1, 10, 2, 9, 3, 8, 4, 7, 5, 6, 6];
    let (st, log) = round(&mut s, &cards);
    assert!(log.contains(&Event::SevenCards { seat: 1 }));
    assert_eq!(st.players[1].total, 21 + 15);
    // Seat 2 was still active with six cards and banks them.
    assert_eq!(st.players[2].status, Status::Active);
    assert_eq!(st.players[2].total, 12 + 10 + 9 + 8 + 7 + 6);
    assert_eq!(st.players[0].total, 11);
}

#[test]
fn freeze_in_the_deal_skips_the_frozen_player() {
    let mut s = [t(0, 0), t(0, 2), t(0, 0)];
    // Seat 1 is dealt Freeze and freezes seat 2 before seat 2 gets a card. Seat 1 then
    // has nothing in front of them, so their first turn is a forced hit.
    let (st, log) = round(&mut s, &[FREEZE, 4, 7]);
    assert!(log.contains(&Event::Action { from: 1, to: 2, card: FREEZE }));
    assert_eq!(st.players[2].status, Status::Frozen);
    assert_eq!(st.players[2].total, 0);
    assert_eq!(st.players[0].total, 4);
    assert_eq!(st.players[1].total, 7);
}

#[test]
fn flip_three_defers_actions_and_keeps_second_chance() {
    let mut s = [t(0, 0), t(0, 2), t(0, 0)];
    s[2].target = 0;
    // Deal: seat 1 gets Flip Three, plays it on seat 2, who flips 5, Freeze, Second
    // Chance. After the three cards seat 2 plays the Freeze on seat 0. The deal then
    // continues: seat 2 gets 6, seat 0 is frozen. Seat 1 must hit (nothing in front).
    let (st, log) = round(&mut s, &[FLIP_THREE, 5, FREEZE, SECOND_CHANCE, 6, 8]);
    let deferred = log.iter().position(|e| *e == Event::Deferred { seat: 2, card: FREEZE }).unwrap();
    let played = log.iter().position(|e| *e == Event::Action { from: 2, to: 0, card: FREEZE }).unwrap();
    let sc_draw = log.iter().position(|e| *e == Event::Draw { seat: 2, card: SECOND_CHANCE }).unwrap();
    assert!(deferred < sc_draw && sc_draw < played, "Freeze must wait for all three cards");
    assert_eq!(st.players[0].status, Status::Frozen);
    assert_eq!(st.players[2].total, 11);
    assert_eq!(st.players[1].total, 8);
}

#[test]
fn flip_three_stops_on_bust_and_drops_deferred_actions() {
    let mut s = [t(0, 0), t(0, 2), t(0, 0)];
    // Seat 2 flips 5, Freeze, 5: busts on the third card; the Freeze is never played.
    let (st, log) = round(&mut s, &[FLIP_THREE, 5, FREEZE, 5, 4, 9]);
    assert_eq!(st.players[2].status, Status::Busted);
    assert!(!log.iter().any(|e| matches!(e, Event::Action { card: FREEZE, .. })));
    assert_eq!(st.players[0].total, 4);
    assert_eq!(st.players[1].total, 9);
}

#[test]
fn flip_three_stops_early_on_bust() {
    let mut s = [t(0, 0), t(0, 2), t(0, 0)];
    // Seat 2 busts on the second card and does not take a third.
    let (st, _) = round(&mut s, &[FLIP_THREE, 5, 5, 4, 9]);
    assert_eq!(st.players[2].status, Status::Busted);
    assert_eq!(st.players[1].total, 9);
}

#[test]
fn nested_flip_three_resolves_after_the_first() {
    let mut s = [t(0, 0), t(0, 2), t(0, 0)];
    s[2].target = 0;
    // Seat 2 flips 1, Flip Three, 2; then plays the Flip Three on seat 0 who flips 3, 4, 6.
    let (st, log) = round(&mut s, &[FLIP_THREE, 1, FLIP_THREE, 2, 3, 4, 6, 7, 8, 9]);
    assert!(log.contains(&Event::Action { from: 2, to: 0, card: FLIP_THREE }));
    // Deal continues: seat 2 gets 7, seat 0 gets 8. Seat 1 forced hit: 9.
    assert_eq!(st.players[2].total, 1 + 2 + 7);
    assert_eq!(st.players[0].total, 3 + 4 + 6 + 8);
    assert_eq!(st.players[1].total, 9);
}

#[test]
fn spare_second_chance_is_given_away() {
    let mut s = [t(0, 0), t(1, 2), t(0, 0)];
    let (st, log) = round(&mut s, &[SECOND_CHANCE, 3, 4, SECOND_CHANCE]);
    assert!(log.contains(&Event::SecondChanceGiven { from: 1, to: 2 }));
    assert!(st.players[1].second_chance || st.players[1].status != Status::Active);
    assert_eq!(st.players[2].total, 3);
}

#[test]
fn only_active_player_must_target_themself() {
    let mut s = [t(0, 1)];
    let (st, log) = round(&mut s, &[FREEZE]);
    assert!(log.contains(&Event::Action { from: 0, to: 0, card: FREEZE }));
    assert_eq!(st.players[0].status, Status::Frozen);
}

#[test]
fn cards_are_conserved_and_games_finish() {
    for players in [1, 2, 3, 4, 7, 18, 19, 36] {
        let cfg = Config::new(players);
        let mut strats = vec![StrategySpec::Random { hit_chance: 0.7 }; players];
        for g in 0..300 {
            let mut obs = ();
            let mut game = Game::new(cfg, Rng::for_game(42, g), &mut strats, &mut obs);
            let out = game.play();
            assert_eq!(game.st.cards_accounted(), cfg.decks as u32 * CARDS_PER_DECK);
            assert!(out.capped || out.best >= cfg.target);
        }
    }
}

#[test]
fn deterministic_and_thread_count_independent() {
    let cfg = Config::new(5);
    let strats: Vec<_> = (0..5).map(|i| StrategySpec::Random { hit_chance: 0.2 * i as f32 }).collect();
    let a = run_batch(cfg, &strats, 9, 0, 2_000);
    let b = run_parallel(cfg, &strats, 9, 0, 2_000, 7);
    assert_eq!(a, b);
    assert_eq!(a.games, 2_000);
    let wins: u64 = a.seats.iter().map(|s| s.wins).sum();
    assert!(wins > 1_900);
}

// ---- strategy building blocks --------------------------------------------------------

use crate::strategy::{
    COUNT_K, COUNT_S, CountThresholds, ParamStrategy, TargetRule, Targeting, behind_near_target, endgame, hand_key, rule_target,
};
use std::sync::Arc;

/// A 4-seat state with the given banked totals and number cards in front.
fn table_state(totals: [u32; 4], hands: [&[u8]; 4]) -> State {
    let mut st = State::new(Config::new(4));
    for i in 0..4 {
        st.players[i].total = totals[i];
        st.players[i].numbers = hand(hands[i]);
        st.players[i].front = hands[i].len() as u8;
    }
    st
}

#[test]
fn target_rules_pick_the_right_seat() {
    let st = table_state([50, 120, 90, 120], [&[3], &[2], &[12, 10], &[1]]);
    let all = 0b1111;
    // Projected: 53, 122, 112, 121. Seat 0 choosing never picks itself.
    assert_eq!(rule_target(&st, 0, TargetRule::Leader, all), 1);
    assert_eq!(rule_target(&st, 0, TargetRule::MostAtRisk, all), 2);
    assert_eq!(rule_target(&st, 0, TargetRule::LeastProgress, all), 3);
    assert_eq!(rule_target(&st, 1, TargetRule::Trailing, all), 0);
    // Banked: 50, 120, 90, 120; less the points in front: 47, 118, 68, 119.
    assert_eq!(rule_target(&st, 0, TargetRule::Banked, all), 1);
    assert_eq!(rule_target(&st, 0, TargetRule::BankedLessFront, all), 3);
    // Only legal targets count; ties go to the lowest seat.
    assert_eq!(rule_target(&st, 1, TargetRule::Leader, 0b0101), 2);
    let tie = table_state([10, 10, 10, 10], [&[], &[5], &[5], &[]]);
    assert_eq!(rule_target(&tie, 0, TargetRule::MostAtRisk, 0b1111), 1);
    // Only yourself is legal.
    assert_eq!(rule_target(&st, 2, TargetRule::Leader, 0b0100), 2);
}

#[test]
fn endgame_rules() {
    // Seat 0 can bank 195 + 12 = 207, beating everyone: stay.
    let st = table_state([195, 150, 100, 0], [&[12], &[], &[], &[]]);
    assert_eq!(endgame(&st, 0, true, true, 0), Some(false));
    assert_eq!(endgame(&st, 0, false, true, 0), None);
    // Seat 1 has stayed on 205; seat 0 projects 197: must chase.
    let mut st = table_state([190, 200, 100, 0], [&[7], &[5], &[], &[]]);
    st.players[1].status = Status::Stayed;
    assert_eq!(endgame(&st, 0, true, true, 0), Some(true));
    assert_eq!(endgame(&st, 0, true, false, 0), None);
    // If seat 1 were still active, its 205 is not banked yet: no chase.
    st.players[1].status = Status::Active;
    assert_eq!(endgame(&st, 0, true, true, 0), None);
    // Seat 0 can bank 207; seat 1, still in the round, shows 196. Just ahead is enough
    // with no lead required, not with a lead of 15; a stayed player needs no lead.
    let mut st = table_state([195, 190, 100, 0], [&[12], &[6], &[], &[]]);
    assert_eq!(endgame(&st, 0, true, true, 0), Some(false));
    assert_eq!(endgame(&st, 0, true, true, 15), None);
    st.players[1].status = Status::Stayed;
    assert_eq!(endgame(&st, 0, true, true, 15), Some(false));
}

#[test]
fn param_strategy_follows_thresholds() {
    let ps = ParamStrategy { endgame: false, chase: false, ..ParamStrategy::default() };
    // Seat 0: 12 + 11 = 23 < 25 -> hit. Seat 1: 12 + 10 + 3 = 25 -> stay.
    // Seat 2: one card -> stay_at[0] = 255 -> always hit. Seat 3: nothing yet -> hit.
    let mut st = table_state([0; 4], [&[12, 11], &[12, 10, 3], &[12], &[]]);
    assert!(ps.hit(&st, 0));
    assert!(!ps.hit(&st, 1));
    assert!(ps.hit(&st, 2));
    assert!(ps.hit(&st, 3));
    // A Second Chance overrides the threshold, unless sc_hit is off.
    st.players[1].second_chance = true;
    assert!(ps.hit(&st, 1));
    assert!(!ParamStrategy { sc_hit: false, ..ps }.hit(&st, 1));
    // Seven numbers always stay, whatever the threshold.
    let st = table_state([0; 4], [&[0, 1, 2, 3, 4, 5, 6], &[], &[], &[]]);
    assert!(!ParamStrategy { stay_at: [255; 6], ..ps }.hit(&st, 0));
    // Endgame: banking 195 + 23 wins outright, so stay even below the threshold.
    let st = table_state([195, 100, 0, 0], [&[12, 11], &[], &[], &[]]);
    assert!(!ParamStrategy::default().hit(&st, 0));
    assert!(ps.hit(&st, 0));
    // Adaptation: 40 behind the leader with adapt 2 moves thresholds up 4 points.
    let st = table_state([60, 100, 0, 0], [&[12, 10, 5], &[], &[], &[]]);
    assert!(!ps.hit(&st, 0)); // 27 >= 25
    assert!(ParamStrategy { adapt: 2, ..ps }.hit(&st, 0)); // 27 < 29
    assert!(!ParamStrategy { adapt: -2, ..ps }.hit(&st, 0));
}

#[test]
fn modifiers_set_the_mods_mask() {
    let mut s = [t(0, 0), t(2, 0), t(0, 0)];
    let (st, _) = round(&mut s, &[5, 3, 4, X2, PLUS_FIRST + 1]);
    let p = st.players[1];
    assert_eq!(p.mods, 1 << 5 | 1 << 1);
    assert_eq!(p.doubles, 1);
    assert_eq!(p.bonus, 4);
    assert_eq!(p.round_score(), 5 * 2 + 4);
    assert_eq!(hand_key(&p), 1 << 5 | (p.mods as u32) << 13);
}

#[test]
fn count_strategy_reads_the_deck() {
    // Holding 12 and 11: with a full deck the bust chance is 21/92; remove most 11s and
    // 12s and it drops to 2/73.
    let theta = vec![(0.10 * 65536.0) as u32; COUNT_K * COUNT_S];
    let mut spec = StrategySpec::Count { thresholds: Arc::new(CountThresholds { theta }), targeting: Targeting::RANDOM };
    let mut st = table_state([0; 4], [&[12, 11], &[], &[], &[]]);
    st.deck[12] -= 1;
    st.deck[11] -= 1;
    st.deck_len -= 2;
    let mut rng = Rng::for_game(0, 0);
    assert!(!spec.hit(&st, 0, &mut rng));
    st.deck_len -= st.deck[12] as u32 - 1 + st.deck[11] as u32 - 1;
    st.deck[12] = 1;
    st.deck[11] = 1;
    assert!(spec.hit(&st, 0, &mut rng));
}

#[test]
fn self_flip_three_levels() {
    // Seat 0 holds nothing, seat 1 holds 2 + 3 (sum 5), seat 2 holds 12 + 11 with 25 in
    // front of it this round. Everyone is active.
    let st = table_state([0; 4], [&[], &[2, 3], &[12, 11], &[]]);
    let all = 0b1111u64;
    let mut rng = Rng::for_game(0, 0);
    let spec = |self_flip: u8| StrategySpec::Param(ParamStrategy {
        targeting: Targeting { self_flip, ..Targeting::SENSIBLE },
        ..ParamStrategy::default()
    });
    // Level 0: never; Flip Three goes to the player most at risk (seat 2).
    assert_eq!(spec(0).target(&st, 0, FLIP_THREE, all, &mut rng), 2);
    // Level 1: only with no numbers.
    assert_eq!(spec(1).target(&st, 0, FLIP_THREE, all, &mut rng), 0);
    assert_eq!(spec(1).target(&st, 1, FLIP_THREE, all, &mut rng), 2);
    // Level 4 (cost < 0.5): two numbers summing to 5 qualifies, 12 + 11 does not.
    assert_eq!(spec(4).target(&st, 1, FLIP_THREE, all, &mut rng), 1);
    assert_eq!(spec(4).target(&st, 2, FLIP_THREE, all, &mut rng), 1);
    // Level 7: always, but only Flip Three and only if you are a candidate.
    assert_eq!(spec(7).target(&st, 2, FLIP_THREE, all, &mut rng), 2);
    assert_ne!(spec(7).target(&st, 2, FREEZE, all, &mut rng), 2);
    assert_eq!(spec(7).target(&st, 2, FLIP_THREE, 0b0011, &mut rng), 1);
}

// ---- resuming from a decision ----------------------------------------------------------

/// Wraps a strategy; at decision `at` of `seat` it saves the state and random stream.
#[derive(Clone)]
struct Snap {
    inner: StrategySpec,
    seat: usize,
    at: u32,
    count: u32,
    saved: Option<(State, Rng, bool)>,
}

impl Strategy for Snap {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let h = self.inner.hit(st, seat, rng);
        if seat == self.seat {
            if self.count == self.at {
                self.saved = Some((st.clone(), *rng, h));
            }
            self.count += 1;
        }
        h
    }
    fn target(&mut self, st: &State, seat: usize, card: Card, c: u64, rng: &mut Rng) -> usize {
        self.inner.target(st, seat, card, c, rng)
    }
}

#[test]
fn resuming_from_a_decision_replays_the_game() {
    let cfg = Config::new(4);
    let spec = StrategySpec::Param(crate::strategy::ParamStrategy::default());
    let mut checked = 0;
    for g in 0..60u64 {
        let seat = (g % 4) as usize;
        let at = (g % 7) as u32;
        let mut strats: Vec<Snap> = (0..4).map(|_| Snap { inner: spec.clone(), seat, at, count: 0, saved: None }).collect();
        let out = play_game(cfg, 3, g, &mut strats, &mut ());
        let Some((st, rng, h)) = strats[seat].saved.clone() else { continue };
        let mut again: Vec<StrategySpec> = vec![spec.clone(); 4];
        // Same choice, same stream: the same game.
        let o2 = Game::resume_from(st.clone(), rng, &mut again, &mut ()).play_from(seat, Some(h));
        assert_eq!(o2, out, "game {g}");
        // Letting the strategy choose gives the same too.
        let o3 = Game::resume_from(st, rng, &mut again, &mut ()).play_from(seat, None);
        assert_eq!(o3, out, "game {g}");
        checked += 1;
    }
    assert!(checked > 40, "{checked}");
}

#[test]
fn push_rule_hits_when_not_ahead_near_the_target() {
    // Seat 0: 175 banked with 9 + 12 in front (projected 196), above every threshold.
    // Seat 1, still in the round, shows 190 + 6 = 196: level.
    let mut st = table_state([175, 190, 0, 0], [&[9, 12], &[6], &[], &[]]);
    let card = ParamStrategy { stay_at: [255, 20, 20, 20, 20, 20], ..ParamStrategy::default() };
    assert!(!card.hit(&st, 0), "without E3 the threshold says stay");
    assert!(ParamStrategy { push: 20, ..card }.hit(&st, 0), "level and within 20: hit");
    assert!(!ParamStrategy { push: 3, ..card }.hit(&st, 0), "not within 3 of the target");
    assert!(behind_near_target(&st, 0, 4));
    // One point ahead of everyone: E3 does not apply.
    st.players[1].total = 189;
    assert!(!ParamStrategy { push: 20, ..card }.hit(&st, 0));
    assert!(!behind_near_target(&st, 0, 20));
}

/// The rules allow an endless round: with only a Second Chance and a duplicate left to
/// draw, a player who always hits draws them alternately for ever (using the Second
/// Chance sends both back to the discard pile, which becomes the draw pile again). The
/// per-round draw cap ends such a round as if the cards had run out.
#[test]
fn endless_second_chance_loop_is_capped() {
    let cfg = Config::new(2);
    let mut st = State::new(cfg);
    st.start_round();
    // Seat 0 holds a 5 and a Second Chance and is the only player left; the draw pile is
    // one 5; every other card is on the table.
    st.players[0].numbers = hand(&[5]);
    st.players[0].second_chance = true;
    st.players[0].front = 2;
    st.players[1].status = Status::Stayed;
    st.active = 1;
    st.deck = [0; NUM_TYPES];
    st.deck[5] = 1;
    st.deck_len = 1;
    st.table = full_deck(1);
    st.table[5] -= 1;
    let mut strats = [t(u32::MAX, 0), t(0, 0)];
    let mut log = Log::default();
    let total = {
        let mut g = Game::resume_from(st, Rng::for_game(0, 0), &mut strats, &mut log);
        g.st.cfg.max_rounds = 1;
        // The 5 (Second Chance used), then the Second Chance and the 5 again, and so on.
        g.script = (0..1000).map(|i| if i % 2 == 0 { 5 } else { SECOND_CHANCE }).rev().collect();
        g.play_from(0, None);
        g.st.players[0].total
    };
    let draws = log.0.iter().take_while(|e| **e != Event::RoundEnd).filter(|e| matches!(e, Event::Draw { .. })).count();
    assert_eq!(draws as u32, ROUND_DRAW_CAP_PER_DECK);
    assert!(log.0.contains(&Event::OutOfCards));
    assert_eq!(total, 5, "the round is scored as it stands");
}

// ---- one test per rulebook clause not covered above (see tools/reference/RULES-AUDIT.md)

#[test]
fn deal_starts_left_of_the_dealer_and_ends_with_the_dealer() {
    let mut s = [t(0, 0), t(0, 0), t(0, 0), t(0, 0)];
    let (st, log) = round(&mut s, &[1, 2, 3, 4]);
    let order: Vec<u8> = log.iter().filter_map(|e| if let Event::Draw { seat, .. } = e { Some(*seat) } else { None }).collect();
    assert_eq!(order, [1, 2, 3, 0]);
    assert_eq!([st.players[1].total, st.players[2].total, st.players[3].total, st.players[0].total], [1, 2, 3, 4]);
}

/// Records the dealer at the start of every round.
#[derive(Default)]
struct Dealers(Vec<u8>);
impl Observer for Dealers {
    fn on(&mut self, st: &State, e: Event) {
        if e == Event::RoundStart {
            self.0.push(st.dealer);
        }
    }
}

#[test]
fn the_deal_passes_left_every_round() {
    let cfg = Config::new(5);
    let mut strats = vec![StrategySpec::Random { hit_chance: 0.6 }; 5];
    let mut d = Dealers::default();
    Game::new(cfg, Rng::for_game(3, 1), &mut strats, &mut d).play();
    assert!(d.0.len() > 5);
    for (r, &dealer) in d.0.iter().enumerate() {
        assert_eq!(dealer as usize, r % 5);
    }
}

#[test]
fn a_frozen_player_banks_their_points() {
    // Deal: seat 1 +4, seat 2 5, seat 0 3. Seat 1 hits a 7; seat 2 stays; seat 0 hits a
    // Freeze and plays it on seat 1, who banks 7 + 4. The Freeze card scores nothing.
    let mut s = [t(1, 1), t(1, 0), t(0, 0)];
    let (st, log) = round(&mut s, &[PLUS_FIRST + 1, 5, 3, 7, FREEZE]);
    assert!(log.contains(&Event::Action { from: 0, to: 1, card: FREEZE }));
    assert_eq!(st.players[1].status, Status::Frozen);
    assert_eq!(st.players[1].total, 11);
    assert_eq!(st.players[2].total, 5);
    assert_eq!(st.players[0].total, 3);
}

#[test]
fn flip_three_stops_at_seven_numbers() {
    // Seat 1 collects 1 to 5, then hits a Flip Three when nobody else is in the round, so
    // plays it on themself: 6 and 7 complete seven numbers and the third card is not taken.
    let mut s = [t(0, 0), t(5, 1), t(0, 0)];
    let (st, log) = round(&mut s, &[1, 12, 11, 2, 3, 4, 5, FLIP_THREE, 6, 7]);
    assert!(log.contains(&Event::SevenCards { seat: 1 }));
    let draws = log.iter().filter(|e| matches!(e, Event::Draw { seat: 1, .. })).count();
    assert_eq!(draws, 8, "deal, five hits, two Flip Three cards");
    assert_eq!(st.players[1].total, 28 + 15);
}

#[test]
fn a_spare_second_chance_nobody_can_take_is_discarded() {
    // Seat 1 holds a Second Chance; the others have stayed; seat 1 draws another one.
    let mut s = [t(0, 0), t(2, 0), t(0, 0)];
    let (_, log) = round(&mut s, &[SECOND_CHANCE, 3, 4, 5, SECOND_CHANCE]);
    assert!(log.contains(&Event::SecondChanceDiscarded { seat: 1 }));
}

#[test]
fn a_second_chance_drawn_in_flip_three_while_holding_one_is_given_away() {
    // Seat 1 is dealt Flip Three, plays it on themself, and flips Second Chance, 4, Second
    // Chance: the second one goes to another active player (seats 2 and 0 have not been
    // dealt yet but are in the round). The deal then continues.
    let mut s = [t(0, 0), t(0, 1), t(0, 0)];
    let (st, log) = round(&mut s, &[FLIP_THREE, SECOND_CHANCE, 4, SECOND_CHANCE, 5, 6]);
    assert!(log.contains(&Event::SecondChanceGiven { from: 1, to: 0 }));
    assert!(st.players[0].second_chance && st.players[1].second_chance);
    assert_eq!([st.players[1].total, st.players[2].total, st.players[0].total], [4, 5, 6]);
}

#[test]
fn unused_second_chances_are_discarded_at_the_end_of_the_round() {
    let mut s = [t(0, 0), t(0, 0), t(0, 0)];
    let (mut st, _) = round(&mut s, &[SECOND_CHANCE, 3, 4]);
    assert_eq!(st.discard[SECOND_CHANCE as usize], 1);
    assert_eq!(st.players[1].total, 0, "a Second Chance scores nothing");
    st.start_round();
    assert!(!st.players[1].second_chance);
}

#[test]
fn modifiers_never_bust_and_do_not_count_towards_seven() {
    // One seat: six numbers plus x2 and +4 is still six numbers, so no bonus.
    let mut s = [t(7, 0)];
    let (st, log) = round(&mut s, &[1, 2, 3, 4, 5, 6, X2, PLUS_FIRST + 1]);
    assert!(!log.iter().any(|e| matches!(e, Event::SevenCards { .. })));
    assert_eq!(st.players[0].total, 21 * 2 + 4);
    // With two decks (19 players) a second x2 does not bust; each one doubles.
    let mut s = vec![t(0, 0); 19];
    s[1] = t(2, 0);
    let mut cards = vec![5];
    cards.extend([12; 18]);
    cards.extend([X2, X2]);
    let (st, _) = round(&mut s, &cards);
    assert_eq!(st.players[1].status, Status::Stayed);
    assert_eq!(st.players[1].total, 20);
}

#[test]
fn a_player_may_stay_with_only_a_modifier_and_scores_it() {
    let mut s = [t(0, 0), t(0, 0), t(0, 0)];
    let (st, log) = round(&mut s, &[PLUS_FIRST + 2, 3, 4]);
    assert!(log.contains(&Event::Stay { seat: 1 }));
    assert_eq!(st.players[1].total, 6);
}

/// Records the draw pile at each reshuffle.
#[derive(Default)]
struct Reshuffles(Vec<[u8; NUM_TYPES]>);
impl Observer for Reshuffles {
    fn on(&mut self, st: &State, e: Event) {
        if e == Event::Reshuffle {
            self.0.push(st.deck);
        }
    }
}

#[test]
fn a_reshuffle_mid_round_leaves_the_cards_in_front_of_players() {
    // One 9 left in the draw pile; everything else in the discard pile. Seat 1 is dealt
    // the 9, then the discards become the new pile, without the 9 in front of seat 1.
    let mut strats = [t(0, 0), t(0, 0), t(0, 0)];
    let mut obs = Reshuffles::default();
    let mut g = Game::new(Config::new(3), Rng::for_game(0, 0), &mut strats, &mut obs);
    g.st.deck = [0; NUM_TYPES];
    g.st.deck[9] = 1;
    g.st.deck_len = 1;
    g.st.discard = full_deck(1);
    g.st.discard[9] -= 1;
    g.st.discard_len = CARDS_PER_DECK - 1;
    g.script = vec![4, 3, 9];
    g.play_round();
    let pile = obs.0.first().expect("a reshuffle");
    assert_eq!(pile[9], 8);
    assert_eq!(pile.iter().map(|&c| c as u32).sum::<u32>(), CARDS_PER_DECK - 1);
}

#[test]
fn the_deck_is_not_reshuffled_between_rounds() {
    let mut s = [t(1, 0), t(0, 0), t(0, 0)];
    let (st, _) = round(&mut s, &[3, 4, 5, 6]);
    assert_eq!(st.deck_len, CARDS_PER_DECK - 4);
    assert_eq!(st.discard_len, 4);
}

#[test]
fn the_game_ends_after_the_round_and_the_most_points_win() {
    let play = |last: Card| {
        // Seat 1 (190) reaches 202 and stays; the round goes on, and seat 0 (195) can
        // still pass or tie them.
        let mut strats = [t(1, 0), t(0, 0), t(1, 0)];
        let mut obs = ();
        let mut g = Game::new(Config::new(3), Rng::for_game(0, 0), &mut strats, &mut obs);
        g.st.players[0].total = 195;
        g.st.players[1].total = 190;
        g.script = vec![last, 6, 4, 3, 12];
        g.play()
    };
    let out = play(7);
    assert_eq!((out.rounds, out.best, out.winners), (1, 206, 0b001));
    let out = play(3);
    assert_eq!((out.rounds, out.best, out.winners), (1, 202, 0b011), "a tie: both win");
}

// ---- alternative readings of the rules (game::variant) ---------------------------

/// [`round`] under the given rule variants.
fn round_with(rules: u8, strats: &mut [T], cards: &[Card]) -> (State, Vec<Event>) {
    let mut log = Log::default();
    let st = {
        let cfg = Config { rules, ..Config::new(strats.len()) };
        let mut g = Game::new(cfg, Rng::for_game(0, 0), strats, &mut log);
        g.script = cards.iter().rev().copied().collect();
        g.play_round();
        assert!(g.script.is_empty(), "unused scripted cards: {:?}", g.script);
        g.st.clone()
    };
    (st, log.0)
}

fn draw_seats(log: &[Event]) -> Vec<u8> {
    log.iter().filter_map(|e| if let Event::Draw { seat, .. } = e { Some(*seat) } else { None }).collect()
}

#[test]
fn variant_whole_turns() {
    let cards = [1, 2, 3, 4, 5, 6, 7];
    let (_, log) = round(&mut [t(1, 0), t(2, 0), t(1, 0)], &cards);
    assert_eq!(draw_seats(&log), [1, 2, 0, 1, 2, 0, 1]);
    let (_, log) = round_with(variant::WHOLE_TURNS, &mut [t(1, 0), t(2, 0), t(1, 0)], &cards);
    assert_eq!(draw_seats(&log), [1, 2, 0, 1, 1, 2, 0]);
}

#[test]
fn variant_deal_skips_players_with_cards() {
    // Seat 1 is dealt Flip Three and plays it on seat 2 (5, 6, 7); seat 2 then gets no deal card.
    let mut s = [t(0, 0), t(0, 2), t(0, 0)];
    let (st, _) = round_with(variant::DEAL_SKIPS_PLAYERS_WITH_CARDS, &mut s, &[FLIP_THREE, 5, 6, 7, 8, 9]);
    assert_eq!([st.players[2].total, st.players[0].total, st.players[1].total], [18, 8, 9]);
}

/// Records the discard pile size when a Second Chance is used.
#[derive(Default)]
struct DiscardAtUse(Vec<u32>);
impl Observer for DiscardAtUse {
    fn on(&mut self, st: &State, e: Event) {
        if matches!(e, Event::SecondChanceUsed { .. }) {
            self.0.push(st.discard_len);
        }
    }
}

#[test]
fn variant_discards_wait_for_round_end() {
    for (rules, expect) in [(0, 2), (variant::DISCARDS_WAIT_FOR_ROUND_END, 0)] {
        let mut strats = [t(0, 0), t(2, 0), t(0, 0)];
        let mut obs = DiscardAtUse::default();
        let discarded = {
            let mut g = Game::new(Config { rules, ..Config::new(3) }, Rng::for_game(0, 0), &mut strats, &mut obs);
            g.script = [SECOND_CHANCE, 3, 4, 5, 5].iter().rev().copied().collect();
            g.play_round();
            g.st.discard_len
        };
        assert_eq!(obs.0, [expect]);
        assert_eq!(discarded, 5, "everything is discarded by the end of the round");
    }
}

#[test]
fn variant_nested_bust_keeps_deferred() {
    // Seat 1 is dealt Flip Three, plays it on themself: 5, Flip Three, Freeze. The Flip Three
    // goes on themself again and they bust on a 5. Standard: the Freeze is dropped. Variant:
    // seat 1 still plays it, here on seat 0 (the lowest legal seat for this test strategy).
    let cards = [FLIP_THREE, 5, FLIP_THREE, FREEZE, 5, 6, 7];
    let (st, _) = round(&mut [t(0, 0), t(0, 1), t(0, 0)], &cards);
    assert_eq!(st.players[0].status, Status::Stayed);
    let (st, log) = round_with(variant::NESTED_BUST_KEEPS_DEFERRED, &mut [t(0, 0), t(0, 1), t(0, 0)], &cards[..6]);
    assert!(log.contains(&Event::Action { from: 1, to: 0, card: FREEZE }));
    assert_eq!(st.players[0].status, Status::Frozen);
}

#[test]
fn variant_cancelled_duplicate_not_counted() {
    // Seat 1 holds 5 and a Second Chance; seat 0 makes them flip three: 5 (cancelled), 6,
    // 7, and in the variant one more card, 8.
    let mut strats = [t(1, 1), t(1, 0), t(0, 0)];
    let base = [5, 3, 4, SECOND_CHANCE, FLIP_THREE, 5, 6, 7];
    let (st, _) = round(&mut strats.clone(), &base);
    assert_eq!(st.players[1].total, 18);
    let mut cards = base.to_vec();
    cards.push(8);
    let (st, _) = round_with(variant::CANCELLED_DUPLICATE_NOT_COUNTED, &mut strats, &cards);
    assert_eq!(st.players[1].total, 26);
}

#[test]
fn variant_tie_replay() {
    let play = |rules: u8| {
        let mut strats = [t(1, 0), t(0, 0), t(1, 0)];
        let mut obs = ();
        let mut g = Game::new(Config { rules, ..Config::new(3) }, Rng::for_game(0, 0), &mut strats, &mut obs);
        g.st.players[0].total = 195;
        g.st.players[1].total = 190;
        g.script = vec![3, 6, 4, 3, 12];
        g.play()
    };
    assert_eq!(play(0).rounds, 1);
    let out = play(variant::TIE_REPLAY);
    assert!(out.rounds > 1 && out.winners.count_ones() == 1);
}
