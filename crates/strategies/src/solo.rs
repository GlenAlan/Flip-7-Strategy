//! The solo variant in the simulator: reach the target in as few rounds as possible.
//!
//! The optimum is computed in Model S by [`sim_solver::solo`] (a fresh deck every round,
//! a duplicate thrown away with a Second Chance returned to the deck, a Flip Three
//! drawn during a Flip Three set aside). [`SoloPolicy`] plays that optimum by banked
//! total and hand, so simulation of the real game (deck kept between rounds, every
//! card exact) measures what the simplifications cost. [`evaluate`] values any
//! strategy exactly in Model S.
//!
//! The tests check Model S against exact search over the engine itself
//! ([`sim_engine::exact`]), with the same two simplifications applied to the engine's
//! positions, on a reduced deck where that search is small.

use std::sync::Arc;

use rayon::prelude::*;
use sim_engine::cards::X2;
use sim_engine::strategy::TABLE_WORDS;
use sim_engine::{Card, Config, DecisionTable, Player, Rng, State, Strategy, hand_key};
pub use sim_solver::solo::{SoloDeck, SoloGame, SoloRound, solve_game};

/// A player holding hand `key` with `total` banked, as strategies see it.
pub fn player_of(key: u32, total: u32) -> Player {
    let numbers = (key & 0x1fff) as u16;
    let mods = (key >> 13 & 0x3f) as u8;
    let bonus: u8 = (0..5).filter(|i| mods >> i & 1 == 1).map(|i| 2 * (i + 1)).sum();
    let doubles = mods >> (X2 - sim_engine::cards::PLUS_FIRST) & 1;
    Player { numbers, mods, bonus, doubles, second_chance: key >> 19 & 1 == 1, front: 1, total, ..Player::default() }
}

pub struct Solo {
    pub game: SoloGame,
    /// Optimal Hit/Stay by banked total (Model S, hands with nothing else drawn).
    pub tables: Arc<Vec<DecisionTable>>,
}

/// Solve the solo variant (Model S, full deck). `log` gets (totals done, passes).
pub fn solve(target: u32, log: &mut dyn FnMut(u32, u32)) -> Solo {
    let mut round = SoloRound::new(SoloDeck::full());
    let mut game = solve_game(&mut round, target, None, log);
    let tables = std::mem::take(&mut game.tables).into_iter().map(|bits| DecisionTable { bits }).collect();
    Solo { game, tables: Arc::new(tables) }
}

/// Hit/Stay of `strategy` for every hand at every banked total below `target`, asked
/// with that hand and total only (the solo table).
pub fn decisions<S: Strategy + Clone + Sync>(target: u32, strategy: &S) -> Vec<Vec<u32>> {
    (0..target)
        .into_par_iter()
        .map(|t| {
            let mut st = State::new(Config { target, ..Config::new(1) });
            let mut rng = Rng::for_game(1, t as u64);
            let mut s = strategy.clone();
            let mut bits = vec![0u32; TABLE_WORDS];
            for key in 0..(1u32 << 20) {
                if (key & 0x1fff).count_ones() > 6 {
                    continue;
                }
                st.players[0] = player_of(key, t);
                if s.hit(&st, 0, &mut rng) {
                    bits[(key >> 5) as usize] |= 1 << (key & 31);
                }
            }
            bits
        })
        .collect()
}

/// Exact expected rounds to the target from every total in Model S when Hit/Stay
/// follows `strategy` (asked with the hand and total only).
pub fn evaluate<S: Strategy + Clone + Sync>(round: &mut SoloRound, target: u32, strategy: &S) -> SoloGame {
    let bits = decisions(target, strategy);
    let rule = |t: u32, key: u32| bits[t as usize][(key >> 5) as usize] >> (key & 31) & 1 == 1;
    solve_game(round, target, Some(&rule), &mut |_, _| {})
}

/// Plays a solo table: Hit/Stay by banked total and hand.
#[derive(Clone)]
pub struct SoloPolicy {
    pub tables: Arc<Vec<DecisionTable>>,
}

impl Strategy for SoloPolicy {
    fn hit(&mut self, st: &State, seat: usize, _: &mut Rng) -> bool {
        let p = &st.players[seat];
        let t = (p.total as usize).min(self.tables.len() - 1);
        self.tables[t].hit(hand_key(p))
    }
    fn target(&mut self, _: &State, seat: usize, _: Card, candidates: u64, _: &mut Rng) -> usize {
        if candidates >> seat & 1 == 1 { seat } else { candidates.trailing_zeros() as usize }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::cards::{FLIP_THREE, FREEZE, SECOND_CHANCE};
    use sim_engine::exact::{Builder, Tree, Vs, return_discarded_numbers, set_aside_nested_flip_threes};

    /// Never asked anything in a solo round (targets are forced; the search decides Hit).
    #[derive(Clone)]
    struct Nobody;

    impl Strategy for Nobody {
        fn hit(&mut self, _: &State, _: usize, _: &mut Rng) -> bool {
            true
        }
        fn target(&mut self, _: &State, seat: usize, _: Card, _: u64, _: &mut Rng) -> usize {
            seat
        }
    }

    /// A small deck: numbers 0..=6, modifiers +2, +4 and x2, two of each action card.
    fn small() -> (State, SoloDeck) {
        let mut st = State::new(Config::new(1));
        st.start_round();
        let mut deck = SoloDeck::full();
        deck.numbers[7..=12].fill(0);
        deck.mods = 0b10_0011;
        deck.second_chances = 2;
        deck.flip_threes = 2;
        deck.freezes = 2;
        for c in 0..sim_engine::cards::NUM_TYPES {
            let want = match c as Card {
                c if c <= 12 => deck.numbers[c as usize],
                c if (sim_engine::cards::PLUS_FIRST..=X2).contains(&c) => deck.mods >> (c - sim_engine::cards::PLUS_FIRST) & 1,
                SECOND_CHANCE => deck.second_chances,
                FLIP_THREE => deck.flip_threes,
                FREEZE => deck.freezes,
                _ => unreachable!(),
            };
            st.deck_len = st.deck_len - st.deck[c] as u32 + want as u32;
            st.deck[c] = want;
        }
        (st, deck)
    }

    /// Exact search over the engine, with Model S's simplifications applied to every
    /// position. Outcome ids are round scores; tags are hand keys.
    fn engine_tree(st: &State) -> Tree {
        let mut strats = [Nobody];
        let base = st.players[0].total;
        let mut outcome = |s: &State| s.players[0].total - base;
        let mut tag = |s: &State, seat: usize| hand_key(&s.players[seat]);
        Builder::new(&mut strats, 0, &mut outcome, &mut tag, 5_000_000)
            .with_normalize(|s, fr| {
                return_discarded_numbers(s);
                set_aside_nested_flip_threes(s, fr);
            })
            .build(st, 0)
            .expect("small tree")
    }

    /// Model S agrees with the engine (Freeze, Flip Three and Second Chance included)
    /// for several round utilities, playing optimally and following a fixed rule.
    #[test]
    fn model_s_matches_exact_search_over_the_engine() {
        let (st, deck) = small();
        let tree = engine_tree(&st);
        let mut round = SoloRound::new(deck);
        let utilities: [&dyn Fn(u32) -> f64; 3] =
            [&|x| x as f64, &|x| (x as f64).min(20.0), &|x| if x >= 25 { 1.0 } else { x as f64 / 100.0 }];
        let rule = |key: u32| (key & 0x1fff).count_ones() < 3;
        for u in utilities {
            let leaf: Vec<sim_solver::duel::Vs> =
                (0..=round.max_score).map(|x| sim_solver::duel::Vs { v: u(x), s: 0.0 }).collect();
            for fixed in [false, true] {
                let r: Option<&(dyn Fn(u32) -> bool + Sync)> = if fixed { Some(&rule) } else { None };
                let dp = round.solve(&leaf, r).v;
                let tr = |tag: u32| rule(tag);
                let vals = tree.values(|x| Vs { v: u(x), s: 0.0 }, if fixed { Some(&tr) } else { None });
                let ex = vals[tree.root as usize].v;
                assert!((dp - ex).abs() < 1e-12, "fixed {fixed}: DP {dp} vs engine {ex}");
            }
        }
    }

    /// A fixed rule's exact expected round score (Model S) agrees with simulated real
    /// rounds from a full deck, within the noise (the simplifications are tiny).
    #[test]
    fn model_s_matches_simulation() {
        use sim_engine::{Game, ParamStrategy, StrategySpec};
        let param = ParamStrategy::default();
        let mut round = SoloRound::new(SoloDeck::full());
        let leaf: Vec<sim_solver::duel::Vs> =
            (0..=round.max_score).map(|x| sim_solver::duel::Vs { v: x as f64, s: 0.0 }).collect();
        let rule = |key: u32| {
            let mut s = State::new(Config::new(1));
            s.players[0] = player_of(key, 0);
            StrategySpec::Param(param).hit(&s, 0, &mut Rng::for_game(1, 0))
        };
        let exact = round.solve(&leaf, Some(&rule)).v;
        let mut strats = [StrategySpec::Param(param)];
        let (mut sum, mut sq, n) = (0.0, 0.0, 400_000);
        let mut obs = ();
        for g in 0..n {
            let mut game = Game::new(Config::new(1), Rng::for_game(77, g), &mut strats, &mut obs);
            game.play_round();
            let x = game.st.players[0].round_score() as f64;
            sum += x;
            sq += x * x;
        }
        let mean = sum / n as f64;
        let se = ((sq / n as f64 - mean * mean) / n as f64).sqrt();
        assert!((mean - exact).abs() < 4.0 * se, "simulated {mean} +/- {se}, exact {exact}");
    }
}
