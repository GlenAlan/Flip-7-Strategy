//! A model of a player who goes by feel, with no rules and no counting.
//!
//! Before each card they weigh what one more card could add against what a bust would
//! lose, from a rough idea of the whole deck, and stop when it stops feeling worth it.
//! Three numbers describe them:
//! - `loss`: how much worse losing a point feels than winning one feels good. 1 = the same
//!   (then this is look-ahead by one card, close to the points-optimal play of a round).
//!   Experiments with gambles put it at about 2 on average (Brown, Imai, Vieider and
//!   Camerer, J. Econ. Lit. 62, 2024); in blackjack, four mistakes in five are too passive
//!   (Carlin and Robinson, Judgm. Decis. Mak. 4, 2009), which here is a weight just over 1.
//!   Anything above 1 stops too soon.
//! - `noise`: how consistent they are. Where one more card is worth `noise` points more
//!   than stopping, by their own feeling, they hit 73% of the time; 0 = always the same.
//! - `stray`: how often a Freeze, Flip Three or spare Second Chance goes to someone
//!   picked at random (a grudge, a friend, not looking) and not to the natural target.
//!
//! They do see the obvious: hit with no numbers or with a Second Chance, stay when banking
//! now wins the game, keep going when a player who has finished the round has passed the
//! target and is ahead. The model is built from assumptions, not fitted to data on this
//! game.

use sim_engine::cards::{FREEZE, FLIP_THREE, MAX_NUMBER, NUM_TYPES, PLUS_FIRST, PLUS_LAST, SECOND_CHANCE, SEVEN_BONUS, X2, copies_per_deck, plus_value};
use sim_engine::strategy::{endgame, nth_set_bit, rule_target};
use sim_engine::{Card, Player, Rng, State, Strategy, TargetRule};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Intuitive {
    pub loss: f32,
    pub noise: f32,
    pub stray: f32,
    /// How much bolder they get when behind: losses weigh `swing` less (as a share) for
    /// every 100 points between them and the leading opponent, and more when ahead.
    pub swing: f32,
}

impl Intuitive {
    /// Losses weigh 1.5 times as much as gains, a point of noise, and one card in five
    /// aimed at random.
    pub const TYPICAL: Intuitive = Intuitive { loss: 1.5, noise: 1.0, stray: 0.2, swing: 0.0 };
    pub const CAUTIOUS: Intuitive = Intuitive { loss: 2.0, ..Intuitive::TYPICAL };
    pub const EVEN: Intuitive = Intuitive { loss: 1.0, ..Intuitive::TYPICAL };
    /// Would rather score big now and then than little and often. About the boldest that
    /// pays: wins most at this weight, and less again below it (`sim levels --part bold`).
    pub const DARING: Intuitive = Intuitive { loss: 0.6, ..Intuitive::TYPICAL };

    pub fn label(&self) -> String {
        let swing = if self.swing == 0.0 { String::new() } else { format!(", swing {}", self.swing) };
        format!("intuition (loss x{}, noise {}, stray {}{swing})", self.loss, self.noise, self.stray)
    }

    /// What the next card could add, and what it could lose, on average per card that can
    /// matter (numbers, modifiers and Second Chances of a full deck, less your own).
    pub fn weigh(p: &Player, decks: u8) -> (f64, f64) {
        let mult = (1u32 << p.doubles) as f64;
        let seventh = if p.number_count() == 6 { SEVEN_BONUS as f64 } else { 0.0 };
        let (mut gain, mut danger, mut cards) = (0.0, 0.0, 0.0);
        for c in 0..NUM_TYPES as Card {
            if c == FREEZE || c == FLIP_THREE {
                continue;
            }
            let copies = (copies_per_deck(c) * decks) as f64;
            let (own, adds) = match c {
                0..=MAX_NUMBER => {
                    if p.numbers >> c & 1 == 1 {
                        danger += copies - 1.0;
                        (1.0, 0.0)
                    } else {
                        (0.0, c as f64 * mult + seventh)
                    }
                }
                PLUS_FIRST..=PLUS_LAST => ((p.mods >> (c - PLUS_FIRST) & 1) as f64, plus_value(c) as f64),
                X2 => (p.doubles as f64, p.number_sum() as f64 * mult),
                SECOND_CHANCE => (p.second_chance as u8 as f64, 0.0),
                _ => unreachable!(),
            };
            let left = (copies - own).max(0.0);
            cards += left;
            gain += left * adds;
        }
        let cards = f64::max(cards, 1.0);
        (gain / cards, danger * p.round_score() as f64 / cards)
    }

    /// How much better one more card feels than stopping, in points.
    pub fn urge(&self, st: &State, seat: usize) -> f64 {
        let p = &st.players[seat];
        let (gain, lose) = Intuitive::weigh(p, st.cfg.decks);
        let mut weight = self.loss as f64;
        if self.swing != 0.0 {
            let best = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.projected(i)).max().unwrap_or(0);
            let gap = best as f64 - p.total as f64;
            weight *= (1.0 - self.swing as f64 * gap / 100.0).clamp(0.25, 2.0);
        }
        gain - weight * lose
    }
}

impl Strategy for Intuitive {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        if let Some(h) = endgame(st, seat, true, true, 0) {
            return h;
        }
        let p = &st.players[seat];
        if p.second_chance || p.number_count() == 0 {
            return true;
        }
        let urge = self.urge(st, seat);
        if self.noise <= 0.0 {
            return urge > 0.0;
        }
        let chance = 1.0 / (1.0 + (-urge / self.noise as f64).exp());
        (rng.next_u32() as f64) < chance * (1u64 << 32) as f64
    }

    /// Freeze and Flip Three on the leading opponent, a spare Second Chance to the one
    /// furthest behind, or (`stray`) anyone else at random.
    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let others = candidates & !(1u64 << seat);
        if others == 0 {
            return seat;
        }
        if self.stray > 0.0 && (rng.next_u32() as f64) < self.stray as f64 * (1u64 << 32) as f64 {
            return nth_set_bit(others, rng.below(others.count_ones()));
        }
        let rule = if card == FREEZE || card == FLIP_THREE { TargetRule::Leader } else { TargetRule::Trailing };
        rule_target(st, seat, rule, others)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::Config;

    fn holding(numbers: &[u8]) -> State {
        let mut st = State::new(Config::new(4));
        st.start_round();
        let p = &mut st.players[0];
        p.numbers = numbers.iter().fold(0, |m, &n| m | 1 << n);
        p.front = numbers.len() as u8;
        st
    }

    /// With losses and gains weighed the same and no modifiers in the deck or in hand, the
    /// model is one-card look-ahead: hit when s(s - k) < what a safe card adds.
    #[test]
    fn weighs_the_next_card() {
        let st = holding(&[12, 10, 3]);
        let (gain, lose) = Intuitive::weigh(&st.players[0], 1);
        // 94 cards less 6 Freeze and Flip Three cards and the three held.
        let cards = 85.0;
        let numbers = 650.0 - 144.0 - 100.0 - 9.0;
        let mods = (2 + 4 + 6 + 8 + 10) as f64 + 25.0;
        assert!((gain - (numbers + mods) / cards).abs() < 1e-9, "{gain}");
        assert!((lose - (11.0 + 9.0 + 2.0) * 25.0 / cards).abs() < 1e-9, "{lose}");
    }

    /// The more a loss hurts, the sooner they stop; the typical one stops around 20.
    #[test]
    fn stops_sooner_when_losses_hurt() {
        let hits = |loss: f32, hand: &[u8]| Intuitive { loss, noise: 0.0, stray: 0.0, swing: 0.0 }.hit(&holding(hand), 0, &mut Rng::for_game(1, 1));
        assert!(hits(1.0, &[10, 8, 5]) && !hits(1.0, &[12, 11, 6]));
        assert!(hits(1.5, &[9, 6, 3]) && !hits(1.5, &[10, 8, 5]));
        assert!(!hits(2.25, &[9, 7, 4]));
        assert!(hits(2.25, &[8, 5]));
    }

    #[test]
    fn noise_is_even_where_it_feels_the_same() {
        let st = holding(&[10, 8, 5]);
        let mut rng = Rng::for_game(3, 3);
        let mut p = Intuitive::TYPICAL;
        let urge = p.urge(&st, 0);
        let expected = 1.0 / (1.0 + (-urge).exp());
        let hits = (0..20_000).filter(|_| p.hit(&st, 0, &mut rng)).count() as f64 / 20_000.0;
        assert!((hits - expected).abs() < 0.015, "{hits} {expected}");
    }
}
