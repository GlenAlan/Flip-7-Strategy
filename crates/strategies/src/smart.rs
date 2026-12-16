//! A CPU strategy that solves every decision exactly with the fast in-round solver.
//!
//! Each feature can be switched off for comparison:
//! - `counting`: use the actual remaining deck instead of a full deck minus your hand.
//! - `hazards`: account for opponents freezing you, ending the round, or making you
//!   flip three between your turns (measured rates, see [`crate::hazard`]).
//! - `win`: maximise the chance of winning the game instead of expected points
//!   (see [`crate::winmodel`]). Without it the endgame rules apply.
//! - `net`: the same with a learned value network that sees every opponent's total
//!   (see [`crate::selfplay::ValueNet`]); takes the place of `win`.
//! - `smart_targets`: aim Freeze and Flip Three where the solver says they hurt the
//!   most, weighted by how dangerous each opponent is.
//! - `self_flip`: play a Flip Three on yourself when being forced to flip three costs you
//!   less than this many expected points (0 = never; see [`Smart::with_self_flip`]).
//! - `exact_mods`: when the fast solve (modifiers left in the deck counted as blanks)
//!   says stay, check with modifiers tracked exactly. Blank modifiers only understate
//!   hitting, so a "hit" from the fast solve needs no check.
//! - `rollouts`: near the end of the game, decide Hit or Stay by playing the rest of the
//!   game out many times each way, with the other seats playing a known field strategy
//!   (see [`Rollouts`]). The win model only sees totals, and treats the points of
//!   players still in the round as banked; the rollouts see everything.
//! - `exact`: near the end of the game, first try to search the rest of the round
//!   exactly (see [`crate::endgame`]); rollouts (if any) only when it is too big.

use std::fmt;
use std::sync::Arc;

use sim_engine::cards::{FLIP_THREE, FREEZE, MAX_NUMBER, PLUS_FIRST, SECOND_CHANCE, X2, copies_per_deck};
use sim_engine::strategy::{endgame, next_pile, rule_target};
use sim_engine::rng::mix32;
use sim_engine::{Card, Game, Player, Rng, State, Strategy, StrategySpec, Targeting};
use sim_solver::{Decider, LiveHand, MODS, Objective};

use crate::endgame::ExactEndgame;
use crate::hazard::HazardTable;
use crate::selfplay::ValueNet;
use crate::winmodel::WinModel;

/// Endgame rollouts: how the others play, how you play on, at most how many games each
/// way, and when to use them (someone's projected total within `within` of the target).
#[derive(Clone, Debug)]
pub struct Rollouts {
    pub field: StrategySpec,
    pub me: StrategySpec,
    pub games: u32,
    pub within: u32,
}

#[derive(Clone)]
pub struct Smart {
    pub counting: bool,
    /// Without `counting`: remove the cards face up on the table this round from the
    /// full deck (what a player can see without remembering anything).
    pub table_count: bool,
    pub hazards: Option<Arc<HazardTable>>,
    pub win: Option<Arc<WinModel>>,
    pub net: Option<Arc<ValueNet>>,
    pub smart_targets: bool,
    pub self_flip: f64,
    pub exact_mods: bool,
    /// When nobody else is in the round, count the Freezes and Flip Threes left in the deck
    /// as what they are then: cards you must play on yourself. Otherwise they are blanks.
    pub forced_self: bool,
    pub rollouts: Option<Arc<Rollouts>>,
    pub exact: Option<Arc<ExactEndgame>>,
    decider: Decider,
    obj: Objective,
    points: Objective,
}

impl fmt::Debug for Smart {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Smart({})", self.label())
    }
}

impl PartialEq for Smart {
    fn eq(&self, o: &Self) -> bool {
        self.label() == o.label()
    }
}

pub fn live(p: &Player) -> LiveHand {
    LiveHand { numbers: p.numbers, doubles: p.doubles, bonus: p.bonus, second_chance: p.second_chance }
}

impl Smart {
    pub fn new(counting: bool, hazards: Option<Arc<HazardTable>>, win: Option<Arc<WinModel>>, smart_targets: bool) -> Self {
        Smart {
            counting,
            table_count: false,
            hazards,
            win,
            net: None,
            smart_targets,
            self_flip: 0.0,
            exact_mods: false,
            forced_self: false,
            rollouts: None,
            exact: None,
            decider: Decider::new(),
            obj: Objective::points(),
            points: Objective::points(),
        }
    }

    /// Count only the cards face up on the table this round (see [`Smart::table_count`]).
    pub fn with_table_count(mut self) -> Self {
        self.table_count = true;
        self
    }

    /// Play a Flip Three on yourself when a forced Flip Three costs you less than `cost`
    /// expected points (exact solver, your deck view, no hazards).
    pub fn with_self_flip(mut self, cost: f64) -> Self {
        self.self_flip = cost;
        self
    }

    /// Search the rest of the round exactly near the end of the game (see
    /// [`crate::endgame`]), within 50 points of the target unless rollouts say otherwise.
    pub fn with_exact_endgame(mut self, e: ExactEndgame) -> Self {
        self.exact = Some(Arc::new(e));
        self
    }

    /// Win chance at a round end that does not finish the game: the network, else the
    /// win table, else a fair share.
    fn future_value(&self, st: &State, seat: usize) -> f64 {
        let n = st.cfg.n();
        let mine = st.players[seat].total as f64;
        if let Some(net) = &self.net {
            let opps: Vec<f64> = (0..n).filter(|&i| i != seat).map(|i| st.players[i].total as f64).collect();
            net.value(mine, &opps)
        } else if let Some(w) = &self.win {
            let best = (0..n).filter(|&i| i != seat).map(|i| st.players[i].total).max().unwrap_or(0);
            w.value(mine, best as f64)
        } else {
            1.0 / n as f64
        }
    }

    /// Value outcomes with a learned network instead of the win table.
    pub fn with_net(mut self, net: Arc<ValueNet>) -> Self {
        self.net = Some(net);
        self
    }

    /// Track modifiers left in the deck exactly when the fast solve says stay.
    pub fn with_exact_mods(mut self) -> Self {
        self.exact_mods = true;
        self
    }

    /// See [`Smart::forced_self`].
    pub fn with_forced_self(mut self) -> Self {
        self.forced_self = true;
        self
    }

    /// Decide endgame Hit/Stay choices by rollouts (see [`Rollouts`]).
    pub fn with_rollouts(mut self, r: Rollouts) -> Self {
        self.rollouts = Some(Arc::new(r));
        self
    }

    pub fn label(&self) -> String {
        let mut parts = vec![if self.net.is_some() {
            "value net"
        } else if self.win.is_some() {
            "win chance"
        } else {
            "points"
        }];
        if self.counting {
            parts.push("counting");
        } else if self.table_count {
            parts.push("table count");
        }
        if self.hazards.is_some() {
            parts.push("hazards");
        }
        if self.smart_targets {
            parts.push("solver targets");
        }
        let flip = format!("self flip3 < {}", self.self_flip);
        if self.self_flip > 0.0 {
            parts.push(&flip);
        }
        if self.exact_mods {
            parts.push("exact modifiers");
        }
        if self.forced_self {
            parts.push("forced actions on yourself");
        }
        let roll = self.rollouts.as_ref().map(|r| format!("endgame rollouts x{} within {}", r.games, r.within));
        if let Some(r) = &roll {
            parts.push(r);
        }
        let ex = self.exact.as_ref().map(|e| format!("exact endgame up to {} positions", e.budget));
        if let Some(e) = &ex {
            parts.push(e);
        }
        format!("Smart ({})", parts.join(", "))
    }

    /// (copies of each number left, Second Chances left) in the deck as this player
    /// models it.
    fn deck_view(&self, st: &State, p: &Player) -> ([u8; 13], u32) {
        let mut left = [0u8; 13];
        if self.counting {
            let pile = next_pile(st);
            left.copy_from_slice(&pile[..=MAX_NUMBER as usize]);
            (left, pile[SECOND_CHANCE as usize] as u32)
        } else if self.table_count {
            let d = st.cfg.decks;
            for (n, c) in left.iter_mut().enumerate() {
                *c = (copies_per_deck(n as Card) * d).saturating_sub(st.table[n]);
            }
            let sc = copies_per_deck(SECOND_CHANCE) * d;
            (left, sc.saturating_sub(st.table[SECOND_CHANCE as usize]) as u32)
        } else {
            let d = st.cfg.decks;
            for (n, c) in left.iter_mut().enumerate() {
                *c = copies_per_deck(n as Card) * d - (p.numbers >> n & 1) as u8;
            }
            (left, copies_per_deck(SECOND_CHANCE) as u32 * d as u32 - p.second_chance as u32)
        }
    }

    /// Copies of each modifier (+2 .. +10, x2) left in the deck as this player models it.
    fn mods_view(&self, st: &State, p: &Player) -> [u8; MODS] {
        let mut left = [0u8; MODS];
        if self.counting {
            let pile = next_pile(st);
            left.copy_from_slice(&pile[PLUS_FIRST as usize..=X2 as usize]);
        } else if self.table_count {
            for (i, c) in left.iter_mut().enumerate() {
                *c = (copies_per_deck(PLUS_FIRST + i as Card) * st.cfg.decks).saturating_sub(st.table[PLUS_FIRST as usize + i]);
            }
        } else {
            for (i, c) in left.iter_mut().enumerate() {
                *c = (copies_per_deck(PLUS_FIRST + i as Card) * st.cfg.decks).saturating_sub(p.mods >> i & 1);
            }
        }
        left
    }

    /// Freezes and Flip Threes left in the deck as this player models it.
    fn actions_view(&self, st: &State) -> (f64, f64) {
        let left = |c: Card| {
            let full = copies_per_deck(c) * st.cfg.decks;
            if self.counting {
                next_pile(st)[c as usize] as f64
            } else if self.table_count {
                full.saturating_sub(st.table[c as usize]) as f64
            } else {
                full as f64
            }
        };
        (left(FREEZE), left(FLIP_THREE))
    }

    /// Win share after hitting minus after staying, by playing the game out each way
    /// from the same random streams, in batches until one choice is clearly better
    /// (3 standard errors of the paired differences) or `r.games` pairs are played. The
    /// streams come from the state, not the game's own random numbers, so using
    /// rollouts does not change the deals.
    fn rollout(st: &State, seat: usize, r: &Rollouts) -> f64 {
        const BATCH: u32 = 250;
        let n = st.cfg.n();
        let mut strats: Vec<StrategySpec> = (0..n).map(|i| if i == seat { r.me.clone() } else { r.field.clone() }).collect();
        let mut key = mix32(st.round ^ (seat as u32) << 16 ^ st.deck_len << 24);
        for p in st.seats() {
            key = mix32(key ^ p.total ^ (p.numbers as u32) << 10 ^ (p.mods as u32) << 23 ^ (p.status as u32) << 30);
        }
        let (mut sum, mut sq, mut k) = (0.0, 0.0, 0u32);
        while k < r.games {
            for _ in 0..BATCH.min(r.games - k) {
                let rng = Rng::for_game(key, k as u64);
                let hit = Game::resume_from(st.clone(), rng, &mut strats, &mut ()).play_from(seat, Some(true));
                let stay = Game::resume_from(st.clone(), rng, &mut strats, &mut ()).play_from(seat, Some(false));
                let d = crate::seat_share(hit.winners, seat) - crate::seat_share(stay.winners, seat);
                sum += d;
                sq += d * d;
                k += 1;
            }
            // Stop once one choice is clearly better, or if every pair so far came out the
            // same way (then the choice hardly matters, or clearly does).
            let mean = sum / k as f64;
            let var = (sq / k as f64 - mean * mean).max(0.0);
            if var == 0.0 || mean.abs() > 3.0 * (var / k as f64).sqrt() {
                break;
            }
        }
        sum / k as f64
    }

    fn active_opponents(st: &State, seat: usize) -> usize {
        (st.active_mask() & !(1u64 << seat)).count_ones() as usize
    }
}

impl Smart {
    /// Hit or Stay, and by how much: the value of hitting minus the value of staying, in
    /// the units of the objective (win chance with a win model or rollouts, else points).
    /// Infinite when the choice is forced (no numbers held), NaN when a fixed rule decided.
    pub fn decide(&mut self, st: &State, seat: usize) -> (bool, f64) {
        let p = &st.players[seat];
        if p.number_count() == 0 {
            return (true, f64::INFINITY); // cannot bust
        }
        let within = self.rollouts.as_ref().map(|r| r.within).or(self.exact.as_ref().map(|_| 50));
        if let Some(w) = within {
            let near = (0..st.cfg.n()).map(|i| st.projected(i)).max().unwrap_or(0) + w >= st.cfg.target;
            if near {
                if let Some(e) = &self.exact
                    && let Some(d) = e.decide(st, seat, &|s: &State, i: usize| self.future_value(s, i))
                {
                    use std::sync::atomic::Ordering::Relaxed;
                    if let Some(r) = &self.rollouts
                        && crate::endgame::COMPARE.load(Relaxed)
                    {
                        let roll = Self::rollout(st, seat, r) > 0.0;
                        crate::endgame::COMPARED.fetch_add(1, Relaxed);
                        if roll == (d > 0.0) {
                            crate::endgame::AGREED.fetch_add(1, Relaxed);
                        }
                    }
                    return (d > 0.0, d);
                }
                if let Some(r) = &self.rollouts {
                    let d = Self::rollout(st, seat, r);
                    return (d > 0.0, d);
                }
            }
        }
        if let Some(net) = &self.net {
            let opps: Vec<f64> = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.projected(i) as f64).collect();
            net.utility_into(p.total, &opps, &mut self.obj.utility);
        } else if let Some(w) = &self.win {
            let best_other = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.projected(i)).max().unwrap_or(0);
            w.utility_into(p.total, best_other, &mut self.obj.utility);
        } else if let Some(h) = endgame(st, seat, true, true, 0) {
            return (h, f64::NAN);
        }
        self.obj.hazards = self.hazards.as_ref().map(|h| h.get(Self::active_opponents(st, seat))).unwrap_or_default();
        let (left, sc) = self.deck_view(st, p);
        if self.forced_self && Self::active_opponents(st, seat) == 0 {
            // `e.hit` averages over the cards that are not blanks. A Freeze banks what you
            // have, and a Flip Three makes you flip three. Later draws still take them as
            // blanks, so this overstates hitting very slightly.
            let mods = self.mods_view(st, p);
            let e = self.decider.evaluate_with_mods(live(p), &left, &mods, sc, &self.obj);
            let (freezes, flips) = self.actions_view(st);
            let others = left.iter().chain(&mods).map(|&c| c as f64).sum::<f64>() + sc as f64;
            let all = others + freezes + flips;
            let d = if all > 0.0 { (others * (e.hit - e.stay) + flips * (e.flip_three - e.stay)) / all } else { 0.0 };
            return (d > 0.0, d);
        }
        let e = self.decider.evaluate(live(p), &left, sc, &self.obj);
        if e.hit > e.stay || !self.exact_mods {
            return (e.hit > e.stay, e.hit - e.stay);
        }
        let mods = self.mods_view(st, p);
        if mods == [0; MODS] {
            return (false, e.hit - e.stay);
        }
        let e = self.decider.evaluate_with_mods(live(p), &left, &mods, sc, &self.obj);
        (e.hit > e.stay, e.hit - e.stay)
    }
}

impl Strategy for Smart {
    fn hit(&mut self, st: &State, seat: usize, _rng: &mut Rng) -> bool {
        self.decide(st, seat).0
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, _rng: &mut Rng) -> usize {
        if card == FLIP_THREE && self.self_flip > 0.0 && candidates >> seat & 1 == 1 {
            let p = &st.players[seat];
            let (left, sc) = self.deck_view(st, p);
            let e = self.decider.evaluate(live(p), &left, sc, &Objective::points());
            if e.best() - e.flip_three < self.self_flip {
                return seat;
            }
        }
        if !self.smart_targets || card == SECOND_CHANCE {
            return rule_target(st, seat, Targeting::SENSIBLE.rule_for(card), candidates);
        }
        let me = st.projected(seat);
        let mut best = (f64::NEG_INFINITY, seat);
        for j in 0..st.cfg.n() {
            if candidates >> j & 1 == 0 {
                continue;
            }
            let pj = &st.players[j];
            let (left, sc) = self.deck_view(st, pj);
            self.points.hazards = self.hazards.as_ref().map(|h| h.get(Self::active_opponents(st, j))).unwrap_or_default();
            let e = self.decider.evaluate(live(pj), &left, sc, &self.points);
            let after = if card == FREEZE { e.stay } else { e.flip_three };
            // Points the card costs them (or, on yourself, gains you), weighted by how
            // far ahead of you they are.
            let score = if j == seat {
                after - e.best()
            } else {
                (1.0 + st.projected(j).saturating_sub(me) as f64 / 50.0) * (e.best() - after)
            };
            if score > best.0 {
                best = (score, j);
            }
        }
        best.1
    }
}

#[cfg(test)]
mod tests {
    use sim_engine::strategy::SELF_FLIP_BELOW;
    use sim_engine::{Config, State, Status};
    use sim_solver::{Decider, LiveHand, Objective};

    use super::Smart;

    /// Alone in the round, a Flip Three you draw goes on yourself, so hitting is worth less.
    /// With someone else to aim at, the option changes nothing.
    #[test]
    fn forced_actions_count_only_when_alone() {
        let mut st = State::new(Config::new(2));
        // 1, 11 and 12: the plain solver stays, so both count the modifiers exactly.
        st.players[0].numbers = 1 << 1 | 1 << 11 | 1 << 12;
        st.players[0].front = 3;
        st.players[1].numbers = 1 << 4;
        st.players[1].front = 1;
        let mut blank = Smart::new(false, None, None, false).with_exact_mods();
        let mut forced = blank.clone().with_forced_self();
        assert_eq!(blank.decide(&st, 0), forced.decide(&st, 0));
        st.players[1].status = Status::Stayed;
        let (b, f) = (blank.decide(&st, 0).1, forced.decide(&st, 0).1);
        assert!(f < b && b < 0.0, "{f} {b}");
    }

    /// Levels 2-6 of the engine's self Flip Three table are the plain hands (rest of a
    /// fresh deck to come) where a forced Flip Three costs less than 0.05, 0.25, 0.5, 1
    /// and 2 expected points on average, by number of cards held and sum.
    #[test]
    fn self_flip_table_matches_the_solver() {
        let mut d = Decider::new();
        let obj = Objective::points();
        let mut cost = vec![vec![(0.0f64, 0u32); 79]; 7];
        for numbers in 0u16..1 << 13 {
            let k = numbers.count_ones() as usize;
            if k > 6 {
                continue;
            }
            let mut left = [0u8; 13];
            for (v, l) in left.iter_mut().enumerate() {
                *l = (v.max(1) - (numbers >> v & 1) as usize) as u8;
            }
            let e = d.evaluate(LiveHand { numbers, doubles: 0, bonus: 0, second_chance: false }, &left, 3, &obj);
            let s: usize = (0..13).filter(|v| numbers >> v & 1 == 1).sum();
            cost[k][s].0 += e.best() - e.flip_three;
            cost[k][s].1 += 1;
        }
        for (level, limit) in [(2, 0.05), (3, 0.25), (4, 0.5), (5, 1.0), (6, 2.0)] {
            for (k, by_sum) in cost.iter().enumerate() {
                // First sum whose average cost reaches the limit (or one past the largest
                // possible sum, if none does).
                let top = by_sum.iter().rposition(|&(_, n)| n > 0).unwrap() + 1;
                let below = by_sum.iter().position(|&(c, n)| n > 0 && c / n as f64 >= limit).unwrap_or(top);
                assert_eq!(SELF_FLIP_BELOW[level][k] as usize, below, "level {level}, {k} numbers");
            }
        }
    }
}
