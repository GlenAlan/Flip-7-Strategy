//! Exact endgame search: near the end of the game, decide Hit or Stay by searching the
//! rest of the round exactly ([`sim_engine::exact`]) instead of by rollouts.
//!
//! Every card that can come is enumerated with its exact probability; the other seats
//! play a known field strategy, and you play your later Hit/Stay choices optimally (your
//! targets follow `me`). A round that ends the game is scored exactly (your share of the
//! win). A round that does not is valued by the caller's win-chance function, so the
//! answer is exact when the game must end this round and otherwise as good as that
//! function. When the round has more than `budget` positions the search gives up and
//! the caller falls back (to rollouts).

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use sim_engine::exact::{Builder, Vs};
use sim_engine::{State, StrategySpec};

#[derive(Clone, Debug)]
pub struct ExactEndgame {
    pub field: StrategySpec,
    pub me: StrategySpec,
    /// Most positions searched per decision.
    pub budget: usize,
}

/// Decisions searched exactly, and given up on, since the program started.
pub static SOLVED: AtomicU64 = AtomicU64::new(0);
pub static GAVE_UP: AtomicU64 = AtomicU64::new(0);
/// When set, [`crate::Smart`] also runs its rollouts where the exact search succeeded,
/// counting how often the two choose the same action (`COMPARED`, `AGREED`).
pub static COMPARE: AtomicBool = AtomicBool::new(false);
pub static COMPARED: AtomicU64 = AtomicU64::new(0);
pub static AGREED: AtomicU64 = AtomicU64::new(0);

/// Your share of the win if the game ends with these totals (`None` if it goes on).
pub fn final_share(st: &State, seat: usize) -> Option<f64> {
    let n = st.cfg.n();
    let best = (0..n).map(|i| st.players[i].total).max().unwrap_or(0);
    if best < st.cfg.target {
        return None;
    }
    if st.players[seat].total < best {
        return Some(0.0);
    }
    let ties = (0..n).filter(|&i| st.players[i].total == best).count();
    Some(1.0 / ties as f64)
}

impl ExactEndgame {
    /// Win chance after Hit minus after Stay for `seat` at a choice in `st`, or `None`
    /// if the round is too big. `future(state, seat)` values a round end that does not
    /// finish the game.
    pub fn decide(&self, st: &State, seat: usize, future: &dyn Fn(&State, usize) -> f64) -> Option<f64> {
        let n = st.cfg.n();
        let mut strats: Vec<StrategySpec> = (0..n).map(|i| if i == seat { self.me.clone() } else { self.field.clone() }).collect();
        let mut values: Vec<f64> = Vec::new();
        let mut outcome = |s: &State| {
            values.push(final_share(s, seat).unwrap_or_else(|| future(s, seat)));
            (values.len() - 1) as u32
        };
        let mut tag = |_: &State, _: usize| 0u32;
        let tree = Builder::new(&mut strats, seat, &mut outcome, &mut tag, self.budget).build(st, seat);
        let Some(tree) = tree else {
            GAVE_UP.fetch_add(1, Ordering::Relaxed);
            return None;
        };
        SOLVED.fetch_add(1, Ordering::Relaxed);
        let leaf = |x: u32| Vs { v: values[x as usize], s: 0.0 };
        let vals = tree.values(leaf, None);
        let (hit, stay) = tree.action_values(tree.root, &vals, leaf);
        Some(hit.v - stay.v)
    }
}
