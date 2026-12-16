//! Fast, dependency-free rules engine for a press-your-luck card game:
//! draw number cards 0-12, bust on a duplicate, score seven unique numbers for a bonus.
//! See `docs/rules.md` for the rules this implements.

pub mod cards;
pub mod exact;
pub mod game;
pub mod rng;
pub mod stats;
pub mod strategy;

#[cfg(test)]
mod tests;

pub use cards::Card;
pub use game::{Config, Event, Frame, Game, MAX_PLAYERS, Observer, Outcome, Player, State, Status, Step, play_game, variant};
pub use rng::Rng;
pub use stats::{SeatStats, Stats, run_batch, run_parallel};
pub use strategy::{
    CountThresholds, DecisionTable, ParamStrategy, Strategy, StrategySpec, TargetRule, Targeting, WinTables, hand_key,
};
