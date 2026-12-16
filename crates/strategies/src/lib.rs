//! Strategies that use more of the game than one round's expected points, and the
//! data they are built from:
//! - [`hazard`]: how often opponents stop you (Freeze, their seven) or make you flip
//!   three between your turns, measured by simulation.
//! - [`winmodel`]: the chance of winning from any pair of scores, measured by simulation.
//! - [`smart`]: a CPU strategy that solves each decision exactly against the actual
//!   remaining deck, with hazards, win probability and solver-scored targets.
//! - [`count`]: card-counting thresholds fitted to the exact solver, for the GPU.
//! - [`library`]: builds every GPU-ready strategy for a player count and caches it.
//! - [`search`]: tunes parametric strategies against a field, and iterates best responses.
//! - [`distil`]: where the card loses to the best strategy, and simple rules fitted to it.
//! - [`intuitive`]: a model of a player who goes by feel.
//! - [`whatif`]: what each option of one decision in one game is worth, by rollouts.

pub mod audit;
pub mod count;
pub mod counting;
pub mod distil;
pub mod endgame;
pub mod hazard;
pub mod intuitive;
pub mod levels;
pub mod meta;
pub mod library;
pub mod published;
pub mod search;
pub mod selfplay;
pub mod smart;
pub mod solo;
pub mod whatif;
pub mod winmodel;

pub use hazard::{HazardMeter, HazardTable};
pub use library::{Choice, Library};
pub use smart::Smart;
pub use winmodel::{WinModel, WinRecorder};

use sim_engine::{Card, Config, Observer, Rng, State, Stats, Strategy, StrategySpec, play_game, run_parallel};
#[cfg(test)]
use std::sync::Arc;
use sim_gpu::GpuSim;

/// Combine observers from parallel runs.
pub trait Merge {
    fn merge(&mut self, other: Self);
}

/// Any strategy: a GPU-compatible spec or a CPU-only solver player.
#[derive(Clone, Debug, PartialEq)]
pub enum AnyStrategy {
    Spec(StrategySpec),
    Smart(Box<Smart>),
    Hybrid(Box<distil::Hybrid>),
    Tree(Box<distil::TreeStrategy>),
    Count(Box<counting::CountCard>),
    Intuitive(intuitive::Intuitive),
    Published(Box<published::Published>),
}

impl AnyStrategy {
    pub fn gpu_spec(&self) -> Option<&StrategySpec> {
        match self {
            AnyStrategy::Spec(s) => Some(s),
            _ => None,
        }
    }

    pub fn label(&self) -> String {
        match self {
            AnyStrategy::Spec(s) => s.label(),
            AnyStrategy::Smart(s) => s.label(),
            AnyStrategy::Hybrid(h) => h.label(),
            AnyStrategy::Tree(t) => t.name.clone(),
            AnyStrategy::Count(c) => c.label(),
            AnyStrategy::Intuitive(i) => i.label(),
            AnyStrategy::Published(p) => p.name.clone(),
        }
    }
}

impl From<StrategySpec> for AnyStrategy {
    fn from(s: StrategySpec) -> Self {
        AnyStrategy::Spec(s)
    }
}

impl From<Smart> for AnyStrategy {
    fn from(s: Smart) -> Self {
        AnyStrategy::Smart(Box::new(s))
    }
}

impl From<distil::Hybrid> for AnyStrategy {
    fn from(h: distil::Hybrid) -> Self {
        AnyStrategy::Hybrid(Box::new(h))
    }
}

impl From<counting::CountCard> for AnyStrategy {
    fn from(c: counting::CountCard) -> Self {
        AnyStrategy::Count(Box::new(c))
    }
}

impl From<intuitive::Intuitive> for AnyStrategy {
    fn from(i: intuitive::Intuitive) -> Self {
        AnyStrategy::Intuitive(i)
    }
}

impl From<distil::TreeStrategy> for AnyStrategy {
    fn from(t: distil::TreeStrategy) -> Self {
        AnyStrategy::Tree(Box::new(t))
    }
}

impl Strategy for AnyStrategy {
    #[inline]
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        match self {
            AnyStrategy::Spec(s) => s.hit(st, seat, rng),
            AnyStrategy::Smart(s) => s.hit(st, seat, rng),
            AnyStrategy::Hybrid(h) => h.hit(st, seat, rng),
            AnyStrategy::Tree(t) => t.hit(st, seat, rng),
            AnyStrategy::Count(c) => c.hit(st, seat, rng),
            AnyStrategy::Intuitive(i) => i.hit(st, seat, rng),
            AnyStrategy::Published(p) => p.hit(st, seat, rng),
        }
    }

    #[inline]
    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        match self {
            AnyStrategy::Spec(s) => s.target(st, seat, card, candidates, rng),
            AnyStrategy::Smart(s) => s.target(st, seat, card, candidates, rng),
            AnyStrategy::Hybrid(h) => h.target(st, seat, card, candidates, rng),
            AnyStrategy::Tree(t) => t.target(st, seat, card, candidates, rng),
            AnyStrategy::Count(c) => c.target(st, seat, card, candidates, rng),
            AnyStrategy::Intuitive(i) => i.target(st, seat, card, candidates, rng),
            AnyStrategy::Published(p) => p.target(st, seat, card, candidates, rng),
        }
    }
}

/// Two observers at once.
#[derive(Clone, Debug, Default)]
pub struct Both<A, B>(pub A, pub B);

impl<A: Observer, B: Observer> Observer for Both<A, B> {
    #[inline]
    fn on(&mut self, st: &State, ev: sim_engine::Event) {
        self.0.on(st, ev);
        self.1.on(st, ev);
    }
}

impl<A: Merge, B: Merge> Merge for Both<A, B> {
    fn merge(&mut self, o: Self) {
        self.0.merge(o.0);
        self.1.merge(o.1);
    }
}

/// Play games `first .. first + count` of run `seed` on every core, each thread with
/// its own observer from `make`, and merge the observers.
pub fn observe<S, O>(cfg: Config, strats: &[S], seed: u32, first: u64, count: u64, make: impl Fn() -> O + Sync) -> O
where
    S: Strategy + Clone + Send + Sync,
    O: Observer + Merge + Send,
{
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(count.max(1) as usize);
    let per = count / threads as u64;
    let extra = count % threads as u64;
    let make = &make;
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        let mut start = first;
        for t in 0..threads {
            let len = per + ((t as u64) < extra) as u64;
            let begin = start;
            start += len;
            handles.push(s.spawn(move || {
                let mut obs = make();
                let mut st = strats.to_vec();
                for g in begin..begin + len {
                    play_game(cfg, seed, g, &mut st, &mut obs);
                }
                obs
            }));
        }
        let mut it = handles.into_iter().map(|h| h.join().expect("simulation thread panicked"));
        let mut total = it.next().expect("at least one thread");
        for o in it {
            total.merge(o);
        }
        total
    })
}

/// Where batches run.
#[derive(Clone, Copy)]
pub enum Runner<'a> {
    Gpu(&'a GpuSim),
    Cpu,
}

impl Runner<'_> {
    /// On the GPU when there is one and every seat is GPU-compatible, else all CPU cores.
    pub fn run(&self, cfg: Config, strats: &[AnyStrategy], seed: u32, first: u64, games: u64) -> Stats {
        if let Runner::Gpu(g) = self
            && let Some(specs) = strats.iter().map(|s| s.gpu_spec().cloned()).collect::<Option<Vec<_>>>()
        {
            return g.run(cfg, &specs, seed, first, games);
        }
        run_parallel(cfg, strats, seed, first, games, 0)
    }

    pub fn is_gpu(&self) -> bool {
        matches!(self, Runner::Gpu(_))
    }
}

/// Share of games won by `seat`; a tie counts half.
/// `seat`'s share of one game's win: 1, a half for a tie (as in [`win_share`]), or 0.
pub fn seat_share(winners: u64, seat: usize) -> f64 {
    if winners >> seat & 1 == 0 {
        0.0
    } else if winners.count_ones() == 1 {
        1.0
    } else {
        0.5
    }
}

pub fn win_share(stats: &Stats, seat: usize) -> f64 {
    let s = &stats.seats[seat];
    (s.wins as f64 + 0.5 * s.ties as f64) / stats.games.max(1) as f64
}

/// Win share of `candidate` averaged over every seat, everyone else playing `field`.
/// The same `seed` gives the same deals, so candidates compared with one seed share
/// their luck (common random numbers) and small differences show up clearly.
pub fn rotated_share(runner: Runner, cfg: Config, candidate: &AnyStrategy, field: &AnyStrategy, seed: u32, games: u64) -> f64 {
    let n = cfg.n();
    let mut total = 0.0;
    for r in 0..n {
        let mut strats = vec![field.clone(); n];
        strats[r] = candidate.clone();
        total += win_share(&runner.run(cfg, &strats, seed, r as u64 * games, games), r);
    }
    total / n as f64
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::{ParamStrategy, Targeting};

    fn field(n: usize) -> Vec<AnyStrategy> {
        vec![StrategySpec::Param(ParamStrategy::default()).into(); n]
    }

    #[test]
    fn hazard_meter_measures_interference() {
        let cfg = Config::new(4);
        let m = observe(cfg, &field(4), 9, 0, 4000, HazardMeter::default);
        let t = m.table(4);
        assert!(t.intervals > 10_000, "{}", t.intervals);
        assert!((0.01..0.3).contains(&t.average.stop), "{:?}", t.average);
        assert!((0.001..0.2).contains(&t.average.flip_three), "{:?}", t.average);
        assert_eq!(t.get(0), sim_solver::Hazards::default());
        // More opponents still in the round, more interference.
        assert!(t.get(3).stop > t.get(1).stop, "{}", t.report());
    }

    #[test]
    fn win_model_is_sensible() {
        let cfg = Config::new(2);
        let rec = observe(cfg, &field(2), 3, 0, 40_000, || WinRecorder::new(cfg.target));
        let m = WinModel::from_recorder(&rec, 2);
        assert!(m.value(150.0, 50.0) > 0.85);
        assert!(m.value(50.0, 150.0) < 0.15);
        assert!((m.value(100.0, 100.0) - 0.5).abs() < 0.08, "{}", m.value(100.0, 100.0));
        assert_eq!(m.value(210.0, 190.0), 1.0);
        assert_eq!(m.value(150.0, 205.0), 0.0);
        assert!(m.value(120.0, 100.0) > m.value(100.0, 100.0));
        for a in (0..200).step_by(5) {
            for b in (0..200).step_by(5) {
                let (a, b) = (a as f64, b as f64);
                assert!(m.value(a + 5.0, b) >= m.value(a, b) && m.value(a, b + 5.0) <= m.value(a, b), "{a} {b}");
            }
        }
    }

    #[test]
    fn count_fit_recovers_a_threshold() {
        let mut s = count::DecisionSampler::default();
        let cell = 3 * sim_engine::strategy::COUNT_S + 10;
        for bin in 0..256 {
            let v = if bin < 50 { &mut s.hits } else { &mut s.stays };
            v[cell * 256 + bin] = 5;
        }
        let (th, agree) = s.fit();
        assert_eq!(th.theta[cell], 50 * 256);
        assert_eq!(agree, 1.0);
        // Thin cells in the same row copy the nearest fitted cell.
        assert_eq!(th.theta[cell + 5], 50 * 256);
    }

    #[test]
    fn smart_players_finish_games_and_beat_random() {
        let cfg = Config::new(3);
        let hz = Arc::new(HazardTable::none(3));
        let smart: AnyStrategy = Smart::new(true, Some(hz), None, true).into();
        let random: AnyStrategy = StrategySpec::Random { hit_chance: 0.5 }.into();
        let stats = run_parallel(cfg, &[smart, random.clone(), random], 1, 0, 2000, 0);
        assert_eq!(stats.games, 2000);
        assert!(win_share(&stats, 0) > 0.6, "{}", win_share(&stats, 0));
    }

    #[test]
    fn library_round_trips_on_disk() {
        use sim_engine::strategy::{COUNT_K, COUNT_S};
        use sim_engine::{CountThresholds, DecisionTable, WinTables};
        let players = 3;
        let lib = Library {
            players,
            optimal: Arc::new(DecisionTable::from_fn(|k| k % 3 == 0)),
            hazards: Arc::new(HazardTable {
                by_active: vec![Default::default(), sim_solver::Hazards { stop: 0.1, flip_three: 0.02 }, Default::default()],
                average: sim_solver::Hazards { stop: 0.07, flip_three: 0.01 },
                intervals: 1234,
            }),
            win_model: Arc::new(WinModel { target: 200, players, cells: 2, p: vec![0.1, 0.2, 0.3, 1.0 / 3.0] }),
            win_tables: Arc::new(WinTables { bucket: 100, na: 1, nb: 2, bits: vec![7; 2 * sim_engine::strategy::TABLE_WORDS] }),
            count: Arc::new(CountThresholds { theta: (0..(COUNT_K * COUNT_S) as u32).collect() }),
            count_agreement: 0.987654321,
            tuned: ParamStrategy { stay_at: [13, 20, 24, 26, 30, 33], targeting: Targeting::RANDOM, ..ParamStrategy::default() },
            tuned_share: 0.2617,
        };
        let root = std::env::temp_dir().join(format!("sim-cache-test-{}", std::process::id()));
        let dir = Library::cache_dir(&root, players);
        lib.save(&dir).unwrap();
        let back = Library::load(&dir, players).unwrap();
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(back.optimal, lib.optimal);
        assert_eq!(back.hazards, lib.hazards);
        assert_eq!(back.win_model, lib.win_model);
        assert_eq!(back.win_tables, lib.win_tables);
        assert_eq!(back.count, lib.count);
        assert_eq!(back.count_agreement, lib.count_agreement);
        assert_eq!(back.tuned, lib.tuned);
        assert_eq!(back.tuned_share, lib.tuned_share);
        assert!(Library::load(&dir, players + 1).is_err());
    }
}
