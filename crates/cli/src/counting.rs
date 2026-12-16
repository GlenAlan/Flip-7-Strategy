//! What remembering the deck is worth, and how much of it a simple count captures.
//!
//! sim counting [--players 4] [--cpu-games 50000 (0 = skip exact play)] [--games 2000000] [--seed 41]
//!               [--part all|variants|e3] [--base card|final]
//!
//! 1. Exact play with three levels of information, on the same deals: the solver
//!    strategy (win chance, hazards, solver targets, exact modifiers; no rollouts) with
//!    a full deck, with only the cards face up this round removed, and with the actual
//!    pile (perfect memory). Also how often perfect memory changes a Hit/Stay decision,
//!    by how much of the pile is left.
//! 2. Counts a person can keep, on top of the strategy card: the stay point moves by a
//!    number of points per percentage point of estimated bust chance (see
//!    `sim_strategies::counting`), with the table only or with perfect memory.
//! 3. For reference, the GPU strategies: the optimal table and the counting thresholds
//!    fitted to the exact counting solver.
//!
//! `--part variants` instead compares other kinds of count on the card (one weighted
//! running total, as in blackjack, and counts of groups of numbers) with the counts of
//! single numbers, and measures the counts on top of the card with rule E3. `--part e3`
//! runs only the last (with two players, on the card's two-player line). `--base final`
//! measures every count on top of the paper's heuristic
//! (`sim_strategies::levels::intermediate`) instead.

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use sim_engine::cards::{FLIP_THREE, FREEZE, full_deck};
use sim_engine::strategy::next_pile;
use sim_engine::{Card, Config, Rng, State, Strategy, StrategySpec, run_parallel};
use sim_strategies::counting::{CountCard, HI_LO, Memory, POINTS};
use sim_strategies::levels::intermediate;
use sim_strategies::{AnyStrategy, Choice, Runner, Smart, rotated_share, win_share};

use crate::solved::{card_for, four_player_card};
use crate::{library, open_gpu, opt, runner, share_row};

const BINS: usize = 5;

/// Plays perfect-memory exact play and records how often full-deck exact play would
/// have chosen differently, by the share of the drawable pile left.
#[derive(Clone)]
struct Diff {
    perfect: Smart,
    full: Smart,
    /// Per bin: decisions, changed decisions.
    counts: Arc<[AtomicU64; 2 * BINS]>,
}

impl Strategy for Diff {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let p = &st.players[seat];
        if p.number_count() == 0 {
            return true;
        }
        let (a, ma) = self.perfect.decide(st, seat);
        let (b, _) = self.full.decide(st, seat);
        if !ma.is_nan() {
            let pile = next_pile(st);
            let left: u32 = pile.iter().enumerate().filter(|&(t, _)| t != FREEZE as usize && t != FLIP_THREE as usize).map(|(_, &c)| c as u32).sum();
            let full: u32 = full_deck(st.cfg.decks).iter().enumerate().filter(|&(t, _)| t != FREEZE as usize && t != FLIP_THREE as usize).map(|(_, &c)| c as u32).sum();
            let bin = ((left as f64 / full as f64 * BINS as f64) as usize).min(BINS - 1);
            self.counts[2 * bin].fetch_add(1, Ordering::Relaxed);
            if a != b {
                self.counts[2 * bin + 1].fetch_add(1, Ordering::Relaxed);
            }
        }
        let _ = rng;
        a
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.perfect.target(st, seat, card, candidates, rng)
    }
}

#[derive(Clone)]
enum Seat {
    Any(AnyStrategy),
    Diff(Box<Diff>),
}

impl Strategy for Seat {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        match self {
            Seat::Any(s) => s.hit(st, seat, rng),
            Seat::Diff(d) => d.hit(st, seat, rng),
        }
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        match self {
            Seat::Any(s) => s.target(st, seat, card, candidates, rng),
            Seat::Diff(d) => d.target(st, seat, card, candidates, rng),
        }
    }
}

/// Sizes of correction tried by `sweep`, in points of stay point per percentage point.
const PPS: [f32; 4] = [0.25, 0.5, 0.75, 1.0];

/// Sweeps the size of the correction for each count on top of `base`, then re-measures
/// the best of each on fresh deals, paired with `base` itself.
fn sweep(cfg: Config, field: &AnyStrategy, base: sim_engine::ParamStrategy, base_name: &str, counts: &[(&str, Memory)], seed: u32, games: u64) {
    let n = cfg.n();
    let t = Instant::now();
    let b = rotated_share(Runner::Cpu, cfg, &StrategySpec::Param(base).into(), field, seed, games);
    share_row(&format!("{base_name} (no count)"), b, games * n as u64, n, "");
    let mut best = Vec::new();
    for &(mname, memory) in counts {
        let mut top = (0.0f32, f64::MIN);
        for pp in PPS {
            let s: AnyStrategy = CountCard::new(base, memory, pp).into();
            let share = rotated_share(Runner::Cpu, cfg, &s, field, seed, games);
            share_row(&format!("  + {mname}, {pp} points per %"), share, games * n as u64, n, "");
            if share > top.1 {
                top = (pp, share);
            }
        }
        best.push((mname, memory, top.0));
    }
    let fresh = seed ^ 0x3c3c;
    let b_fresh = rotated_share(Runner::Cpu, cfg, &StrategySpec::Param(base).into(), field, fresh, 2 * games);
    println!("  On fresh deals ({} games per seat): {base_name} {:.2}%", 2 * games, b_fresh * 100.0);
    for (mname, memory, pp) in best {
        let s: AnyStrategy = CountCard::new(base, memory, pp).into();
        let share = rotated_share(Runner::Cpu, cfg, &s, field, fresh, 2 * games);
        println!("    {mname} ({pp} per %): {:.2}%, {:+.2} points", share * 100.0, (share - b_fresh) * 100.0);
    }
    println!("  ({:.0?})", t.elapsed());
}

/// What the counts are measured on top of: `--base final` is the paper's heuristic,
/// otherwise the given earlier form of the card.
fn base_of(o: &HashMap<String, String>, n: usize, card: sim_engine::ParamStrategy, name: &'static str) -> (sim_engine::ParamStrategy, &'static str) {
    if o.get("base").is_some_and(|b| b == "final") { (intermediate(n), "The heuristic") } else { (card, name) }
}

/// Other kinds of count, and the counts on top of the card with E3.
fn variants(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 2_000_000u64);
    let seed = opt(o, "seed", 41u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let field = lib.baseline();
    println!("\nOther counts, {n} players, one seat against {} x the optimal table (CPU, {games} games per seat,", n - 1);
    println!("same deals for every row; the best size of correction re-measured on fresh deals).");
    let only_e3 = o.get("part").map(String::as_str) == Some("e3");
    if !only_e3 {
        let (base, name) = base_of(o, n, four_player_card(), "The card");
        println!("\nOther kinds of count:");
        sweep(
            cfg,
            &field,
            base,
            name,
            &[
                ("one count of 9-12 (high-card count)", Memory::High),
                ("one weighted total, face values", Memory::Tilt(&POINTS)),
                ("one weighted total, hi-lo (+1 for 10-12, -1 for 0-6)", Memory::Tilt(&HI_LO)),
                ("two counts, 9-10 and 11-12", Memory::Groups(&[(9, 10), (11, 12)])),
                ("three counts, 7-8, 9-10 and 11-12", Memory::Groups(&[(7, 8), (9, 10), (11, 12)])),
                ("three counts, 10, 11 and 12", Memory::Track(10)),
            ],
            seed,
            games,
        );
    }
    let (base, name) = base_of(o, n, card_for(n, 20), if n == 2 { "The card + E3 (two-player line)" } else { "The card + E3" });
    println!("\nCounts of single numbers:");
    sweep(
        cfg,
        &field,
        base,
        name,
        &[
            ("table count", Memory::Table),
            ("12 count", Memory::Track(12)),
            ("10-12 count", Memory::Track(10)),
            ("8-12 count", Memory::Track(8)),
            ("full count", Memory::Full),
        ],
        seed,
        games,
    );
}

pub fn counting(o: &HashMap<String, String>) {
    if matches!(o.get("part").map(String::as_str), Some("variants" | "e3")) {
        return variants(o);
    }
    let n = opt(o, "players", 4usize);
    let cpu_games = opt(o, "cpu-games", 50_000u64);
    let games = opt(o, "games", 2_000_000u64);
    let seed = opt(o, "seed", 41u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let field = lib.baseline();
    let fair = 1.0 / n as f64;
    println!("\nValue of remembering the deck, {n} players, one seat against {} x the optimal table.", n - 1);

    // 3. GPU reference first (fast).
    println!("\nGPU strategies ({games} games per seat):");
    let opt_share = rotated_share(run, cfg, &field, &field, seed, games);
    share_row("Optimal table (full deck)", opt_share, games * n as u64, n, "");
    let cnt = rotated_share(run, cfg, &lib.strategy(Choice::Counting, 0.5), &field, seed, games);
    share_row("Counting thresholds (perfect memory, fitted)", cnt, games * n as u64, n, "");

    // 2. Counts on top of the card (CPU, same deals for every row).
    let (card, card_name) = base_of(o, n, four_player_card(), "The card");
    println!("\n{card_name} with a count (CPU, {games} games per seat, same deals for every row):");
    let base = rotated_share(Runner::Cpu, cfg, &StrategySpec::Param(card).into(), &field, seed, games);
    share_row(&format!("{card_name} (no count)"), base, games * n as u64, n, "");
    let mut best: HashMap<&str, (f32, f64)> = HashMap::new();
    for (mname, memory) in [("table", Memory::Table), ("high-card", Memory::High), ("12", Memory::Track(12)), ("11-12", Memory::Track(11)), ("10-12", Memory::Track(10)), ("8-12", Memory::Track(8)), ("full", Memory::Full)] {
        for pp in [0.25f32, 0.5, 0.75, 1.0, 1.5, 2.0] {
            let s: AnyStrategy = CountCard::new(card, memory, pp).into();
            let share = rotated_share(Runner::Cpu, cfg, &s, &field, seed, games);
            share_row(&format!("  + {mname} count, {pp} points per % of bust chance"), share, games * n as u64, n, "");
            if best.get(mname).is_none_or(|&(_, b)| share > b) {
                best.insert(mname, (pp, share));
            }
        }
    }
    // Re-measure the best of each on fresh deals, paired with the card.
    let fresh = seed ^ 0x3c3c;
    let card_fresh = rotated_share(Runner::Cpu, cfg, &StrategySpec::Param(card).into(), &field, fresh, 2 * games);
    println!("  On fresh deals ({} games per seat): {card_name} {:.2}%", 2 * games, card_fresh * 100.0);
    for (mname, memory) in [("table", Memory::Table), ("high-card", Memory::High), ("12", Memory::Track(12)), ("11-12", Memory::Track(11)), ("10-12", Memory::Track(10)), ("8-12", Memory::Track(8)), ("full", Memory::Full)] {
        let (pp, _) = best[mname];
        let s: AnyStrategy = CountCard::new(card, memory, pp).into();
        let share = rotated_share(Runner::Cpu, cfg, &s, &field, fresh, 2 * games);
        println!("    best {mname} count ({pp} per %): {:.2}%, {:+.2} points", share * 100.0, (share - card_fresh) * 100.0);
    }

    if cpu_games == 0 {
        return;
    }
    // 1. Exact play with three levels of information.
    println!("\nExact play (solver every decision; win chance, hazards, solver targets, exact modifiers; no rollouts),");
    println!("CPU, {cpu_games} games per seat, same deals for every row:");
    let smart = |counting: bool| lib.smart(counting, true, true, true).with_self_flip(0.5).with_exact_mods();
    let rows: [(&str, Smart); 3] = [
        ("full deck (no memory)", smart(false)),
        ("table count (cards face up this round)", smart(false).with_table_count()),
        ("perfect memory (actual pile)", smart(true)),
    ];
    let mut shares = Vec::new();
    for (name, s) in rows {
        let t = Instant::now();
        let share = rotated_share(Runner::Cpu, cfg, &s.into(), &field, seed, cpu_games);
        share_row(name, share, cpu_games * n as u64, n, &format!("CPU {:.0?}", t.elapsed()));
        shares.push(share);
    }
    println!(
        "  memory is worth {:+.2} points with exact play; the table alone {:+.2} (fair share {:.2}%)",
        (shares[2] - shares[0]) * 100.0,
        (shares[1] - shares[0]) * 100.0,
        fair * 100.0
    );

    // How often perfect memory changes a decision.
    let counts: Arc<[AtomicU64; 2 * BINS]> = Arc::new(Default::default());
    let diff = Seat::Diff(Box::new(Diff { perfect: smart(true), full: smart(false), counts: counts.clone() }));
    let t = Instant::now();
    let mut total = 0.0;
    for r in 0..n {
        let mut seats = vec![Seat::Any(field.clone()); n];
        seats[r] = diff.clone();
        total += win_share(&run_parallel(cfg, &seats, seed ^ 0xd1ff, r as u64 * cpu_games, cpu_games, 0), r);
    }
    println!("\nHow often perfect memory changes a Hit/Stay decision of exact play ({:.0?}; share {:.2}%):", t.elapsed(), total / n as f64 * 100.0);
    println!("  drawable pile left    decisions   changed");
    let mut all = (0u64, 0u64);
    for b in 0..BINS {
        let (d, c) = (counts[2 * b].load(Ordering::Relaxed), counts[2 * b + 1].load(Ordering::Relaxed));
        all.0 += d;
        all.1 += c;
        println!("  {:>3}-{:<3}%          {d:>11}   {:>6.2}%", b * 100 / BINS, (b + 1) * 100 / BINS, 100.0 * c as f64 / d.max(1) as f64);
    }
    println!("  all                {:>11}   {:>6.2}%", all.0, 100.0 * all.1 as f64 / all.0.max(1) as f64);
}
