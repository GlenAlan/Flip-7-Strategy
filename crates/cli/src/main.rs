//! sim run     [--players 4] [--games 1000000] [--hit 0.5 | --hit 0.2,0.5,0.8] [--seed 1] [--device gpu|cpu] [--threads 0]
//! sim bench   [--players 4] [--games 20000000]
//! sim solve
//! sim tables  [--players 4] [--rebuild 1]           build or load the strategy library and summarise it
//! sim hazards [--players 4] [--games 200000]        measure interference between turns and what it is worth
//! sim compare [--players 4] [--games 1000000] [--cpu-games 30000] [--only-smart N]  (N: run only the CPU rows from the Nth)
//! sim search  [--players 4] [--games 2000000] [--passes 5] [--iters 3]
//! sim analyze [--data FILE]                       simple single-round rules against the exact optimum
//! sim discard                                     what the round model's putting cancelled duplicates back changes
//! sim audit   [--players 4] [--games 2000] [--rollouts 400] [--strategy best|smart|tuned] [--targets 1]
//!                                                 rollouts: could changing one decision win more?
//! sim duel    [--rule optimal|proven|card|card2] [--threads N]  exact two-player numbers-only game
//! sim solo    [--target 200] [--games N]        solo variant solved exactly (Model S)
//! sim exploit [--players 4] [--games N] [--cpu-games N]  best responses to a field of strategy-card players
//! sim selfplay [--players 4] [--iters 6] [--cpu-games N]  self-play of win-aware tables, value network
//! sim endgame [--players 4] [--cpu-games N] [--budget N]  exact search of the last round vs rollouts
//! sim cards   [--players 2,3,4,5,6,7,8] [--games N]  the four-player strategy card at each player count
//! sim gap     [--players 4] [--cpu-games N] [--forward 1]  where the card loses to the best strategy, by kind of decision
//! sim distil  [--players 4] [--games N]           record the best strategy's decisions for tools/distil.py
//! sim trees   [--players 4] [--field optimal|card] [--dir DIR] [--games N]  play the trees fitted by tools/distil.py
//! sim levels  [--part design|late|eval|tweaks|chart] [--players N] [--games N]  the strategy card in three levels
//! sim whatif  [--players 4] [--games 1000] [--rollouts 2000]  what each level of the card gives up, decision by decision
//! sim bound   [--part penalty] [--players 4] [--games N]  information-relaxation bounds on perfect play
//! sim paper   [--part ladder|ablate|players|last|modifiers|playout|all] [--games N]  the paper's heuristic: built up rule by rule, and with one rule removed
//! sim counting, robust, mix, others, questions, trace, variants: see the top of the file of that name
//!                                                 (mix is in robust.rs, variants in trace.rs)
//! Library commands also take [--cache sim-cache] [--device gpu|cpu].

mod aim;
mod discard;
mod distil;
mod questions;
mod robust;
mod counting;
mod bound;
mod levels;
mod matchup;
mod others;
mod paper;
mod whatif;
mod solved;
mod trace;

use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use sim_engine::strategy::SELF_FLIP_NAMES;
use sim_engine::{Config, DecisionTable, ParamStrategy, StrategySpec, Targeting, run_batch, run_parallel};
use sim_gpu::GpuSim;
use sim_solver::{Deck, Hand, Objective, evaluate, evaluate_with, lookahead_hit, solve, solve_with};
use sim_strategies::library::format_param;
use sim_strategies::search::{SearchOptions, best_response_chain, param_share, tune};
use sim_strategies::{AnyStrategy, Choice, HazardMeter, Library, Runner, observe, rotated_share};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first() else {
        eprintln!("usage: sim COMMAND [--players N] [--games N] [--seed N] ... (the commands are listed in docs/simulator.md)");
        std::process::exit(2);
    };
    let opts = parse_opts(&args[1..]);
    match cmd.as_str() {
        "run" => run(&opts),
        "bench" => bench(&opts),
        "solve" => solve_report(),
        "tables" => tables(&opts),
        "hazards" => hazards(&opts),
        "compare" => compare(&opts),
        "search" => search(&opts),
        "analyze" => analyze(&opts),
        "discard" => discard::discard(),
        "others" => others::others(&opts),
        "audit" => audit_report(&opts),
        "duel" => solved::duel(&opts),
        "solo" => solved::solo(&opts),
        "exploit" => solved::exploit(&opts),
        "selfplay" => solved::selfplay(&opts),
        "endgame" => solved::endgame(&opts),
        "cards" => solved::cards(&opts),
        "gap" => distil::gap(&opts),
        "distil" => distil::distil(&opts),
        "trees" => distil::trees(&opts),
        "trace" => trace::trace(&opts),
        "variants" => trace::variants(&opts),
        "questions" => questions::questions(&opts),
        "robust" => robust::robust(&opts),
        "mix" => robust::mix(&opts),
        "counting" => counting::counting(&opts),
        "bound" => bound::bound(&opts),
        "levels" => levels::levels(&opts),
        "whatif" => whatif::whatif(&opts),
        "paper" => paper::paper(&opts),
        other => {
            eprintln!("unknown command {other}");
            std::process::exit(2);
        }
    }
}

fn parse_opts(args: &[String]) -> HashMap<String, String> {
    let mut m = HashMap::new();
    let mut it = args.iter();
    while let Some(k) = it.next() {
        let key = k.trim_start_matches("--").to_string();
        let val = it.next().cloned().unwrap_or_default();
        m.insert(key, val);
    }
    m
}

pub(crate) fn opt<T: std::str::FromStr>(o: &HashMap<String, String>, k: &str, default: T) -> T {
    o.get(k).and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// `--hit 0.5` (everyone) or `--hit 0.2,0.5,0.8` (per seat, last value repeats).
fn strategies(o: &HashMap<String, String>, players: usize) -> Vec<StrategySpec> {
    let list: Vec<f32> = o
        .get("hit")
        .map(|s| s.split(',').filter_map(|x| x.trim().parse().ok()).collect())
        .unwrap_or_default();
    (0..players)
        .map(|i| {
            let p = list.get(i).or(list.last()).copied().unwrap_or(0.5);
            StrategySpec::Random { hit_chance: p }
        })
        .collect()
}

fn run(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 1u32);
    let threads = opt(o, "threads", 0usize);
    let cfg = Config::new(players);
    let strats = strategies(o, players);
    let labels: Vec<String> = strats.iter().map(|s| s.label()).collect();
    let device = o.get("device").map(String::as_str).unwrap_or("gpu");

    let t = Instant::now();
    let stats = if device == "cpu" {
        run_parallel(cfg, &strats, seed, 0, games, threads)
    } else {
        match GpuSim::new() {
            Ok(gpu) => {
                eprintln!("GPU: {}", gpu.adapter_name());
                gpu.run(cfg, &strats, seed, 0, games)
            }
            Err(e) => {
                eprintln!("{e}; falling back to CPU");
                run_parallel(cfg, &strats, seed, 0, games, threads)
            }
        }
    };
    let secs = t.elapsed().as_secs_f64();
    print!("{}", stats.report(&labels));
    println!("{:.3} s, {:.1} M games/s", secs, games as f64 / secs / 1e6);
}

fn bench(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 20_000_000u64);
    let cfg = Config::new(players);
    let strats = strategies(o, players);
    println!("{players} players, random strategies");

    let n1 = (games / 100).max(10_000);
    let t = Instant::now();
    let s1 = run_batch(cfg, &strats, 1, 0, n1);
    let r1 = n1 as f64 / t.elapsed().as_secs_f64();
    println!("CPU 1 thread   : {:>8.2} M games/s ({:.1} M rounds/s)", r1 / 1e6, r1 * s1.rounds as f64 / n1 as f64 / 1e6);

    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let nt = (games / 10).max(100_000);
    let t = Instant::now();
    run_parallel(cfg, &strats, 1, 0, nt, 0);
    let rt = nt as f64 / t.elapsed().as_secs_f64();
    println!("CPU {threads:>2} threads : {:>8.2} M games/s", rt / 1e6);

    match GpuSim::new() {
        Ok(gpu) => {
            gpu.run(cfg, &strats, 1, 0, 100_000); // warm up
            let t = Instant::now();
            gpu.run(cfg, &strats, 1, 0, games);
            let rg = games as f64 / t.elapsed().as_secs_f64();
            println!("GPU            : {:>8.2} M games/s  [{}]", rg / 1e6, gpu.adapter_name());
        }
        Err(e) => println!("GPU            : unavailable ({e})"),
    }
}

fn solve_report() {
    let t = Instant::now();
    let s = solve(Hand::default(), Deck::full());
    let solve_ms = t.elapsed().as_secs_f64() * 1e3;
    println!("Optimal expected round score: {:.4}  (solved in {solve_ms:.0} ms)", s.start_value());

    let t = Instant::now();
    type Rule<'a> = (&'a str, &'a (dyn Fn(&Hand) -> bool + Sync));
    let rules: [Rule; 4] = [
        ("stay at 25", &|h| h.number_sum() < 25),
        ("stay at 25, always hit with Second Chance", &|h| h.second_chance || h.number_sum() < 25),
        ("stay after 3 numbers", &|h| h.numbers.count_ones() < 3),
        ("stay after 4 numbers", &|h| h.numbers.count_ones() < 4),
    ];
    for (name, rule) in rules {
        println!("  {:<44} {:.4}", name, evaluate(rule));
    }
    println!("  (4 policies evaluated in {:.0} ms)", t.elapsed().as_secs_f64() * 1e3);

    println!("\nPlain hands (no modifiers, no Second Chance): number sums where optimal play hits / stays");
    for k in 1..=6u32 {
        let (mut hit, mut stay) = (Vec::new(), Vec::new());
        for m in 0u16..(1 << 13) {
            if m.count_ones() != k {
                continue;
            }
            let h = Hand { numbers: m, ..Hand::default() };
            if s.should_hit(&h, 0) { hit.push(h.number_sum()) } else { stay.push(h.number_sum()) }
        }
        let range = |v: &Vec<u32>| match (v.iter().min(), v.iter().max()) {
            (Some(a), Some(b)) => format!("{a}..{b}"),
            _ => "-".into(),
        };
        println!("  {k} cards: hit {:>6}  stay {:>6}  ({}/{} hands hit)", range(&hit), range(&stay), hit.len(), hit.len() + stay.len());
    }
}

// ---- strategy library commands ---------------------------------------------------------

pub(crate) fn open_gpu(o: &HashMap<String, String>) -> Option<GpuSim> {
    if o.get("device").map(String::as_str) == Some("cpu") {
        return None;
    }
    match GpuSim::new() {
        Ok(g) => {
            eprintln!("GPU: {}", g.adapter_name());
            Some(g)
        }
        Err(e) => {
            eprintln!("{e}; using the CPU");
            None
        }
    }
}

pub(crate) fn runner(gpu: &Option<GpuSim>) -> Runner<'_> {
    gpu.as_ref().map_or(Runner::Cpu, Runner::Gpu)
}

pub(crate) fn cache_root(o: &HashMap<String, String>) -> PathBuf {
    PathBuf::from(o.get("cache").cloned().unwrap_or_else(|| "sim-cache".into()))
}

pub(crate) fn library(o: &HashMap<String, String>, players: usize, run: Runner) -> Library {
    let root = cache_root(o);
    if opt(o, "rebuild", 0u8) == 1 {
        let _ = std::fs::remove_dir_all(Library::cache_dir(&root, players));
    }
    let t = Instant::now();
    let lib = Library::load_or_build(players, &root, run, &mut |m| eprintln!("{m}")).expect("cannot write the strategy cache");
    eprintln!("library ready ({:.1?})", t.elapsed());
    lib
}

fn tables(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let gpu = open_gpu(o);
    print!("{}", library(o, players, runner(&gpu)).report());
}

fn hazards(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 200_000u64);
    let cfg = Config::new(players);
    let optimal = std::sync::Arc::new(sim_strategies::library::optimal_table(cfg.decks));
    let fields: [(&str, AnyStrategy); 2] = [
        ("optimal table, sensible targets", StrategySpec::Table { table: optimal.clone(), targeting: Targeting::SENSIBLE }.into()),
        ("optimal table, random targets", StrategySpec::Table { table: optimal, targeting: Targeting::RANDOM }.into()),
    ];
    let blind = solve(Hand::default(), Deck::full());
    let blind_policy = |h: &Hand| blind.should_hit(h, h.second_chance as u32);
    for (name, field) in fields {
        let t = Instant::now();
        let m = observe(cfg, &vec![field; players], 11, 0, games, HazardMeter::default);
        let table = m.table(players);
        println!("{players} players, everyone plays {name} ({games} games, {:.1?})", t.elapsed());
        print!("{}", table.report());
        let obj = Objective::points().with_hazards(table.average);
        let aware = solve_with(Hand::default(), Deck::full(), &obj).start_value();
        let unaware = evaluate_with(&blind_policy, &obj);
        println!(
            "  expected round points with these hazards: {aware:.3} playing hazard-aware, {unaware:.3} ignoring them (gain {:.3})\n",
            aware - unaware
        );
    }
}

/// One row of the comparison table.
pub(crate) fn share_row(name: &str, share: f64, games: u64, players: usize, device: &str) {
    let fair = 1.0 / players as f64;
    let se = (share * (1.0 - share) / games as f64).sqrt();
    println!(
        "  {name:<46} {:>7.2}% {:>+7.2}  +/-{:.2}  {games:>10}  {device}",
        share * 100.0,
        (share - fair) * 100.0,
        1.96 * se * 100.0
    );
}

fn compare(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 1_000_000u64);
    let cpu_games = opt(o, "cpu-games", 30_000u64);
    let seed = opt(o, "seed", 7u32);
    let cfg = Config::new(players);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, players, run);
    let field = lib.baseline();
    let gpu_games = if run.is_gpu() { games } else { cpu_games * 4 };
    println!(
        "\n{players} players. Each strategy plays one seat, rotated through every seat, against {} x {} with sensible targets.",
        players - 1,
        Choice::Optimal.name()
    );
    println!("Fair share {:.2}%. Win share counts ties as half; +/- is a 95% interval.\n", 100.0 / players as f64);
    println!("  {:<46} {:>8} {:>7}  {:>8}  {:>10}  device", "strategy", "share", "vs fair", "", "games");
    let device = if run.is_gpu() { "GPU" } else { "CPU" };
    let mut rows: Vec<(String, AnyStrategy)> = vec![
        ("Random (hit 50%)".into(), lib.strategy(Choice::Random, 0.5)),
        ("Stay at 25 (+SC, endgame, sensible targets)".into(), lib.strategy(Choice::StayAt25, 0.5)),
        (
            "Optimal table, random targets".into(),
            StrategySpec::Table { table: lib.optimal.clone(), targeting: Targeting::RANDOM }.into(),
        ),
        ("Optimal table (= the field)".into(), lib.strategy(Choice::Optimal, 0.5)),
        ("Win-aware tables".into(), lib.strategy(Choice::WinAware, 0.5)),
        ("Card-counting thresholds".into(), lib.strategy(Choice::Counting, 0.5)),
        (format!("Tuned rules ({})", short_param(&lib.tuned)), lib.strategy(Choice::Tuned, 0.5)),
    ];
    // Flip Three on yourself, on top of the tuned rules.
    for level in [0u8, 1, 4] {
        if level != lib.tuned.targeting.self_flip {
            let mut p = lib.tuned;
            p.targeting.self_flip = level;
            rows.push((format!("Tuned rules, self Flip Three: {}", SELF_FLIP_NAMES[level as usize]), StrategySpec::Param(p).into()));
        }
    }
    // The endgame stay rule's required lead over players still in the round.
    for lead in [0u8, 10, 20, 30, 40] {
        if lead != lib.tuned.lead {
            let p = ParamStrategy { lead, ..lib.tuned };
            rows.push((format!("Tuned rules, endgame lead {lead}"), StrategySpec::Param(p).into()));
        }
    }
    // Score adaptation on top of the tuned rules (positive = more risk when behind).
    for adapt in [-2i8, 1, 2, 4] {
        if adapt != lib.tuned.adapt {
            let p = ParamStrategy { adapt, ..lib.tuned };
            rows.push((format!("Tuned rules, adapt {adapt}"), StrategySpec::Param(p).into()));
        }
    }
    // Simple single-round rules (no endgame unless stated), for the paper.
    let table = |f: fn(&Hand) -> bool| -> AnyStrategy {
        StrategySpec::Table { table: Arc::new(rule_table(f)), targeting: Targeting::SENSIBLE }.into()
    };
    let ev_best = ParamStrategy { stay_at: [255, 23, 24, 25, 27, 35], endgame: false, chase: false, ..ParamStrategy::default() };
    let plain25 = ParamStrategy { stay_at: [255, 25, 25, 25, 25, 25], endgame: false, chase: false, ..ParamStrategy::default() };
    rows.extend([
        ("Look-ahead rule, full model".to_string(), table(lookahead_hit)),
        ("Look-ahead rule, numbers only (+SC)".to_string(), table(squares_hit)),
        ("Stay at 25 (+SC), no endgame".to_string(), StrategySpec::Param(plain25).into()),
        ("EV thresholds 23/24/25/27/35 (+SC), no endgame".to_string(), StrategySpec::Param(ev_best).into()),
        (
            "EV thresholds 23/24/25/27/35 (+SC, endgame)".to_string(),
            StrategySpec::Param(ParamStrategy { endgame: true, chase: true, ..ev_best }).into(),
        ),
        (
            "21 + 2k: 25/27/29/31/40 (+SC, endgame)".to_string(),
            StrategySpec::Param(ParamStrategy { stay_at: [255, 25, 27, 29, 31, 40], ..ParamStrategy::default() }).into(),
        ),
    ]);
    let only_smart = o.get("only-smart").and_then(|v| v.parse::<usize>().ok());
    if only_smart.is_some() {
        rows.clear();
    }
    for (name, s) in rows.drain(..) {
        let share = rotated_share(run, cfg, &s, &field, seed, gpu_games);
        share_row(&name, share, gpu_games * players as u64, players, device);
    }
    // Robustness: the same comparison when the field also plays Flip Three on itself
    // whenever it holds no numbers.
    let self_field: AnyStrategy = StrategySpec::Table {
        table: lib.optimal.clone(),
        targeting: Targeting { self_flip: 1, ..Targeting::SENSIBLE },
    }
    .into();
    if only_smart.is_none() {
        println!("  Against a field that plays Flip Three on itself with no numbers:");
    }
    for level in [0u8, 1, lib.tuned.targeting.self_flip].into_iter().filter(|_| only_smart.is_none()) {
        let mut p = lib.tuned;
        p.targeting.self_flip = level;
        let share = rotated_share(run, cfg, &StrategySpec::Param(p).into(), &self_field, seed, gpu_games);
        share_row(&format!("Tuned rules, self Flip Three: {}", SELF_FLIP_NAMES[level as usize]), share, gpu_games * players as u64, players, device);
        if level == lib.tuned.targeting.self_flip && level <= 1 {
            break;
        }
    }
    if cpu_games == 0 {
        return; // --cpu-games 0 skips the slow CPU-only rows
    }
    println!("  CPU only (exact solver every decision):");
    let smart: [(&str, sim_strategies::Smart); 8] = [
        ("Smart: points, full-deck odds", lib.smart(false, false, false, false)),
        ("Smart: + card counting", lib.smart(true, false, false, false)),
        ("Smart: + hazards", lib.smart(true, true, false, false)),
        ("Smart: + win chance", lib.smart(true, true, true, false)),
        ("Smart: + solver targets", lib.smart(true, true, true, true)),
        ("Smart: + self Flip Three when < 0.5 points", lib.smart(true, true, true, true).with_self_flip(0.5)),
        ("Smart: + exact modifiers", lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods()),
        ("Smart: + endgame rollouts", lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods().with_rollouts(lib.rollouts(8000, 50))),
    ];
    for (name, s) in smart.into_iter().skip(only_smart.unwrap_or(0)) {
        let t = Instant::now();
        let share = rotated_share(Runner::Cpu, cfg, &s.into(), &field, seed, cpu_games);
        share_row(name, share, cpu_games * players as u64, players, &format!("CPU {:.0?}", t.elapsed()));
    }
}

pub(crate) fn short_param(p: &ParamStrategy) -> String {
    format!("stay {:?}", &p.stay_at[1..])
}

fn search(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let cfg = Config::new(players);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let mut lib = library(o, players, run);
    let mut opts = SearchOptions::thorough(run);
    opts.games = opt(o, "games", opts.games);
    opts.passes = opt(o, "passes", opts.passes);
    let iters = opt(o, "iters", 3usize);
    let log = &mut |m: &str| println!("  {m}");
    let field = lib.baseline();

    println!("Tuning rules against {} x {} ({} games per seat per candidate)", players - 1, Choice::Optimal.name(), opts.games);
    let t = Instant::now();
    let (best, share) = tune(run, cfg, lib.tuned, &field, &opts, log);
    println!("  done in {:.1?}: {}", t.elapsed(), format_param(&best));

    // Validate on fresh deals with more games.
    let check = opts.games * 4;
    let fresh = opts.seed ^ 0xabcdef;
    println!("\nValidation on fresh deals ({check} games per seat):");
    for (name, p) in [("Stay at 25 (default rules)", ParamStrategy::default()), ("Tuned", best)] {
        let v = param_share(run, cfg, &p, &field, fresh, check);
        share_row(name, v, check * players as u64, players, if run.is_gpu() { "GPU" } else { "CPU" });
    }
    let base = rotated_share(run, cfg, &field, &field, fresh, check);
    share_row("Optimal table (the field itself)", base, check * players as u64, players, "");

    println!("\nIterated best response among rule sets, starting from everyone playing Stay at 25:");
    let chain = best_response_chain(run, cfg, ParamStrategy::default(), iters, &opts, log);
    for (i, (p, s)) in chain.iter().enumerate() {
        println!("  round {}: {:.2}% against the previous round's rules: {}", i + 1, s * 100.0, format_param(p));
    }

    lib.tuned = best;
    lib.tuned_share = share;
    let dir = Library::cache_dir(&cache_root(o), players);
    match lib.save(&dir) {
        Ok(()) => println!("\nsaved tuned rules to {}", dir.display()),
        Err(e) => eprintln!("could not save: {e}"),
    }
}

// ---- single-round analysis ---------------------------------------------------------------

/// Every hand with 1 to 6 numbers (any modifiers, with or without a Second Chance).
fn all_hands() -> impl Iterator<Item = Hand> {
    (0u32..1 << 20).filter_map(|key| {
        let numbers = (key & 0x1fff) as u16;
        let k = numbers.count_ones();
        ((1..=6).contains(&k)).then_some(Hand { numbers, mods: (key >> 13 & 0x3f) as u8, second_chance: key >> 19 == 1 })
    })
}

/// Numbers-only look-ahead in closed form, without the seven-card bonus: hit iff
/// s (s - k + z) < 650 - sum of squares; always hit with a Second Chance.
fn squares_hit(h: &Hand) -> bool {
    let k = h.numbers.count_ones() as i64;
    let s = h.number_sum() as i64;
    let z = (h.numbers & 1) as i64;
    let q: i64 = (0..13).filter(|n| h.numbers >> n & 1 == 1).map(|n| n * n).sum();
    let d = s - k + z;
    h.second_chance || k == 0 || s * d < 650 - q
}

/// A decision table (hand key -> hit) from a rule on solver hands.
pub(crate) fn numbers_only_table() -> DecisionTable {
    rule_table(squares_hit)
}

pub(crate) fn lookahead_table() -> DecisionTable {
    rule_table(lookahead_hit)
}

fn rule_table(f: fn(&Hand) -> bool) -> DecisionTable {
    DecisionTable::from_fn(|key| {
        let numbers = (key & 0x1fff) as u16;
        f(&Hand { numbers, mods: (key >> 13 & 0x3f) as u8, second_chance: key >> 19 & 1 == 1 })
    })
}

/// Value of drawing `left` more cards from `h` whatever they are (stopping early only on a
/// bust or a seventh number) and then playing optimally. `blanks` = Freeze and Flip Three
/// cards still in the deck.
fn forced_value(opt: &sim_solver::Solution, h: Hand, seen: u32, blanks: u32, left: u32) -> f64 {
    if h.numbers.count_ones() == 7 {
        return h.score() as f64;
    }
    if left == 0 {
        return opt.value(&h, seen);
    }
    let (mut cards, mut sum) = (blanks, 0.0);
    if blanks > 0 {
        sum += blanks as f64 * forced_value(opt, h, seen, blanks - 1, left - 1);
    }
    for n in 0..13u32 {
        let held = h.numbers >> n & 1 == 1;
        let copies = n.max(1) - held as u32;
        cards += copies;
        if !held {
            sum += copies as f64 * forced_value(opt, Hand { numbers: h.numbers | 1 << n, ..h }, seen, blanks, left - 1);
        } else if copies > 0 && h.second_chance {
            sum += copies as f64 * forced_value(opt, Hand { second_chance: false, ..h }, seen, blanks, left - 1);
        }
    }
    for j in (0..6).filter(|j| h.mods >> j & 1 == 0) {
        cards += 1;
        sum += forced_value(opt, Hand { mods: h.mods | 1 << j, ..h }, seen, blanks, left - 1);
    }
    if seen < 3 {
        cards += 3 - seen;
        sum += (3 - seen) as f64 * forced_value(opt, Hand { second_chance: true, ..h }, seen + 1, blanks, left - 1);
    }
    sum / cards as f64
}

fn analyze(o: &HashMap<String, String>) {
    let opt = solve(Hand::default(), Deck::full());
    let best = opt.start_value();
    let optimal = |h: &Hand| opt.should_hit(h, h.second_chance as u32);
    println!("Single round, expected points, full deck. Optimal play: {best:.4}");
    println!("Agreement counts every hand with 1-6 numbers, any modifiers, with or without a Second Chance.\n");
    println!("  {:<58} {:>9} {:>8} {:>10}", "rule", "points", "loss", "agree");

    let squares = squares_hit;
    let thresholds = |t: [u32; 6]| move |h: &Hand| h.second_chance || h.number_sum() < t[(h.numbers.count_ones() as usize).clamp(1, 6) - 1];

    // EV-best thresholds by coordinate search (each evaluation is an exact solve).
    let mut t = [99u32, 25, 25, 25, 25, 25];
    let mut tv = evaluate(&thresholds(t));
    loop {
        let mut improved = false;
        for k in 1..6 {
            for d in [-3i32, -2, -1, 1, 2, 3] {
                let mut c = t;
                c[k] = (c[k] as i32 + d).clamp(1, 99) as u32;
                let v = evaluate(&thresholds(c));
                if v > tv + 1e-12 {
                    (t, tv, improved) = (c, v, true);
                }
            }
        }
        if !improved {
            break;
        }
    }

    type Rule<'a> = (String, Box<dyn Fn(&Hand) -> bool + Sync + 'a>);
    let rules: Vec<Rule> = vec![
        ("optimal (exact solver)".into(), Box::new(optimal)),
        ("one-step look-ahead (full model)".into(), Box::new(lookahead_hit)),
        ("look-ahead, numbers only: s(s-k+z) < 650 - sum n^2, hit with 2nd".into(), Box::new(squares)),
        (format!("best thresholds by card count {:?}, hit with 2nd", &t[1..]), Box::new(thresholds(t))),
        ("stay at 21 + 2k (k = cards; 40 with six), hit with 2nd".into(), Box::new(thresholds([99, 25, 27, 29, 31, 40]))),
        ("stay at 25, hit with 2nd".into(), Box::new(thresholds([99, 25, 25, 25, 25, 25]))),
        ("stay at 25".into(), Box::new(|h: &Hand| h.number_sum() < 25)),
        ("stay after 3 numbers".into(), Box::new(|h: &Hand| h.numbers.count_ones() < 3)),
    ];
    for (name, rule) in &rules {
        let v = evaluate(rule.as_ref());
        let (mut agree, mut all) = (0u64, 0u64);
        for h in all_hands() {
            all += 1;
            agree += (rule(&h) == optimal(&h)) as u64;
        }
        println!("  {name:<58} {v:>9.4} {:>8.4} {:>9.2}%", best - v, 100.0 * agree as f64 / all as f64);
    }

    // Share of plain hands (no modifiers, no Second Chance) where optimal play hits, by
    // number of cards and sum: data for the paper's figure.
    if let Some(path) = o.get("data") {
        let mut hits = [[0u32; 79]; 7];
        let mut all = [[0u32; 79]; 7];
        for numbers in 1u16..1 << 13 {
            let k = numbers.count_ones() as usize;
            if k > 6 {
                continue;
            }
            let h = Hand { numbers, ..Hand::default() };
            let s = h.number_sum() as usize;
            all[k][s] += 1;
            hits[k][s] += optimal(&h) as u32;
        }
        let mut out = String::from("sum k1 k2 k3 k4 k5 k6\n");
        for s in 0..79 {
            out += &s.to_string();
            for k in 1..=6 {
                out += &if all[k][s] == 0 { " nan".to_string() } else { format!(" {:.4}", hits[k][s] as f64 / all[k][s] as f64) };
            }
            out += "\n";
        }
        match std::fs::write(path, out) {
            Ok(()) => println!("\nwrote {path}"),
            Err(e) => eprintln!("could not write {path}: {e}"),
        }
    }

    // Where does the look-ahead rule differ from optimal play?
    println!("\nOne-step look-ahead vs optimal, plain hands (no modifiers, no Second Chance):");
    for k in 1..=6u32 {
        let (mut diff, mut all) = (Vec::new(), 0);
        for numbers in 0u16..1 << 13 {
            if numbers.count_ones() != k {
                continue;
            }
            all += 1;
            let h = Hand { numbers, ..Hand::default() };
            if lookahead_hit(&h) != optimal(&h) {
                diff.push(h.number_sum());
            }
        }
        println!("  {k} numbers: {} of {all} hands differ{}", diff.len(), if diff.is_empty() { String::new() } else {
            format!(" (sums {}..{})", diff.iter().min().unwrap(), diff.iter().max().unwrap())
        });
    }

    // Cost of a forced Flip Three on plain hands: best play minus "take three cards, then
    // play on". A Freeze or Flip Three among the three is passed on but uses up a draw.
    println!("\nForced Flip Three cost, plain hands (full deck):");
    println!("  {:<9} {:>6} {:>10} {:>10}   cost < 0.5 while sum <=", "numbers", "hands", "mean cost", "max cost");
    let mut by_sum = vec![vec![(0.0f64, 0u32); 79]; 7];
    let mut max = [0.0f64; 7];
    for numbers in 0u16..1 << 13 {
        let k = numbers.count_ones() as usize;
        if k > 6 {
            continue;
        }
        let h = Hand { numbers, ..Hand::default() };
        let s = h.number_sum() as usize;
        let cost = opt.value(&h, 0) - forced_value(&opt, h, 0, 6, 3);
        by_sum[k][s].0 += cost;
        by_sum[k][s].1 += 1;
        max[k] = max[k].max(cost);
    }
    for (k, row) in by_sum.iter().enumerate() {
        let hands: u32 = row.iter().map(|c| c.1).sum();
        let total: f64 = row.iter().map(|c| c.0).sum();
        // SELF_FLIP_BELOW level 4 uses the same definition on a deck without modifiers and
        // action cards, where the limits are a little lower.
        let below = row.iter().position(|&(c, n)| n > 0 && c / n as f64 >= 0.5);
        let limit = match below {
            None => "any".to_string(),
            Some(s) => format!("{}", s as i32 - 1),
        };
        println!("  {k:<9} {hands:>6} {:>10.3} {:>10.3}   {limit}", total / hands as f64, max[k]);
    }
}

fn audit_report(o: &HashMap<String, String>) {
    use sim_strategies::audit::{Audited, Kind, audit};
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 2000u64);
    let rollouts = opt(o, "rollouts", 400u32);
    let seed = opt(o, "seed", 11u32);
    let targets = opt(o, "targets", 1u8) == 1;
    let cfg = Config::new(players);
    let gpu = open_gpu(o);
    let lib = library(o, players, runner(&gpu));
    let field = lib.baseline();
    let cand: AnyStrategy = match o.get("strategy").map(String::as_str).unwrap_or("best") {
        "tuned" => StrategySpec::Param(lib.tuned).into(),
        "smart" => lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods().into(),
        _ => lib.strategy(Choice::Smart, 0.5),
    };
    println!(
        "\nRollout audit of {} against {} x the field, {players} players: one sampled decision in each of {games} games, {rollouts} rollouts per alternative.",
        cand.label(),
        players - 1
    );
    let t = Instant::now();
    let res = audit(cfg, &cand, &field, seed, games, rollouts, targets);
    println!("done in {:.0?}", t.elapsed());

    // Per game: (decisions of the seat) x (gain at the sampled decision) estimates the
    // total gain from improving every decision once.
    let summarise = |name: &str, rows: &[&Audited]| {
        if rows.is_empty() {
            return;
        }
        let r = rollouts as f64;
        let mut agree = 0usize;
        let mut sig = 0usize;
        let mut sig_gain = 0.0;
        for a in rows {
            let (b, c) = (a.best(), a.decision.choice);
            if b == c {
                agree += 1;
            } else {
                let (qb, qc) = (a.q(b), a.q(c));
                let se = ((qb * (1.0 - qb) + qc * (1.0 - qc)) / r).sqrt().max(1e-9);
                if (qb - qc) / se > 3.0 {
                    sig += 1;
                    sig_gain += qb - qc;
                }
            }
        }
        println!("  {name}: {} decisions audited", rows.len());
        println!(
            "    rollouts prefer the strategy's choice in {:.1}%; clearly prefer another (z > 3) in {} ({:.1}%), by {:.3} on average",
            100.0 * agree as f64 / rows.len() as f64,
            sig,
            100.0 * sig as f64 / rows.len() as f64,
            if sig > 0 { sig_gain / sig as f64 } else { 0.0 }
        );
        for z in [0.0, 2.0, 3.0] {
            let per_game: Vec<f64> = rows.iter().map(|a| a.eligible as f64 * a.split_gain(z)).collect();
            let mean = per_game.iter().sum::<f64>() / games as f64;
            let var = (per_game.iter().map(|x| (x - mean).powi(2)).sum::<f64>()
                + (games as f64 - per_game.len() as f64) * mean * mean)
                / (games as f64 - 1.0).max(1.0);
            let se = (var / games as f64).sqrt();
            println!(
                "    switch where half the rollouts prefer another choice by z > {z}: {:+.2} +/- {:.2} points of win share per game",
                100.0 * mean,
                196.0 * se
            );
        }
    };
    let hs: Vec<&Audited> = res.iter().filter(|a| a.decision.kind == Kind::HitStay).collect();
    let ts: Vec<&Audited> = res.iter().filter(|a| a.decision.kind != Kind::HitStay).collect();
    summarise("hit/stay", &hs);
    if targets {
        summarise("targets", &ts);
    }
    println!("\n  hit/stay by numbers held: decisions, rollouts disagree, mean gain at the decision (z > 2)");
    for k in 1..=6u8 {
        let rows: Vec<&&Audited> = hs.iter().filter(|a| a.decision.numbers == k).collect();
        if rows.is_empty() {
            continue;
        }
        let dis = rows.iter().filter(|a| a.best() != a.decision.choice).count();
        let g = rows.iter().map(|a| a.split_gain(2.0)).sum::<f64>() / rows.len() as f64;
        println!("    {k}: {:>5} {:>6.1}% {:>+8.4}", rows.len(), 100.0 * dis as f64 / rows.len() as f64, g);
    }
    println!("\n  clear disagreements (z > 3): numbers, sum, total, best opponent, choice -> rollouts prefer (win rates)");
    let r = rollouts as f64;
    for a in res.iter() {
        let (b, c) = (a.best(), a.decision.choice);
        if b == c {
            continue;
        }
        let (qb, qc) = (a.q(b), a.q(c));
        let se = ((qb * (1.0 - qb) + qc * (1.0 - qc)) / r).sqrt().max(1e-9);
        if (qb - qc) / se > 3.0 {
            let d = &a.decision;
            let what = |x: u8| match d.kind {
                Kind::HitStay => if x == 1 { "hit".to_string() } else { "stay".to_string() },
                Kind::Target(_) => if x as usize == a.seat { "self".to_string() } else { format!("seat {x}") },
            };
            println!(
                "    {:?} n={} sum={} total={} best={} round={}: {} ({:.3}) -> {} ({:.3})",
                d.kind, d.numbers, d.sum, d.total, d.best_other, d.round, what(c), qc, what(b), qb
            );
        }
    }
}
