//! Is the strategy card good at any table, not just against the one field we chose?
//!
//! sim robust [--players 4] [--games 1000000] [--tune 1]
//!     every strategy at a range of tables (cautious, reckless, mixed, ...), and the
//!     best rules we can tune for each table
//! sim mix [--players 4] [--games 250000] [--iters 5] [--eval-games 100000] [--best-games 0]
//!     a stable mix of strategies: the symmetric equilibrium of the meta-game over a
//!     library of strategies, with best counters tuned against it added until none
//!     gains more than the noise

use std::collections::HashMap;
use std::time::Instant;

use sim_engine::{Config, ParamStrategy, StrategySpec, Targeting};
use sim_strategies::library::format_param;
use sim_strategies::meta::{MetaGame, play_table, share_vs_mix};
use sim_strategies::search::{SearchOptions, tune_by};
use sim_strategies::{AnyStrategy, Choice, Library, Runner, Smart, rotated_share};

use crate::solved::{card_for, four_player_card, four_player_card_e3, intermediate};
use crate::{library, open_gpu, opt, runner};

fn spec(p: ParamStrategy) -> AnyStrategy {
    StrategySpec::Param(p).into()
}

/// Human-style rules: stay once the numbers reach `at`, no endgame rules.
fn plain(at: u8) -> ParamStrategy {
    ParamStrategy { stay_at: [255, at, at, at, at, at], endgame: false, chase: false, ..ParamStrategy::default() }
}

/// A table: everyone else plays `seats` (cycled through the other seats).
pub(crate) struct Field {
    pub(crate) name: &'static str,
    pub(crate) seats: Vec<AnyStrategy>,
}

/// Share of `cand` over every seat at a table of `field`, with the other seats taking
/// the field's strategies in cyclic order (rotated with the candidate's seat).
pub(crate) fn field_share(run: Runner, cfg: Config, cand: &AnyStrategy, field: &Field, seed: u32, games: u64) -> f64 {
    if field.seats.len() == 1 {
        return rotated_share(run, cfg, cand, &field.seats[0], seed, games);
    }
    let n = cfg.n();
    let mut strats: Vec<AnyStrategy> = field.seats.clone();
    strats.push(cand.clone());
    let me = strats.len() - 1;
    let table: Vec<usize> = std::iter::once(me).chain((0..n - 1).map(|i| i % field.seats.len())).collect();
    play_table(run, cfg, &strats, &table, seed, games)[&me]
}

pub(crate) fn fields(lib: &Library, n: usize) -> Vec<Field> {
    let card = spec(card_for(n, 0));
    let one = |name, s: AnyStrategy| Field { name, seats: vec![s] };
    let mut f = vec![
        one("cautious: stay at 15", spec(plain(15))),
        one("stay at 20", spec(plain(20))),
        one("stay at 25", spec(plain(25))),
        one("reckless: stay at 35", spec(plain(35))),
        one("stay at 25 + endgame rules", spec(ParamStrategy::default())),
        one("optimal table (points)", lib.baseline()),
        one("optimal table, random targets", StrategySpec::Table { table: lib.optimal.clone(), targeting: Targeting::RANDOM }.into()),
        one("win-aware tables", lib.strategy(Choice::WinAware, 0.5)),
        one("the card", card),
        one("the card + E3", spec(card_for(n, 20))),
        one("the heuristic", spec(intermediate(n))),
    ];
    if n >= 4 {
        f.push(Field { name: "mixed: cautious, 25, reckless", seats: vec![spec(plain(15)), spec(plain(25)), spec(plain(35))] });
    }
    f
}

pub fn robust(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 21u32);
    let do_tune = opt(o, "tune", 1u8) == 1;
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let cands: Vec<(&str, AnyStrategy)> = vec![
        ("25+end", spec(ParamStrategy::default())),
        ("optimal", lib.baseline()),
        ("tuned", spec(lib.tuned)),
        ("card", spec(card_for(n, 0))),
        ("card+E3", spec(card_for(n, 20))),
        ("final", spec(intermediate(n))),
    ];
    if n == 2 {
        println!("\nTwo players: 'card' is the card's two-player line (25/25/25/27/36).");
    }
    println!("\n{n} players: win share minus the fair share ({:.2}%), in points, for one seat playing each", 100.0 / n as f64);
    println!("strategy (columns) at tables where everyone else plays the row's strategy ({games} games per seat).");
    println!("'tuned here' = the best rule set found by tuning against that table (from the heuristic, quick search,");
    println!("re-measured on fresh deals); 'short' = how far the heuristic (final) is behind it.\n");
    let head: Vec<String> = cands.iter().map(|(c, _)| format!("{c:>8}")).collect();
    println!("  {:<34}{}  {:>10} {:>10}", "table", head.join(""), "tuned here", "short");
    let opts = SearchOptions::quick(run);
    for f in fields(&lib, n) {
        let t = Instant::now();
        let shares: Vec<f64> = cands.iter().map(|(_, c)| field_share(run, cfg, c, &f, seed, games)).collect();
        let cells: Vec<String> = shares.iter().map(|s| format!("{:>+8.2}", (s - 1.0 / n as f64) * 100.0)).collect();
        let (tuned_txt, short_txt, best) = if do_tune {
            let mut quiet = |_: &str| {};
            let (best, _) = tune_by(
                intermediate(n),
                &opts,
                &mut |p| field_share(run, cfg, &spec(*p), &f, opts.seed, opts.games),
                &mut quiet,
            );
            // Fresh deals for the comparison, so the search's luck does not count.
            let fresh = seed ^ 0x5a5a;
            let b = field_share(run, cfg, &spec(best), &f, fresh, games);
            let c = field_share(run, cfg, &spec(intermediate(n)), &f, fresh, games);
            (format!("{:>+10.2}", (b - 1.0 / n as f64) * 100.0), format!("{:>10.2}", (b - c) * 100.0), Some(best))
        } else {
            (String::new(), String::new(), None)
        };
        println!("  {:<34}{}  {tuned_txt} {short_txt}   ({:.0?})", f.name, cells.join(""), t.elapsed());
        if let Some(b) = best {
            println!("      tuned: {}", format_param(&b));
        }
    }
}

/// The best computer strategy, as in the comparison tables.
fn best(lib: &Library) -> Smart {
    lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods().with_rollouts(lib.rollouts(8000, 50))
}

fn print_mix(g: &MetaGame, x: &[f64]) {
    let v = g.values(x);
    let own: f64 = v.iter().zip(x).map(|(a, b)| a * b).sum();
    println!("  mix value {:.3}% (fair {:.3}%); gain of each library strategy against the mix, in points:", own * 100.0, 100.0 / g.players as f64);
    let mut order: Vec<usize> = (0..x.len()).collect();
    order.sort_by(|&a, &b| x[b].total_cmp(&x[a]).then(v[b].total_cmp(&v[a])));
    for i in order {
        println!("    {:>5.1}%  {:>+6.2}  {}", x[i] * 100.0, (v[i] - own) * 100.0, g.names[i]);
    }
}

pub fn mix(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 250_000u64);
    let eval_games = opt(o, "eval-games", 100_000u64);
    let iters = opt(o, "iters", 5usize);
    let best_games = opt(o, "best-games", 0u64);
    let seed = opt(o, "seed", 31u32);
    let min_gain = opt(o, "min-gain", 0.002f64);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let mut g = MetaGame::new(n);
    g.add("cautious: stay at 15", spec(plain(15)));
    g.add("stay at 20", spec(plain(20)));
    g.add("stay at 25", spec(plain(25)));
    g.add("reckless: stay at 35", spec(plain(35)));
    g.add("stay at 25 + endgame rules", spec(ParamStrategy::default()));
    g.add("EV thresholds 23/24/25/27/35, no endgame", spec(ParamStrategy { stay_at: [255, 23, 24, 25, 27, 35], endgame: false, chase: false, ..ParamStrategy::default() }));
    g.add("optimal table (points)", lib.baseline());
    g.add("win-aware tables", lib.strategy(Choice::WinAware, 0.5));
    g.add("card-counting thresholds", lib.strategy(Choice::Counting, 0.5));
    g.add("tuned rules", spec(lib.tuned));
    g.add("the card", spec(four_player_card()));
    g.add("the card + E3", spec(four_player_card_e3(20)));
    g.add("the heuristic", spec(intermediate(n)));
    let card_idx = g.names.iter().position(|s| s == "the heuristic").unwrap();
    println!("\nStable mix for {n} players: every table of {n} from the library, {games} games per seat rotation.");
    let t = Instant::now();
    let played = g.fill(run, seed, games, &mut |m| eprintln!("{m}"));
    println!("  {played} tables measured in {:.0?}", t.elapsed());
    let mut x = g.solve();
    println!("\nEquilibrium of the starting library (largest gain {:.3} points):", g.exploitability(&x) * 100.0);
    print_mix(&g, &x);
    let opts = SearchOptions { games: eval_games, passes: 3, seed: seed ^ 0x77, min_gain: 0.0003 };
    for it in 1..=iters {
        let opps = g.opponents(&x, 1e-3);
        let v = g.values(&x);
        let own: f64 = v.iter().zip(&x).map(|(a, b)| a * b).sum();
        // Start the search from the best rule set in the library against this mix.
        let start = (0..g.strats.len())
            .filter_map(|i| match &g.strats[i] {
                AnyStrategy::Spec(StrategySpec::Param(p)) => Some((v[i], *p)),
                _ => None,
            })
            .max_by(|a, b| a.0.total_cmp(&b.0))
            .map_or(intermediate(n), |(_, p)| p);
        let t = Instant::now();
        let mut log = |m: &str| eprintln!("    {m}");
        let (br, _) = tune_by(start, &opts, &mut |p| share_vs_mix(run, cfg, &spec(*p), &g.strats, &opps, opts.seed, opts.games), &mut log);
        // Re-measure on fresh deals with more games.
        let check = share_vs_mix(run, cfg, &spec(br), &g.strats, &opps, seed ^ (0x1000 + it as u32), 4 * eval_games);
        let gain = check - own;
        println!(
            "\nCounter {it}: tuned against the mix in {:.0?}: gains {:+.2} points on fresh deals: {}",
            t.elapsed(),
            gain * 100.0,
            format_param(&br)
        );
        if gain < min_gain {
            println!("  below {:.2} points: stop.", min_gain * 100.0);
            break;
        }
        g.add(format!("counter {it}: {}", crate::short_param(&br)), spec(br));
        let t = Instant::now();
        let played = g.fill(run, seed, games, &mut |m| eprintln!("{m}"));
        x = g.solve();
        println!("  {played} new tables in {:.0?}; new equilibrium (largest gain {:.3} points):", t.elapsed(), g.exploitability(&x) * 100.0);
        print_mix(&g, &x);
    }
    let v = g.values(&x);
    let own: f64 = v.iter().zip(&x).map(|(a, b)| a * b).sum();
    println!("\nThe heuristic against the final mix: {:+.2} points (the mix's own value is fair by symmetry).", (v[card_idx] - own) * 100.0);
    if best_games > 0 {
        // The best computer strategy against the final mix, on the CPU, with the heuristic
        // on the same deals for a paired comparison.
        let opps = g.opponents(&x, 5e-3);
        let t = Instant::now();
        let b = share_vs_mix(Runner::Cpu, cfg, &best(&lib).into(), &g.strats, &opps, seed ^ 0xbe57, best_games);
        let c = share_vs_mix(Runner::Cpu, cfg, &spec(intermediate(n)), &g.strats, &opps, seed ^ 0xbe57, best_games);
        println!(
            "Best computer strategy against the final mix: {:+.2} points (the heuristic {:+.2} on the same deals; {} opponent tables, {best_games} games per seat each, {:.0?})",
            (b - own) * 100.0,
            (c - own) * 100.0,
            opps.len(),
            t.elapsed()
        );
    }
}
