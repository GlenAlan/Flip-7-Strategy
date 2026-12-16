//! Commands for the "more solved" analyses: exact two-player solution of the
//! numbers-only game (`duel`).

use std::collections::HashMap;
use std::time::Instant;

use sim_solver::duel::{Duel, DuelRules, Play, Resume, SMALL_WORKERS, SolveOpts, Vs, card_rule, card2_rule, card3_rule, proven_rule, solve_game_with};

use crate::{cache_root, opt};

fn rule_play(name: &str) -> (Play, &'static str) {
    match name {
        "proven" => (Play::Rule(proven_rule), "single-round points rule s(s-k) < 650 - Q, no endgame rules"),
        "card" => (Play::Rule(card_rule), "strategy card: stay at 25/27/29/31/40, endgame rules (margin 20)"),
        "card2" => (Play::Rule(card2_rule), "strategy card, two-player line: stay at 25/25/25/27/36, endgame rules (margin 20)"),
        "card3" => (Play::Rule(card3_rule), "strategy card, two-player line with E3: stay at 25/25/25/27/36, endgame rules (margin 20, E3 at 20)"),
        _ => (Play::Optimal, "optimal play"),
    }
}

/// sim duel [--rule optimal|proven|card|card2|card3] [--hint 0|1] [--threads N (default every core; 0 = spread)] [--stop SUM] [--fresh 1] [--bench 1]
///
/// With a rule, Newton starts from the saved optimal-play values (`duel/optimal.bin` in
/// the cache) when they exist, unless `--hint 0`.
pub fn duel(o: &HashMap<String, String>) {
    let rules = DuelRules::standard();
    if opt(o, "bench", 0u32) == 1 {
        // Round solves per second with `workers` solves side by side, each spread over
        // every core, or (`--seq 1`) each on its own thread.
        let workers = opt(o, "workers", 1usize);
        let seq = opt(o, "seq", 0u32) == 1;
        let mut ds: Vec<Duel> = (0..workers).map(|_| Duel::new(rules.clone())).collect();
        let w = ds[0].width;
        let u: Vec<Vs> = (0..w * w).map(|i| Vs { v: ((i * 7919) % 1009) as f64 / 1008.0, s: (i == 0) as u32 as f64 }).collect();
        let reps = opt(o, "reps", 6usize);
        let t = Instant::now();
        let v: Vec<f64> = if seq {
            std::thread::scope(|sc| {
                let hs: Vec<_> = ds
                    .iter_mut()
                    .map(|d| {
                        d.set_spread(false);
                        let u = &u;
                        sc.spawn(move || (0..reps).map(|_| d.round(u, Play::Optimal, Play::Optimal, (0, 0)).v).sum::<f64>())
                    })
                    .collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            })
        } else {
            ds.par_iter_mut().map(|d| (0..reps).map(|_| d.round(&u, Play::Optimal, Play::Optimal, (0, 0)).v).sum()).collect()
        };
        let n = workers * reps;
        println!(
            "{workers} at once{}: {n} round solves in {:.1?}, {:.3} s per solve (check {:.9})",
            if seq { ", one thread each" } else { ", each over every core" },
            t.elapsed(),
            t.elapsed().as_secs_f64() / n as f64,
            v[0] / reps as f64
        );
        return;
    }
    let name = o.get("rule").map(String::as_str).unwrap_or("optimal");
    let (play, label) = rule_play(name);
    println!("Two-player numbers-only game, fresh deck each round, target {}: X = {label}, Y = optimal play", rules.target);
    let dir = cache_root(o).join("duel");
    let t2 = (rules.target * rules.target) as usize;
    let hint: Option<Vec<f64>> = if name != "optimal" && opt(o, "hint", 1u32) == 1 {
        std::fs::read(dir.join("optimal.bin")).ok().filter(|b| b.len() == 16 * t2).map(|b| {
            b[..8 * t2].as_chunks::<8>().0.iter().map(|c| f64::from_le_bytes(*c)).collect()
        })
    } else {
        None
    };
    // Checkpoint every ten diagonals; a later run of the same rule carries on from it
    // (bit-identical values) unless --fresh 1.
    let partial = dir.join(format!("{name}.partial"));
    let saved: Option<(u32, Vec<f64>, Vec<f64>)> = if opt(o, "fresh", 0u32) == 1 {
        None
    } else {
        std::fs::read(&partial).ok().filter(|b| b.len() == 8 + 16 * t2).filter(|b| b[4..8] == rules.target.to_le_bytes()).map(|b| {
            let vals: Vec<f64> = b[8..].as_chunks::<8>().0.iter().map(|c| f64::from_le_bytes(*c)).collect();
            (u32::from_le_bytes(b[..4].try_into().unwrap()), vals[..t2].to_vec(), vals[t2..].to_vec())
        })
    };
    let target = rules.target;
    let save = |next: u32, f: &[f64], s: &[f64]| {
        let mut b = Vec::with_capacity(8 + 16 * t2);
        b.extend(next.to_le_bytes());
        b.extend(target.to_le_bytes());
        b.extend(f.iter().chain(s).flat_map(|v| v.to_le_bytes()));
        let tmp = partial.with_extension("partial.tmp");
        let _ = std::fs::create_dir_all(&dir);
        if std::fs::write(&tmp, b).and_then(|()| std::fs::rename(&tmp, &partial)).is_err() {
            println!("  (could not write checkpoint {})", partial.display());
        }
    };
    let resume = saved.as_ref().map(|(n, f, s)| Resume { first: f, second: s, next_sum: *n });
    if let Some(r) = resume {
        println!("carrying on from the checkpoint in {}: next sum {}", partial.display(), r.next_sum);
    }
    let opts = SolveOpts {
        hint: hint.as_deref(),
        threads: opt(o, "threads", std::thread::available_parallelism().map_or(1, |n| n.get())),
        lowest_sum: opt(o, "stop", 0u32),
        resume,
        checkpoint: Some(&save),
    };
    let sched = if opts.threads == 0 {
        format!("{SMALL_WORKERS} pairs at once, each round over every core")
    } else {
        format!("{} pairs at once, one round per thread", opts.threads)
    };
    println!("Newton starts from {}; {sched}", if opts.hint.is_some() { "the optimal-play values" } else { "the neighbouring values" });
    let t = Instant::now();
    let g = solve_game_with(rules, play, Play::Optimal, &opts, &mut |s| println!("{s}"));
    println!("solved in {:.0?}", t.elapsed());
    if opts.lowest_sum > 0 {
        return;
    }
    let _ = std::fs::remove_file(&partial);
    println!("X acts first in round 1: X wins {:.6}%", 100.0 * g.x_first(0, 0));
    println!("Y acts first in round 1: X wins {:.6}%", 100.0 * (1.0 - g.y_first(0, 0)));
    println!("X's share over both starts: {:.6}%", 100.0 * g.x_share());
    println!("chance that the player acting first this round wins (rows: their total, columns: the dealer's):");
    let pts = [0u32, 50, 100, 150, 180, 190, 195, 199];
    print!("      ");
    for b in pts {
        print!("{b:>8}");
    }
    println!();
    for a in pts {
        print!("{a:>6}");
        for b in pts {
            print!("{:>7.2}%", 100.0 * g.x_first(a, b));
        }
        println!();
    }
    let _ = std::fs::create_dir_all(&dir);
    let bytes: Vec<u8> = g.first.iter().chain(&g.second).flat_map(|v| v.to_le_bytes()).collect();
    let path = dir.join(format!("{name}.bin"));
    match std::fs::write(&path, bytes) {
        Ok(()) => println!("saved values to {}", path.display()),
        Err(e) => println!("could not save {}: {e}", path.display()),
    }
}

// ---- solo variant -------------------------------------------------------------------

use std::sync::Arc;

use rayon::prelude::*;
use sim_engine::{Config, DecisionTable, ParamStrategy, Strategy, StrategySpec, play_game};
use sim_strategies::solo::{self as solo_mod, SoloDeck, SoloPolicy, SoloRound};

/// Mean and standard error of the number of rounds to the target in real solo games
/// (deck kept between rounds).
fn simulate_solo<S: Strategy + Clone + Send + Sync>(s: &S, target: u32, games: u64) -> (f64, f64) {
    let cfg = Config { target, ..Config::new(1) };
    let (sum, sq) = (0..games)
        .into_par_iter()
        .map(|g| {
            let mut st = [s.clone()];
            let r = play_game(cfg, 0x50_10, g, &mut st, &mut ()).rounds as f64;
            (r, r * r)
        })
        .reduce(|| (0.0, 0.0), |a, b| (a.0 + b.0, a.1 + b.1));
    let n = games as f64;
    let mean = sum / n;
    (mean, ((sq / n - mean * mean) / n).sqrt())
}

/// Smallest number total at which `tables[t]` stays with `k` numbers 0..k-1 replaced by
/// the hand {1, .., k} shifted up: a readable summary of a policy. Returns None if it
/// always hits.
fn stay_point(tables: &[DecisionTable], t: usize, k: usize) -> Option<u32> {
    // Hands of k distinct numbers, no modifiers, no Second Chance; the smallest sum at
    // which at least half of them stay.
    let hands: Vec<u16> = (0..1u16 << 13).filter(|n| n.count_ones() as usize == k).collect();
    let mut by_sum: HashMap<u32, (u32, u32)> = HashMap::new();
    for &n in &hands {
        let s: u32 = (0..13).filter(|c| n >> c & 1 == 1).sum();
        let e = by_sum.entry(s).or_default();
        e.1 += 1;
        if !tables[t].hit(n as u32) {
            e.0 += 1;
        }
    }
    let mut sums: Vec<u32> = by_sum.keys().copied().collect();
    sums.sort_unstable();
    sums.into_iter().find(|s| {
        let (stay, all) = by_sum[s];
        2 * stay >= all
    })
}

/// sim solo [--target 200] [--games 1000000] [--search 1]
pub fn solo(o: &HashMap<String, String>) {
    let target = opt(o, "target", 200u32);
    let games = opt(o, "games", 1_000_000u64);
    let t0 = Instant::now();
    let mut round = SoloRound::new(SoloDeck::full());
    println!("Solo variant, target {target}. Model S: {} positions per pass.", round.positions());
    let mut game = sim_strategies::solo::solve_game(&mut round, target, None, &mut |done, passes| {
        if done % 50 == 0 {
            println!("  {done} totals, {passes} passes, {:.0?}", t0.elapsed());
        }
    });
    let tables: Arc<Vec<DecisionTable>> =
        Arc::new(std::mem::take(&mut game.tables).into_iter().map(|bits| DecisionTable { bits }).collect());
    println!("solved in {:.0?}", t0.elapsed());
    println!("optimal: {:.6} rounds from 0 (Model S)", game.rounds[0]);
    print!("expected rounds left from total:");
    for t in [0usize, 50, 100, 150, 175, 190, 199] {
        if t < target as usize {
            print!("  {t}: {:.4}", game.rounds[t]);
        }
    }
    println!();
    println!("chance of a scoreless round at 0: {:.4}%", 100.0 * game.scoreless[0]);
    println!("optimal stay point (sum at which most hands of k numbers stay, no modifiers):");
    for t in [0usize, 50, 100, 150, 170, 180, 190] {
        if t < target as usize {
            let pts: Vec<String> =
                (2..=6).map(|k| stay_point(&tables, t, k).map_or("hit".into(), |s| s.to_string())).collect();
            println!("  total {t:>3}: k=2..6 -> {}", pts.join(" / "));
        }
    }

    // Simple rules: searched by simulating the real game (GPU if available), then valued
    // exactly in Model S.
    let param = |stay_at: [u8; 6]| ParamStrategy { stay_at, sc_hit: true, endgame: true, chase: false, ..ParamStrategy::default() };
    let mut rows: Vec<(String, StrategySpec)> = vec![
        ("Stay at 25 (hit with Second Chance, bank at target)".into(), StrategySpec::Param(param([255, 25, 25, 25, 25, 25]))),
        ("Strategy card thresholds 25/27/29/31/40".into(), StrategySpec::Param(param([255, 25, 27, 29, 31, 40]))),
    ];
    if opt(o, "search", 1u32) == 1 {
        let gpu = crate::open_gpu(o);
        let run = crate::runner(&gpu);
        let cfg = Config { target, ..Config::new(1) };
        let search_games = opt(o, "search-games", if run.is_gpu() { 4_000_000u64 } else { 200_000 });
        let mean = |p: ParamStrategy, seed: u32| {
            let st = run.run(cfg, &[AnyStrategy::from(StrategySpec::Param(p))], seed, 0, search_games);
            st.rounds as f64 / st.games as f64
        };
        println!("rule search by simulation ({search_games} real games per candidate, same deals):");
        let mut best_single = (f64::MAX, 0u8);
        for s in 18u8..=34 {
            let r = mean(param([255, s, s, s, s, s]), 0x50_11);
            println!("  stay at {s}: {r:.4} rounds");
            if r < best_single.0 {
                best_single = (r, s);
            }
        }
        let mut cur = param([255, best_single.1, best_single.1, best_single.1, best_single.1, best_single.1]);
        let mut cur_r = best_single.0;
        for pass in 0..4 {
            let mut improved = false;
            for k in 1..6 {
                for delta in [-4i32, -2, -1, 1, 2, 4, 8] {
                    let v = cur.stay_at[k] as i32 + delta;
                    if !(10..=80).contains(&v) {
                        continue;
                    }
                    let mut cand = cur;
                    cand.stay_at[k] = v as u8;
                    let r = mean(cand, 0x50_11);
                    if r < cur_r - 0.0005 {
                        cur = cand;
                        cur_r = r;
                        improved = true;
                    }
                }
            }
            println!("  pass {}: per-count thresholds {:?}: {cur_r:.4}", pass + 1, &cur.stay_at[1..]);
            if !improved {
                break;
            }
        }
        let s = best_single.1;
        rows.push((format!("Best single threshold, stay at {s}"), StrategySpec::Param(param([255, s, s, s, s, s]))));
        rows.push((format!("Best per-count thresholds {:?}", &cur.stay_at[1..]), StrategySpec::Param(cur)));
    }
    println!();
    println!("{:<56} {:>12} {:>20}", "strategy", "Model S", "real game (sim)");
    let (m, se) = simulate_solo(&SoloPolicy { tables: tables.clone() }, target, games);
    println!("{:<56} {:>12.5} {:>12.4} +- {:.4}", "Optimal for Model S, by total and hand", game.rounds[0], m, se);
    for (name, s) in rows {
        let exact = solo_mod::evaluate(&mut round, target, &s).rounds[0];
        let (m, se) = simulate_solo(&s, target, games);
        println!("{name:<56} {exact:>12.5} {m:>12.4} +- {se:.4}");
    }
    println!("(simulation: {games} games each, deck kept between rounds as in the real game)");
    println!("total time {:.0?}", t0.elapsed());
}

// ---- exploitability of the strategy card --------------------------------------------

use sim_strategies::library::format_param;
use sim_strategies::search::{SearchOptions, param_share, tune};
use sim_strategies::smart::Rollouts;
use sim_strategies::{AnyStrategy, Both, Choice, HazardMeter, Runner, Smart, WinModel, WinRecorder, observe, rotated_share};

/// sim exploit [--players 4] [--games 1000000] [--cpu-games 20000] [--search-games N] [--card final|tuned]
///
/// How far can the best strategies we can build beat a table playing the paper's
/// heuristic (or, with `--card tuned`, the rules tuned before E3 was found)?
/// Everything that learns from its opponents (hazards, win chances, rollouts, the rule
/// search) is rebuilt against the card field.
pub fn exploit(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 1_000_000u64);
    let cpu_games = opt(o, "cpu-games", 20_000u64);
    let seed = opt(o, "seed", 0xe1u32);
    let cfg = Config::new(players);
    let gpu = crate::open_gpu(o);
    let run = crate::runner(&gpu);
    let lib = crate::library(o, players, run);
    let card = if o.get("card").is_some_and(|c| c == "tuned") { lib.tuned } else { intermediate(players) };
    let card_spec = StrategySpec::Param(card);
    let field: AnyStrategy = card_spec.clone().into();
    println!("{players} players: one seat against {} x the strategy card ({})", players - 1, format_param(&card));
    let gpu_games = if run.is_gpu() { games } else { cpu_games * 4 };
    let device = if run.is_gpu() { "GPU" } else { "CPU" };

    // Opponent model measured against the card field.
    let t = Instant::now();
    let obs_games = (4_000_000 / players as u64).clamp(100_000, 1_000_000);
    let Both(meter, rec) = observe(cfg, &vec![field.clone(); players], 0x5eed_00e1, 0, obs_games, || {
        Both(HazardMeter::default(), WinRecorder::new(cfg.target))
    });
    let hazards = Arc::new(meter.table(players));
    let win_model = Arc::new(WinModel::from_recorder(&rec, players));
    println!("hazards and win model measured over {obs_games} card-field games ({:.0?})", t.elapsed());
    print!("{}", hazards.report());

    // Best rule set against the card field.
    let t = Instant::now();
    let mut opts = SearchOptions::thorough(run);
    opts.games = opt(o, "search-games", opts.games);
    let (br, _) = tune(run, cfg, card, &field, &opts, &mut |m| println!("  {m}"));
    println!("best-response rules: {} ({:.0?})", format_param(&br), t.elapsed());

    println!("\n  {:<46} {:>8} {:>7}  {:>8}  {:>10}  device", "strategy vs card field", "share", "vs fair", "", "games");
    let fresh = seed ^ 0x5a5a;
    let rows: Vec<(String, AnyStrategy)> = vec![
        ("The card itself".into(), field.clone()),
        ("Optimal table".into(), lib.strategy(Choice::Optimal, 0.5)),
        ("Win-aware tables (built vs table field)".into(), lib.strategy(Choice::WinAware, 0.5)),
        ("Card-counting thresholds".into(), lib.strategy(Choice::Counting, 0.5)),
        (format!("Best-response rules ({})", crate::short_param(&br)), StrategySpec::Param(br).into()),
    ];
    for (name, s) in rows {
        let share = rotated_share(run, cfg, &s, &field, fresh, gpu_games);
        crate::share_row(&name, share, gpu_games * players as u64, players, device);
    }
    let v = param_share(run, cfg, &br, &field, fresh ^ 1, gpu_games);
    crate::share_row("Best-response rules (second set of deals)", v, gpu_games * players as u64, players, device);
    if cpu_games == 0 {
        return;
    }
    println!("  CPU only (exact solver every decision):");
    let rollouts = Rollouts { field: card_spec.clone(), me: StrategySpec::Param(br), games: 8000, within: 50 };
    let smart: [(&str, Smart); 3] = [
        ("Smart, built vs table field (no rollouts)", lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods()),
        (
            "Smart, built vs card field (no rollouts)",
            Smart::new(true, Some(hazards.clone()), Some(win_model.clone()), true).with_self_flip(0.5).with_exact_mods(),
        ),
        (
            "Smart, built vs card field, card-field rollouts",
            Smart::new(true, Some(hazards.clone()), Some(win_model.clone()), true)
                .with_self_flip(0.5)
                .with_exact_mods()
                .with_rollouts(rollouts),
        ),
    ];
    for (name, s) in smart {
        let t = Instant::now();
        let share = rotated_share(Runner::Cpu, cfg, &s.into(), &field, fresh, cpu_games);
        crate::share_row(name, share, cpu_games * players as u64, players, &format!("CPU {:.0?}", t.elapsed()));
    }
}

// ---- self-play with learned value functions -----------------------------------------

use sim_engine::{Targeting, WinTables};
use sim_strategies::library::build_win_tables;
use sim_strategies::selfplay::{SampleRecorder, ValueNet, table_log_loss};

/// sim selfplay [--players 4] [--iters 6] [--games 1000000] [--cpu-games 20000] [--net-games 300000]
///
/// Self-play: measure the win table from games where everyone plays the current
/// win-aware tables, solve new tables from it, repeat. Then train a value network on
/// the final field's games and measure how far the final field can be beaten.
pub fn selfplay(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let iters = opt(o, "iters", 6usize);
    let games = opt(o, "games", 1_000_000u64);
    let cpu_games = opt(o, "cpu-games", 20_000u64);
    let net_games = opt(o, "net-games", 300_000u64);
    let seed = opt(o, "seed", 0x5e1fu32);
    let cfg = Config::new(players);
    let gpu = crate::open_gpu(o);
    let run = crate::runner(&gpu);
    let lib = crate::library(o, players, run);
    let gpu_games = if run.is_gpu() { games } else { cpu_games * 4 };
    let device = if run.is_gpu() { "GPU" } else { "CPU" };
    let spec = |t: &Arc<WinTables>| -> AnyStrategy { StrategySpec::WinTable { tables: t.clone(), targeting: Targeting::SENSIBLE }.into() };
    let obs_games = (4_000_000 / players as u64).clamp(100_000, 1_000_000);

    println!("{players} players. Self-play of win-aware tables ({obs_games} games per measurement).");
    println!("iteration 0: tables solved from the win table measured in the optimal-table field");
    let mut model = (*lib.win_model).clone();
    let mut hazards = lib.hazards.clone();
    let mut tables = lib.win_tables.clone();
    let first_tables = tables.clone();
    for k in 1..=iters {
        let t = Instant::now();
        let field = spec(&tables);
        let Both(meter, rec) = observe(cfg, &vec![field.clone(); players], seed + k as u32, 0, obs_games, || {
            Both(HazardMeter::default(), WinRecorder::new(cfg.target))
        });
        let new_model = WinModel::from_recorder(&rec, players);
        let new_hz = Arc::new(meter.table(players));
        let (mut max_d, mut sum_d) = (0.0f64, 0.0f64);
        for (a, b) in new_model.p.iter().zip(&model.p) {
            max_d = max_d.max((a - b).abs());
            sum_d += (a - b).abs();
        }
        let new_tables = Arc::new(build_win_tables(&new_model, new_hz.average, cfg.decks));
        let differ = new_tables.bits.iter().zip(&tables.bits).map(|(a, b)| (a ^ b).count_ones() as u64).sum::<u64>();
        let share = rotated_share(run, cfg, &spec(&new_tables), &field, seed ^ 0x77 ^ k as u32, gpu_games);
        println!(
            "iteration {k}: win table change max {:.4} mean {:.5}; {differ} table decisions changed; new tables vs old field {:.2}% ({:.0?})",
            max_d,
            sum_d / model.p.len() as f64,
            share * 100.0,
            t.elapsed()
        );
        model = new_model;
        hazards = new_hz;
        tables = new_tables;
    }
    let field = spec(&tables);
    let card: AnyStrategy = StrategySpec::Param(lib.tuned).into();
    let table_field = lib.baseline();

    println!("\n  {:<46} {:>8} {:>7}  {:>8}  {:>10}  device", "strategy (one seat) vs field", "share", "vs fair", "", "games");
    let fresh = seed ^ 0xf00d;
    let rows: Vec<(String, &AnyStrategy, &AnyStrategy)> = vec![
        ("self-play tables vs self-play field".into(), &field, &field),
        ("self-play tables vs optimal-table field".into(), &field, &table_field),
        ("self-play tables vs card field".into(), &field, &card),
        ("card vs self-play field".into(), &card, &field),
        ("optimal table vs self-play field".into(), &table_field, &field),
    ];
    for (name, s, f) in rows {
        let share = rotated_share(run, cfg, s, f, fresh, gpu_games);
        crate::share_row(&name, share, gpu_games * players as u64, players, device);
    }
    let first = spec(&first_tables);
    let share = rotated_share(run, cfg, &first, &field, fresh, gpu_games);
    crate::share_row("iteration-0 tables vs self-play field", share, gpu_games * players as u64, players, device);

    // Best rule set against the self-play field.
    let t = Instant::now();
    let opts = SearchOptions::thorough(run);
    let (br, _) = tune(run, cfg, lib.tuned, &field, &opts, &mut |_| {});
    let v = param_share(run, cfg, &br, &field, fresh ^ 3, gpu_games);
    crate::share_row(&format!("best-response rules {}", crate::short_param(&br)), v, gpu_games * players as u64, players, device);
    println!("  (rule search {:.0?}: {})", t.elapsed(), format_param(&br));

    // Value network on the final field's games.
    let t = Instant::now();
    let rec = observe(cfg, &vec![field.clone(); players], seed ^ 0xbeef, 0, net_games, SampleRecorder::default);
    let mut samples = rec.samples;
    let test: Vec<_> = samples.iter().copied().enumerate().filter(|(i, _)| i % 10 == 0).map(|(_, s)| s).collect();
    let mut k = 0;
    samples.retain(|_| {
        k += 1;
        (k - 1) % 10 != 0
    });
    println!("\nvalue network: {} training and {} test snapshots from {net_games} self-play games", samples.len(), test.len());
    let net = ValueNet::train(cfg.target, &samples, 4, 11, &mut |m| println!("  {m}"));
    let base: f64 = test.iter().map(|s| s.win as f64).sum::<f64>() / test.len() as f64;
    let const_loss = -(base * base.ln() + (1.0 - base) * (1.0 - base).ln());
    println!(
        "  test log loss: constant {:.5}, win table (you, best opponent) {:.5}, network (you, three best opponents) {:.5}  ({:.0?})",
        const_loss,
        table_log_loss(&model, &test),
        net.log_loss(&test),
        t.elapsed()
    );
    let dir = cache_root(o).join("selfplay");
    let _ = std::fs::create_dir_all(&dir);
    let _ = std::fs::write(dir.join(format!("net_p{players}.bin")), net.to_bytes());
    let net = Arc::new(net);
    for (a, b, c) in [(120.0, 150.0, 30.0), (120.0, 150.0, 140.0), (180.0, 185.0, 20.0), (180.0, 185.0, 184.0)] {
        println!(
            "  you {a:.0}, others {b:.0} and {c:.0} (and 0): network {:.3}, win table {:.3}",
            net.value(a, &[b, c, 0.0]),
            model.value(a, b)
        );
    }
    if cpu_games == 0 {
        return;
    }
    println!("\n  CPU only (exact solver every decision), against the self-play field:");
    let smart: [(&str, Smart); 3] = [
        (
            "Smart, win table from self-play field",
            Smart::new(true, Some(hazards.clone()), Some(Arc::new(model.clone())), true).with_self_flip(0.5).with_exact_mods(),
        ),
        (
            "Smart, value network",
            Smart::new(true, Some(hazards.clone()), Some(Arc::new(model.clone())), true)
                .with_self_flip(0.5)
                .with_exact_mods()
                .with_net(net.clone()),
        ),
        (
            "Smart, value network + rollouts vs self-play field",
            Smart::new(true, Some(hazards.clone()), Some(Arc::new(model.clone())), true)
                .with_self_flip(0.5)
                .with_exact_mods()
                .with_net(net.clone())
                .with_rollouts(Rollouts {
                    field: StrategySpec::WinTable { tables: tables.clone(), targeting: Targeting::SENSIBLE },
                    me: StrategySpec::Param(br),
                    games: 8000,
                    within: 50,
                }),
        ),
    ];
    for (name, s) in smart {
        let t = Instant::now();
        let share = rotated_share(Runner::Cpu, cfg, &s.into(), &field, fresh, cpu_games);
        crate::share_row(name, share, cpu_games * players as u64, players, &format!("CPU {:.0?}", t.elapsed()));
    }
}

// ---- exact endgame search -----------------------------------------------------------

use sim_strategies::endgame::{AGREED, COMPARE, COMPARED, ExactEndgame, GAVE_UP, SOLVED};

/// sim endgame [--players 4] [--cpu-games 20000] [--budget 50000] [--rollouts 1]
///
/// The best computer strategy with its endgame rollouts, against the same with the
/// rest of the round searched exactly first (rollouts only when the search is too big).
pub fn endgame(o: &HashMap<String, String>) {
    use std::sync::atomic::Ordering;
    let players = opt(o, "players", 4usize);
    let cpu_games = opt(o, "cpu-games", 20_000u64);
    let budget = opt(o, "budget", 50_000usize);
    let seed = opt(o, "seed", 7u32);
    let cfg = Config::new(players);
    let gpu = crate::open_gpu(o);
    let run = crate::runner(&gpu);
    let lib = crate::library(o, players, run);
    let field = lib.baseline();
    let exact = ExactEndgame { field: lib.rollouts(8000, 50).field, me: StrategySpec::Param(lib.tuned), budget };
    let base = lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods();
    let mut rows: Vec<(String, Smart)> = vec![(format!("Smart + exact endgame ({budget} positions), no rollouts"), base.clone().with_exact_endgame(exact.clone()))];
    if opt(o, "rollouts", 1u32) == 1 {
        rows.insert(0, ("Smart + endgame rollouts".into(), base.clone().with_rollouts(lib.rollouts(8000, 50))));
        rows.push((
            format!("Smart + exact endgame ({budget}), rollouts when too big"),
            base.clone().with_exact_endgame(exact).with_rollouts(lib.rollouts(8000, 50)),
        ));
    }
    println!("{players} players, one seat against {} x optimal table; same deals for every row", players - 1);
    COMPARE.store(opt(o, "agree", 1u32) == 1, Ordering::Relaxed);
    for (name, s) in rows {
        for c in [&SOLVED, &GAVE_UP, &COMPARED, &AGREED] {
            c.store(0, Ordering::Relaxed);
        }
        let t = Instant::now();
        let share = rotated_share(Runner::Cpu, cfg, &s.into(), &field, seed, cpu_games);
        let (a, b) = (SOLVED.load(Ordering::Relaxed), GAVE_UP.load(Ordering::Relaxed));
        crate::share_row(&name, share, cpu_games * players as u64, players, &format!("CPU {:.0?}", t.elapsed()));
        if a + b > 0 {
            println!("      endgame decisions searched exactly: {a} of {} ({:.1}%)", a + b, 100.0 * a as f64 / (a + b) as f64);
        }
        let (c, g) = (COMPARED.load(Ordering::Relaxed), AGREED.load(Ordering::Relaxed));
        if c > 0 {
            println!("      rollouts chose the exact answer in {g} of {c} of those decisions ({:.1}%)", 100.0 * g as f64 / c as f64);
        }
    }
}

// ---- one card for every player count? -----------------------------------------------

pub use sim_strategies::levels::{card_for, four_player_card, four_player_card_e3, intermediate};

/// sim cards [--players 2,3,4,5,6,7,8] [--games 1000000]
///
/// The four-player strategy card, "stay at 25" and each count's own tuned rules, one
/// seat against the optimal-table field, at every player count.
pub fn cards(o: &HashMap<String, String>) {
    let list: Vec<usize> = o
        .get("players")
        .map(|s| s.split(',').filter_map(|x| x.trim().parse().ok()).collect())
        .unwrap_or_else(|| (2..=8).collect());
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 0xca7du32);
    let gpu = crate::open_gpu(o);
    let run = crate::runner(&gpu);
    let device = if run.is_gpu() { "GPU" } else { "CPU" };
    let card = four_player_card();
    println!("The four-player strategy card at each player count, one seat against the optimal-table field.");
    for players in list {
        let cfg = Config::new(players);
        let lib = crate::library(o, players, run);
        let field = lib.baseline();
        println!("\n{players} players (fair share {:.2}%):", 100.0 / players as f64);
        let rows: Vec<(String, AnyStrategy)> = vec![
            ("Stay at 25 (+SC, endgame, sensible targets)".into(), lib.strategy(Choice::StayAt25, 0.5)),
            ("Four-player strategy card".into(), StrategySpec::Param(card).into()),
            ("Four-player strategy card + E3 (within 20)".into(), StrategySpec::Param(four_player_card_e3(20)).into()),
            ("The heuristic".into(), StrategySpec::Param(intermediate(players)).into()),
            (format!("Tuned for {players} ({})", crate::short_param(&lib.tuned)), StrategySpec::Param(lib.tuned).into()),
        ];
        for (name, s) in rows {
            let share = rotated_share(run, cfg, &s, &field, seed, games);
            crate::share_row(&name, share, games * players as u64, players, device);
        }
        println!("  tuned: {}", format_param(&lib.tuned));
    }
}
