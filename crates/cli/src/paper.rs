//! The paper's main tables, all for one set of rules: the heuristic
//! (`sim_strategies::levels::intermediate`).
//!
//! sim paper [--part ladder|ablate|players|last|playout|modifiers|all] [--players 4] [--games 4000000] [--seed 41]
//!     ladder   one seat against the round-optimal field, from one-round rules up to the
//!              heuristic, one rule added at a time
//!     ablate   the heuristic with one rule taken away or replaced
//!     players  the heuristic and single thresholds with two to eight players
//!     last     what it is worth to play differently once nobody else is in the round, when a
//!              Freeze or Flip Three you draw must go on yourself (CPU; --cpu-games 100000
//!              for the solver; not part of `all`)
//!     playout  the strongest policy against one that plays out every decision, not only those
//!              near the end (CPU, hours; --cpu-games 100000 --rollouts 8000 --seed 7; not
//!              part of `all`)
//!     modifiers  how often tracking the modifiers left in the deck changes a decision to stop
//!              (CPU; --cpu-games 20000; not part of `all`)
//! Every row of a part is played on the same deals, so the differences between rows are
//! more precise than the rows themselves.

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

use sim_engine::{Card, Config, ParamStrategy, Rng, State, Strategy, StrategySpec, TargetRule, Targeting, play_game, run_parallel};
use sim_strategies::levels::{intermediate, simple};
use sim_strategies::smart::Smart;
use sim_strategies::{AnyStrategy, Choice, rotated_share, seat_share, win_share};

use crate::{library, lookahead_table, numbers_only_table, open_gpu, opt, runner, share_row};

fn spec(p: ParamStrategy) -> AnyStrategy {
    StrategySpec::Param(p).into()
}

/// Thresholds for 2 to 6 numbers with free hits and sensible targets, no endgame rules.
fn plain(stay_at: [u8; 5]) -> ParamStrategy {
    let [a, b, c, d, e] = stay_at;
    ParamStrategy { stay_at: [255, a, b, c, d, e], endgame: false, chase: false, ..ParamStrategy::default() }
}

/// The same with endgame rules E1 (no margin) and E2.
fn with_end(p: ParamStrategy) -> ParamStrategy {
    ParamStrategy { endgame: true, chase: true, ..p }
}

const POINTS: [u8; 5] = [23, 24, 25, 27, 35];
const STEEP: [u8; 5] = [255, 27, 29, 31, 40];

pub fn paper(o: &HashMap<String, String>) {
    let part = o.get("part").map_or("all", String::as_str);
    if part == "last" {
        return last(o);
    }
    if part == "playout" {
        return playout(o);
    }
    if part == "modifiers" {
        return modifiers(o);
    }
    for (name, f) in [("ladder", ladder as fn(&HashMap<String, String>)), ("ablate", ablate), ("players", players)] {
        if part == name || part == "all" {
            f(o);
        }
    }
}

/// Plays `base`, but `alone` once nobody else is in the round.
#[derive(Clone)]
struct LastIn {
    base: AnyStrategy,
    alone: Option<AnyStrategy>,
    count: Option<Arc<[AtomicU64; 2]>>,
}

impl Strategy for LastIn {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let last = st.active_mask() & !(1u64 << seat) == 0;
        if let Some(c) = &self.count {
            c[0].fetch_add(1, Relaxed);
            c[1].fetch_add(last as u64, Relaxed);
        }
        match &mut self.alone {
            Some(a) if last => a.hit(st, seat, rng),
            _ => self.base.hit(st, seat, rng),
        }
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.base.target(st, seat, card, candidates, rng)
    }
}

fn last(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 4_000_000u64);
    let cpu_games = opt(o, "cpu-games", 100_000u64);
    let seed = opt(o, "seed", 41u32) ^ 0x300;
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    let h = intermediate(n);
    let share = |s: &LastIn, field: &AnyStrategy, games: u64| {
        let field = LastIn { base: field.clone(), alone: None, count: None };
        (0..n).map(|r| {
            let mut strats = vec![field.clone(); n];
            strats[r] = s.clone();
            win_share(&run_parallel(cfg, &strats, seed, r as u64 * games, games, 0), r)
        }).sum::<f64>() / n as f64
    };
    let shifted = |d: i32| ParamStrategy { stay_at: h.stay_at.map(|v| if v == 255 { v } else { (v as i32 + d) as u8 }), ..h };
    let count = Arc::new([AtomicU64::new(0), AtomicU64::new(0)]);
    share(&LastIn { base: spec(h), alone: None, count: Some(count.clone()) }, &lib.baseline(), 50_000);
    let [all, alone] = [count[0].load(Relaxed), count[1].load(Relaxed)];
    println!("\nLast in: {n} players. Once nobody else is in the round, a Freeze or Flip Three must go on yourself.");
    println!("The heuristic decides alone in {:.1}% of its hit/stay decisions.", 100.0 * alone as f64 / all as f64);
    for (field, name) in [(lib.baseline(), "round-optimal"), (spec(h), "heuristic")] {
        println!("\n  one seat against {} {name} opponents ({games} games per seat, same deals, CPU)", n - 1);
        let base = share(&LastIn { base: spec(h), alone: None, count: None }, &field, games);
        share_row("The heuristic", base, games * n as u64, n, "");
        let mut rows: Vec<(String, ParamStrategy)> = [-4, -3, -2, -1, 1, 2].iter().map(|&d| (format!("  alone: thresholds {d:+}"), shifted(d))).collect();
        rows.push(("  alone: no free hits with a Second Chance".into(), ParamStrategy { sc_hit: false, ..h }));
        for (label, p) in rows {
            let s = share(&LastIn { base: spec(h), alone: Some(spec(p)), count: None }, &field, games);
            share_row(&label, s, games * n as u64, n, &format!("change {:+.3}", 100.0 * (s - base)));
        }
    }
    if cpu_games > 0 {
        let solver = lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods();
        println!("\n  the strongest policy without playing out the end, round-optimal opponents ({cpu_games} games per seat, same deals)");
        let mut base = None;
        for (label, s) in [("blank cards", solver.clone()), ("forced on yourself when alone", solver.with_forced_self())] {
            let v = share(&LastIn { base: s.into(), alone: None, count: None }, &lib.baseline(), cpu_games);
            let b = *base.get_or_insert(v);
            share_row(label, v, cpu_games * n as u64, n, &format!("change {:+.3}", 100.0 * (v - b)));
        }
    }
}

/// The strongest policy and the same policy playing out every decision, on the same deals as
/// `sim compare --only-smart 7`.
fn playout(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "cpu-games", 100_000u64);
    let rollouts = opt(o, "rollouts", 8000u32);
    let seed = opt(o, "seed", 7u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    let field = lib.baseline();
    let solver = lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods();
    let near: AnyStrategy = solver.clone().with_rollouts(lib.rollouts(8000, 50)).into();
    let all: AnyStrategy = solver.with_rollouts(lib.rollouts(rollouts, cfg.target)).into();
    println!("\nPlaying out: {n} players, one seat against {} round-optimal opponents ({games} games per seat, same deals, CPU)", n - 1);
    // Sums of the two shares, of their difference and of its square.
    let mut sum = [0.0f64; 4];
    let batch = 500.min(games);
    let mut done = 0u64;
    while done < games {
        let size = batch.min(games - done);
        let next = AtomicU64::new(0);
        let parts: Vec<[f64; 4]> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..std::thread::available_parallelism().map_or(1, |t| t.get()))
                .map(|_| {
                    sc.spawn(|| {
                        let mut s = [0.0f64; 4];
                        loop {
                            let i = next.fetch_add(1, Relaxed);
                            if i >= size * n as u64 {
                                return s;
                            }
                            let seat = (i % n as u64) as usize;
                            let game = seat as u64 * games + done + i / n as u64;
                            let share = |me: &AnyStrategy| {
                                let mut strats = vec![field.clone(); n];
                                strats[seat] = me.clone();
                                seat_share(play_game(cfg, seed, game, &mut strats, &mut ()).winners, seat)
                            };
                            let (a, b) = (share(&near), share(&all));
                            for (x, v) in s.iter_mut().zip([a, b, b - a, (b - a) * (b - a)]) {
                                *x += v;
                            }
                        }
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for s in parts {
            sum.iter_mut().zip(s).for_each(|(x, v)| *x += v);
        }
        done += size;
        let total = (done * n as u64) as f64;
        let d = sum[2] / total;
        let half = 1.96 * ((sum[3] / total - d * d) / total).sqrt();
        eprintln!("{done} games per seat: {:.2}% {:.2}%, difference {:+.2} +/-{:.2}", 100.0 * sum[0] / total, 100.0 * sum[1] / total, 100.0 * d, 100.0 * half);
        if done == games {
            share_row("the strongest policy: played out near the end", sum[0] / total, games * n as u64, n, "");
            share_row(&format!("every decision played out, up to {rollouts} times"), sum[1] / total, games * n as u64, n, "");
            println!("  difference {:+.2} +/-{:.2} points", 100.0 * d, 100.0 * half);
        }
    }
}

/// Plays `exact`, and counts how often `fast` would stop and how often `exact` then draws.
#[derive(Clone)]
struct Compare {
    fast: Smart,
    exact: Smart,
    count: Arc<[AtomicU64; 2]>,
}

/// A seat of `modifiers`.
#[derive(Clone)]
enum Seat {
    Field(AnyStrategy),
    Me(Box<Compare>),
}

impl Strategy for Seat {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        match self {
            Seat::Field(s) => s.hit(st, seat, rng),
            Seat::Me(c) => {
                let hit = c.exact.hit(st, seat, rng);
                if !c.fast.hit(st, seat, rng) {
                    c.count[0].fetch_add(1, Relaxed);
                    c.count[1].fetch_add(hit as u64, Relaxed);
                }
                hit
            }
        }
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        match self {
            Seat::Field(s) => s.target(st, seat, card, candidates, rng),
            Seat::Me(c) => c.exact.target(st, seat, card, candidates, rng),
        }
    }
}

fn modifiers(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "cpu-games", 20_000u64);
    let seed = opt(o, "seed", 41u32) ^ 0x400;
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    let fast = lib.smart(true, true, true, true).with_self_flip(0.5);
    let count = Arc::new([AtomicU64::new(0), AtomicU64::new(0)]);
    let me = Seat::Me(Box::new(Compare { exact: fast.clone().with_exact_mods(), fast, count: count.clone() }));
    for r in 0..n {
        let mut strats = vec![Seat::Field(lib.baseline()); n];
        strats[r] = me.clone();
        run_parallel(Config::new(n), &strats, seed, r as u64 * games, games, 0);
    }
    let [stops, changed] = [count[0].load(Relaxed), count[1].load(Relaxed)];
    println!("\nModifiers: {n} players, the strongest policy without playing out the end ({games} games per seat, CPU).");
    println!("Tracking the modifiers left in the deck changes {changed} of {stops} decisions to stop ({:.1}%).", 100.0 * changed as f64 / stops as f64);
}

fn ladder(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 4_000_000u64);
    let seed = opt(o, "seed", 41u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let field = lib.baseline();
    let table = |t| -> AnyStrategy { StrategySpec::Table { table: Arc::new(t), targeting: Targeting::SENSIBLE }.into() };
    let mut rows: Vec<(String, AnyStrategy)> = vec![
        ("Random (hit 50%)".into(), lib.strategy(Choice::Random, 0.5)),
        ("Round-optimal (the field)".into(), field.clone()),
        ("Round-optimal, random targets".into(), StrategySpec::Table { table: lib.optimal.clone(), targeting: Targeting::RANDOM }.into()),
        ("Numbers-only rule".into(), table(numbers_only_table())),
        ("One-step look-ahead".into(), table(lookahead_table())),
    ];
    for (name, t) in [("Points-optimal thresholds", POINTS), ("Single threshold 25", [25; 5]), ("Single threshold 27", [27; 5]), ("Steeper thresholds", STEEP)] {
        rows.push((name.into(), spec(plain(t))));
        rows.push((format!("{name} + E1, E2"), spec(with_end(plain(t)))));
    }
    let mut p = with_end(plain(STEEP));
    p.lead = 20;
    rows.push(("Steeper + E1, E2, margin 20".into(), spec(p)));
    p.push = 20;
    rows.push(("  + E3".into(), spec(p)));
    p.targeting.self_flip = 1;
    rows.push(("  + Flip Three on yourself with no numbers".into(), spec(p)));
    p.targeting.freeze = TargetRule::BankedLessFront;
    rows.push(("  + Freeze by banked less front = heuristic".into(), spec(p)));
    if n == 4 {
        assert_eq!(p, intermediate(4), "the last row is not the heuristic");
    }
    rows.push(("Win-aware tables".into(), lib.strategy(Choice::WinAware, 0.5)));
    rows.push(("Card-counting thresholds".into(), lib.strategy(Choice::Counting, 0.5)));
    println!("\nLadder: {n} players, one seat against {} round-optimal opponents ({games} games per seat, same deals)", n - 1);
    for (name, s) in rows {
        share_row(&name, rotated_share(run, cfg, &s, &field, seed, games), games * n as u64, n, "");
    }
}

fn ablate(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 4_000_000u64);
    let seed = opt(o, "seed", 41u32) ^ 0x100;
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let h = intermediate(n);
    let targets = |f: &dyn Fn(&mut Targeting)| {
        let mut p = h;
        f(&mut p.targeting);
        p
    };
    let rows: Vec<(&str, ParamStrategy)> = vec![
        ("The heuristic", h),
        ("no free hits with a Second Chance", ParamStrategy { sc_hit: false, ..h }),
        ("one threshold (27)", ParamStrategy { stay_at: [255, 27, 27, 27, 27, 27], ..h }),
        ("points-optimal thresholds", ParamStrategy { stay_at: [255, 23, 24, 25, 27, 35], ..h }),
        ("thresholds 1 lower", ParamStrategy { stay_at: h.stay_at.map(|v| if v == 255 { v } else { v - 1 }), ..h }),
        ("thresholds 1 higher", ParamStrategy { stay_at: h.stay_at.map(|v| if v == 255 { v } else { v + 1 }), ..h }),
        ("no E1", ParamStrategy { endgame: false, ..h }),
        ("E1 without the margin", ParamStrategy { lead: 0, ..h }),
        ("E1 with margin 10", ParamStrategy { lead: 10, ..h }),
        ("E1 with margin 30", ParamStrategy { lead: 30, ..h }),
        ("E1 with margin 40", ParamStrategy { lead: 40, ..h }),
        ("no E2", ParamStrategy { chase: false, ..h }),
        ("no E3", ParamStrategy { push: 0, ..h }),
        ("no E2 and no E3", ParamStrategy { chase: false, push: 0, ..h }),
        ("no endgame rules at all", ParamStrategy { endgame: false, chase: false, push: 0, ..h }),
        ("never Flip Three on yourself", targets(&|t| t.self_flip = 0)),
        ("always Flip Three on yourself", targets(&|t| t.self_flip = 7)),
        ("Freeze the leader", targets(&|t| t.freeze = TargetRule::Leader)),
        ("Flip Three on the leader", targets(&|t| t.flip_three = TargetRule::Leader)),
        ("random Freeze", targets(&|t| t.freeze = TargetRule::Random)),
        ("random Flip Three", targets(&|t| t.flip_three = TargetRule::Random)),
        ("random gifts", targets(&|t| t.gift = TargetRule::Random)),
        ("random targets", ParamStrategy { targeting: Targeting::RANDOM, ..h }),
    ];
    for (field, name) in [(lib.baseline(), "round-optimal"), (spec(h), "heuristic")] {
        println!("\nAblation: {n} players, one seat against {} {name} opponents ({games} games per seat, same deals)", n - 1);
        let mut base = None;
        for (label, p) in &rows {
            let s = rotated_share(run, cfg, &spec(*p), &field, seed, games);
            let b = *base.get_or_insert(s);
            share_row(label, s, games * n as u64, n, &format!("change {:+.2}", 100.0 * (s - b)));
        }
    }
}

fn players(o: &HashMap<String, String>) {
    let games = opt(o, "games", 4_000_000u64) / 2;
    let seed = opt(o, "seed", 41u32) ^ 0x200;
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    for n in 2..=8 {
        let cfg = Config::new(n);
        let lib = library(o, n, run);
        let field = lib.baseline();
        println!("\n{n} players, one seat against round-optimal opponents ({games} games per seat, same deals)");
        let rows: [(&str, ParamStrategy); 6] = [
            ("Single threshold 25", plain([25; 5])),
            ("Single threshold 25 + E1, E2", with_end(plain([25; 5]))),
            ("Single threshold 27 + E1, E2", with_end(plain([27; 5]))),
            ("Simple level", simple(n)),
            ("Heuristic, four-player thresholds", intermediate(4)),
            ("Heuristic", intermediate(n)),
        ];
        for (name, p) in rows {
            share_row(name, rotated_share(run, cfg, &spec(p), &field, seed, games), games * n as u64, n, "");
        }
    }
}
