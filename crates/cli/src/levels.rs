//! The strategy card in three levels (simple, intermediate, advanced), and the
//! measurements behind each.
//!
//! sim levels --part design [--players 4] [--games 2000000] [--seed 61]
//!     the simple rules added one at a time for a range of stay points (GPU); late-game
//!     score rules on the card with E3 (CPU); candidates for the advanced level, also
//!     against a table playing the card with E3
//! sim levels --part eval [--players 2,3,4,5,6,7,8] [--games 1000000] [--seed 71]
//!     the three levels at every player count, against round-optimal players and
//!     against players using the intermediate level (CPU, the same deals for every level)
//! sim levels --part printed [--players 2,3,4,5,6,7,8] [--games 1000000] [--seed 71]
//!     the advanced level with the count as the strategy card prints it, on the same deals
//!     as `eval`
//! sim levels --part stable [--players 2,3,4,6,8] [--games 2000000] [--seed 151]
//!     does any change to the intermediate level's settings win more against a table of
//!     players using it? (coordinate search, then fresh deals)
//! sim levels --part tweaks [--players 3] [--games 1000000] [--seed 91]
//!     small changes to the card for one player count, and the score rule, at every
//!     kind of table of `sim robust`
//! sim levels --part chart [--players 4] [--games 1000000] [--passes 2] [--seed 81]
//!     [--chart A/B/C/D --near 150]
//!     an endgame chart for the advanced level, tuned cell by cell (CPU), then every
//!     level with and without it on fresh deals; with --chart, only that chart (four rows
//!     of five shifts) on fresh deals
//! sim levels --part targets [--players 4] [--games 1000000] [--seed 131]
//!     other ways to aim the action cards at the advanced level (see `aim`)
//! sim levels --part freeze [--players 3,4,5,6,7,8] [--tables 1] [--best-games 0]
//!     the Freeze rule found that way, in every level (see `aim`)
//! sim levels --part match [--games 1000000] [--best-games 0]
//!     the levels against each other and against players who go by feel (see `matchup`)
//! sim levels --part bold [--loss 0.6] [--games 1000000] [--best-games 0]
//!     an opponent who goes for big scores less often: how bold is too bold? (see `matchup`)
//! sim levels --part two [--players 2,3,4,6]
//!     does the stay point with two numbers ever matter? (see `matchup`)
//! sim levels --part late [--players 4] [--ahead-from 80,100,120,140] [--ahead-by 10,20,30]
//!     [--ahead-shift -2,-3,-4,-5] [--behind-from ...] [--behind-by ...] [--behind-shift ...]
//!     a finer grid of the late-game score rules, the best combined on fresh deals

use std::collections::HashMap;
use std::time::Instant;

use sim_engine::{Config, ParamStrategy, StrategySpec};
use sim_strategies::counting::{CountCard, EndChart, Memory, ScoreRule, END_COLS, END_ROWS};
use sim_strategies::levels::{ADVANCED_LATE, SIMPLE_STEPS, advanced, advanced_plus, advanced_printed, card_for, intermediate, simple, simple_step};
use sim_strategies::library::format_param;
use sim_strategies::search::{SearchOptions, tune};
use sim_strategies::{AnyStrategy, Runner, rotated_share};

use crate::{library, open_gpu, opt, runner, share_row};

fn spec(p: ParamStrategy) -> AnyStrategy {
    StrategySpec::Param(p).into()
}

pub fn levels(o: &HashMap<String, String>) {
    match o.get("part").map(String::as_str) {
        Some("eval") => eval(o),
        Some("printed") => printed(o),
        Some("late") => late(o),
        Some("chart") => chart(o),
        Some("tweaks") => tweaks(o),
        Some("stable") => stable(o),
        Some("targets") => crate::aim::targets(o),
        Some("freeze") => crate::aim::freeze(o),
        Some("match") => crate::matchup::matchup(o),
        Some("bold") => crate::matchup::bold(o),
        Some("two") => crate::matchup::two(o),
        _ => design(o),
    }
}

fn design(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 2_000_000u64);
    let seed = opt(o, "seed", 61u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let field = lib.baseline();
    let fair = 1.0 / n as f64;

    // 1. Simple rules, added one at a time, for a range of stay points.
    let ats: Vec<u8> = (22..=30).collect();
    println!("\n{n} players: simple rules added one at a time, win share minus the fair share ({:.2}%) in points,", fair * 100.0);
    println!("one seat against {} x the optimal table ({games} games per seat; {})", n - 1, if matches!(run, Runner::Cpu) { "CPU" } else { "GPU" });
    let head: Vec<String> = ats.iter().map(|a| format!("{a:>7}")).collect();
    println!("  {:<56}{}", "stay at", head.join(""));
    for (step, name) in SIMPLE_STEPS.iter().enumerate() {
        let cells: Vec<String> = ats
            .iter()
            .map(|&a| format!("{:>+7.2}", (rotated_share(run, cfg, &spec(simple_step(a, step)), &field, seed, games) - fair) * 100.0))
            .collect();
        println!("  {name:<56}{}", cells.join(""));
    }
    let card = card_for(n, 20);
    println!("  {:<56}{:>+7.2}", "the card with E3 (for comparison)", (rotated_share(run, cfg, &spec(card), &field, seed, games) - fair) * 100.0);

    // 2. Late-game score rules on the card with E3 (CPU, same deals).
    let t = Instant::now();
    println!("\nLate-game score rules on the card with E3 (CPU, {games} games per seat, same deals):");
    let base = rotated_share(Runner::Cpu, cfg, &spec(card), &field, seed, games);
    share_row("the card with E3", base, games * n as u64, n, "");
    let measure = |r: ScoreRule| rotated_share(Runner::Cpu, cfg, &CountCard::late_only(card, r).into(), &field, seed, games);
    let mut best_ahead = (ScoreRule::default(), base);
    for from in [120u16, 140, 160] {
        for by in [20u16, 40, 60] {
            for shift in [-4i8, -7, -10] {
                let r = ScoreRule { ahead_from: from, ahead_by: by, ahead_shift: shift, ..ScoreRule::default() };
                let s = measure(r);
                println!("  ahead: {:<56} {:>+6.2}", r.label(), (s - base) * 100.0);
                if s > best_ahead.1 {
                    best_ahead = (r, s);
                }
            }
        }
    }
    let mut best_behind = (ScoreRule::default(), base);
    for from in [140u16, 160, 180] {
        for by in [20u16, 40, 60] {
            for shift in [3i8, 5, 8] {
                let r = ScoreRule { behind_from: from, behind_by: by, behind_shift: shift, ..ScoreRule::default() };
                let s = measure(r);
                println!("  behind: {:<55} {:>+6.2}", r.label(), (s - base) * 100.0);
                if s > best_behind.1 {
                    best_behind = (r, s);
                }
            }
        }
    }
    let both = ScoreRule { behind_from: best_behind.0.behind_from, behind_by: best_behind.0.behind_by, behind_shift: best_behind.0.behind_shift, ..best_ahead.0 };
    println!("  ({:.0?})", t.elapsed());

    // 3. Candidates for the advanced level, on fresh deals, against round-optimal
    // players and against players using the card with E3.
    let fresh = seed ^ 0x7e7e;
    let strong = spec(card);
    println!("\nAdvanced candidates on fresh deals (CPU, {} games per seat), gain over the card with E3 in points:", 2 * games);
    println!("  {:<64}{:>14}{:>14}", "", "round-optimal", "card + E3");
    let base_opt = rotated_share(Runner::Cpu, cfg, &spec(card), &field, fresh, 2 * games);
    let base_card = rotated_share(Runner::Cpu, cfg, &spec(card), &strong, fresh, 2 * games);
    println!("  {:<64}{:>13.2}%{:>13.2}%", "the card with E3", base_opt * 100.0, base_card * 100.0);
    let flip = |level: u8| {
        let mut p = card;
        p.targeting.self_flip = level;
        p
    };
    let lead30 = ParamStrategy { lead: 30, ..card };
    let cands: Vec<(String, AnyStrategy)> = vec![
        (format!("late, ahead: {}", best_ahead.0.label()), CountCard::late_only(card, best_ahead.0).into()),
        (format!("late, behind: {}", best_behind.0.label()), CountCard::late_only(card, best_behind.0).into()),
        ("late, both".into(), CountCard::late_only(card, both).into()),
        ("Flip Three on yourself when it costs < 0.5".into(), spec(flip(4))),
        ("Flip Three on yourself when it costs < 1".into(), spec(flip(5))),
        ("banking to win needs a 30-point margin".into(), spec(lead30)),
        ("10-12 count".into(), CountCard::new(card, Memory::Track(10), 0.5).into()),
        ("10-12 count + late, both".into(), CountCard::new(card, Memory::Track(10), 0.5).with_late(both).into()),
        ("8-12 count".into(), CountCard::new(card, Memory::Track(8), 0.5).into()),
        ("8-12 count + late, both".into(), CountCard::new(card, Memory::Track(8), 0.5).with_late(both).into()),
        ("10-12 count + late, both + Flip Three on yourself < 1".into(), CountCard::new(flip(5), Memory::Track(10), 0.5).with_late(both).into()),
    ];
    for (name, s) in cands {
        let a = rotated_share(Runner::Cpu, cfg, &s, &field, fresh, 2 * games);
        let b = rotated_share(Runner::Cpu, cfg, &s, &strong, fresh, 2 * games);
        println!("  {name:<64}{:>+14.2}{:>+14.2}", (a - base_opt) * 100.0, (b - base_card) * 100.0);
    }
}

/// A finer grid of late-game score rules on the card with E3 (lower totals, smaller
/// margins and shifts than `design`), then the best few on fresh deals.
fn late(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 2_000_000u64);
    let seed = opt(o, "seed", 61u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    let field = lib.baseline();
    let card = card_for(n, 20);
    let t = Instant::now();
    println!("\n{n} players: late-game score rules on the card with E3 (CPU, {games} games per seat, same deals):");
    let base = rotated_share(Runner::Cpu, cfg, &spec(card), &field, seed, games);
    let measure = |r: ScoreRule, seed: u32, games: u64| rotated_share(Runner::Cpu, cfg, &CountCard::late_only(card, r).into(), &field, seed, games);
    let list = |key: &str, default: &str| -> Vec<i64> { o.get(key).map_or(default, String::as_str).split(',').map(|x| x.trim().parse().expect("number")).collect() };
    let mut ahead = Vec::new();
    for &from in &list("ahead-from", "80,100,120,140") {
        for &by in &list("ahead-by", "10,20,30") {
            for &shift in &list("ahead-shift", "-2,-3,-4,-5") {
                let (from, by, shift) = (from as u16, by as u16, shift as i8);
                let r = ScoreRule { ahead_from: from, ahead_by: by, ahead_shift: shift, ..ScoreRule::default() };
                ahead.push((r, measure(r, seed, games) - base));
            }
        }
    }
    let mut behind = Vec::new();
    for &from in &list("behind-from", "100,120,140,160") {
        for &by in &list("behind-by", "10,20,30") {
            for &shift in &list("behind-shift", "2,3,4,5") {
                let (from, by, shift) = (from as u16, by as u16, shift as i8);
                let r = ScoreRule { behind_from: from, behind_by: by, behind_shift: shift, ..ScoreRule::default() };
                behind.push((r, measure(r, seed, games) - base));
            }
        }
    }
    ahead.sort_by(|a, b| b.1.total_cmp(&a.1));
    behind.sort_by(|a, b| b.1.total_cmp(&a.1));
    for (r, g) in ahead.iter().take(8).chain(behind.iter().take(8)) {
        println!("  {:<64} {:>+6.2}", r.label(), g * 100.0);
    }
    // The best three of each, combined, on fresh deals.
    let fresh = seed ^ 0x7e7e;
    let base_fresh = rotated_share(Runner::Cpu, cfg, &spec(card), &field, fresh, 2 * games);
    println!("  combined, on fresh deals ({} games per seat; the card with E3 {:.2}%):", 2 * games, base_fresh * 100.0);
    for (a, _) in ahead.iter().take(3) {
        for (b, _) in behind.iter().take(3) {
            let r = ScoreRule { behind_from: b.behind_from, behind_by: b.behind_by, behind_shift: b.behind_shift, ..*a };
            println!("    {:<96} {:>+6.2}", r.label(), (measure(r, fresh, 2 * games) - base_fresh) * 100.0);
        }
    }
    println!("  ({:.0?})", t.elapsed());
}

/// The starting endgame chart: roughly where the best strategy stays near the end,
/// relative to the card (rounded by hand from a first look at the `sim distil`
/// decisions; `tools/end_chart.py` gives each cell to within 3 points). Only a start:
/// the search below sets every cell, and with the defaults it ends at
/// `sim_strategies::levels::END_CHART`.
const CHART_START: EndChart = EndChart { near: 150, shift: [[-4, 1, 4, 6, 20], [-4, -1, 0, 2, 20], [-8, -3, 1, 3, 17], [-11, -10, -9, -6, 6]] };

/// Values tried for each cell of the chart.
const CHART_VALUES: [i8; 12] = [-15, -12, -9, -6, -3, 0, 3, 6, 10, 15, 20, 40];

fn print_chart(c: &EndChart) {
    let mut head = vec![format!("{:<14}", "you \\ leader")];
    let cols = ["<150", "150-169", "170-189", "190-199", "200+"];
    head.extend(cols.iter().map(|c| format!("{c:>9}")));
    println!("    {}", head.join(""));
    let rows = ["<140", "140-159", "160-179", "180+"];
    for (r, name) in rows.iter().enumerate() {
        let cells: Vec<String> = c.shift[r].iter().map(|x| format!("{x:>+9}")).collect();
        println!("    {name:<14}{}", cells.join(""));
    }
}

/// A chart given on the command line: four rows of five shifts, rows separated by `/`.
fn parse_chart(s: &str, near: u16) -> EndChart {
    let rows: Vec<&str> = s.split('/').collect();
    assert_eq!(rows.len(), 4, "--chart takes four rows separated by /");
    let mut c = EndChart { near, shift: [[0; 5]; 4] };
    for (r, row) in rows.iter().enumerate() {
        let v: Vec<i8> = row.split(',').map(|x| x.trim().parse().expect("chart shift")).collect();
        assert_eq!(v.len(), 5, "each row of --chart has five shifts");
        c.shift[r].copy_from_slice(&v);
    }
    c
}

/// An endgame chart for the advanced level: the stay-point shift by your banked total
/// and the leading opponent's projected total, once anyone is within 50 of the target.
/// Starts from the best strategy's choices, then a coordinate search on the advanced
/// level against round-optimal players; the result on fresh deals for every level.
/// With `--chart A/B/C/D` (and `--near`) it skips the search and measures that chart.
fn chart(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 81u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    let field = lib.baseline();
    let t = Instant::now();
    let cur = match o.get("chart") {
        Some(s) => {
            let c = parse_chart(s, opt(o, "near", 150u16));
            println!("\n{n} players: the endgame chart");
            print_chart(&c);
            c
        }
        None => tune_chart(o, cfg, &field, n, games, seed, t),
    };
    println!("  chart: {}", cur.label());
    chart_fresh(cfg, &field, n, games, seed, cur);
    println!("  ({:.0?})", t.elapsed());
}

/// The coordinate search of [`chart`], from `CHART_START`.
fn tune_chart(o: &HashMap<String, String>, cfg: Config, field: &AnyStrategy, n: usize, games: u64, seed: u32, t: Instant) -> EndChart {
    let passes = opt(o, "passes", 2usize);
    let base = advanced(n);
    let measure = |c: EndChart| rotated_share(Runner::Cpu, cfg, &base.clone().with_end(c).into(), field, seed, games);
    let plain = rotated_share(Runner::Cpu, cfg, &base.clone().into(), field, seed, games);
    println!("\n{n} players: an endgame chart on the advanced level, one seat against {} x the optimal table (CPU, {games} games per seat, same deals)", n - 1);
    println!("rows: your banked total (from {END_ROWS:?}); columns: the leading opponent's projected total (from {END_COLS:?})");
    share_row("the advanced level", plain, games * n as u64, n, "");
    let mut cur = CHART_START;
    let mut best = measure(cur);
    println!("  starting chart (from the best strategy's choices): {:+.2} points", (best - plain) * 100.0);
    print_chart(&cur);
    for pass in 0..passes {
        let mut changed = false;
        for r in 0..4 {
            for c in 0..5 {
                let before = cur.shift[r][c];
                let mut line = Vec::new();
                for &v in CHART_VALUES.iter().filter(|&&v| v != before) {
                    let mut cand = cur;
                    cand.shift[r][c] = v;
                    let s = measure(cand);
                    line.push(format!("{v:+}:{:+.2}", (s - best) * 100.0));
                    if s > best + 0.0002 {
                        best = s;
                        cur = cand;
                    }
                }
                if cur.shift[r][c] != before {
                    changed = true;
                }
                println!("  pass {} cell ({r},{c}) {before:+} -> {:+}   [{}]", pass + 1, cur.shift[r][c], line.join(" "));
            }
        }
        for near in [140u16, 160, 170] {
            let cand = EndChart { near, ..cur };
            let s = measure(cand);
            println!("  pass {} near {near}: {:+.2}", pass + 1, (s - best) * 100.0);
            if s > best + 0.0002 {
                best = s;
                cur = cand;
                changed = true;
            }
        }
        println!("  after pass {}: {:+.2} points over the advanced level ({:.0?})", pass + 1, (best - plain) * 100.0, t.elapsed());
        print_chart(&cur);
        if !changed {
            break;
        }
    }
    cur
}

/// Every level with and without the chart, on fresh deals, against round-optimal players
/// and against players using the intermediate level.
fn chart_fresh(cfg: Config, field: &AnyStrategy, n: usize, games: u64, seed: u32, cur: EndChart) {
    let fresh = seed ^ 0x7e7e;
    let fg = 2 * games;
    let strong = spec(intermediate(n));
    println!("\nOn fresh deals ({fg} games per seat), win share and change with the chart:");
    println!("  {:<40}{:>16}{:>12}{:>16}{:>12}", "", "round-optimal", "chart", "intermediate", "chart");
    let levels: [(&str, CountCard); 4] = [
        ("simple", CountCard::late_only(simple(n), ScoreRule::default())),
        ("intermediate", CountCard::late_only(intermediate(n), ScoreRule::default())),
        ("advanced", advanced(n)),
        ("advanced, 8-12", advanced_plus(n)),
    ];
    for (name, l) in levels {
        let a0 = rotated_share(Runner::Cpu, cfg, &l.clone().into(), field, fresh, fg);
        let a1 = rotated_share(Runner::Cpu, cfg, &l.clone().with_end(cur).into(), field, fresh, fg);
        let b0 = rotated_share(Runner::Cpu, cfg, &l.clone().into(), &strong, fresh, fg);
        let b1 = rotated_share(Runner::Cpu, cfg, &l.clone().with_end(cur).into(), &strong, fresh, fg);
        println!("  {name:<40}{:>15.2}%{:>+12.2}{:>15.2}%{:>+12.2}", a0 * 100.0, (a1 - a0) * 100.0, b0 * 100.0, (b1 - b0) * 100.0);
    }
}

/// Small changes to the card for one player count, and the advanced level's score rule,
/// at every kind of table of `sim robust` (the same deals for every candidate).
fn tweaks(o: &HashMap<String, String>) {
    let n = opt(o, "players", 3usize);
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 91u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let lib = library(o, n, run);
    let tables = crate::robust::fields(&lib, n);
    // The base is the four-player card (the two-player line with two), as before the
    // three-player line was added from this comparison.
    let card = if n == 2 { card_for(2, 20) } else { sim_strategies::levels::four_player_card_e3(20) };
    let with = |stay: Option<[u8; 6]>, lead: Option<u8>| {
        let mut p = card;
        if let Some(s) = stay {
            p.stay_at = s;
        }
        if let Some(l) = lead {
            p.lead = l;
        }
        p
    };
    let mut cands: Vec<(String, AnyStrategy)> = Vec::new();
    let stays: &[[u8; 6]] = if n == 2 {
        &[[255, 25, 25, 25, 27, 36], [255, 24, 25, 25, 27, 36], [255, 25, 25, 26, 28, 36]]
    } else {
        &[[255, 25, 26, 27, 29, 40], [255, 25, 26, 27, 29, 38], [255, 25, 27, 27, 29, 38], [255, 25, 26, 28, 30, 40], [255, 25, 27, 28, 30, 40]]
    };
    for &st in stays {
        if st != card.stay_at {
            cands.push((format!("stay at {:?}", &st[1..]), spec(with(Some(st), None))));
        }
    }
    for lead in [30u8, 40, 50] {
        cands.push((format!("margin {lead}"), spec(with(None, Some(lead)))));
    }
    for &st in stays.iter().take(2) {
        for lead in [30u8, 40] {
            if st != card.stay_at {
                cands.push((format!("stay at {:?}, margin {lead}", &st[1..]), spec(with(Some(st), Some(lead)))));
            }
        }
    }
    let t = Instant::now();
    println!("\n{n} players: changes to the card with E3, gain in points at each kind of table (CPU, {games} games per seat, same deals)");
    let names: Vec<String> = tables.iter().map(|f| f.name.chars().take(10).collect()).collect();
    println!("  {:<40}{}{:>8}{:>8}", "", names.iter().map(|x| format!("{x:>11}")).collect::<String>(), "mean", "min");
    let base: Vec<f64> = tables.iter().map(|f| crate::robust::field_share(Runner::Cpu, cfg, &spec(card), f, seed, games)).collect();
    println!("  {:<40}{}", "the card with E3 (share)", base.iter().map(|b| format!("{:>10.2}%", b * 100.0)).collect::<String>());
    let row = |name: &str, s: &AnyStrategy, base: &[f64]| {
        let g: Vec<f64> = tables.iter().zip(base).map(|(f, b)| (crate::robust::field_share(Runner::Cpu, cfg, s, f, seed, games) - b) * 100.0).collect();
        let mean = g.iter().sum::<f64>() / g.len() as f64;
        let min = g.iter().cloned().fold(f64::INFINITY, f64::min);
        println!("  {name:<40}{}{mean:>+8.2}{min:>+8.2}", g.iter().map(|x| format!("{x:>+11.2}")).collect::<String>());
    };
    for (name, s) in &cands {
        row(name, s, &base);
    }
    // The score rule, at every table, on this count's own card (with the paper card's
    // Freeze on the leader).
    let card = card_for(n, 20);
    let count_only: AnyStrategy = CountCard::new(card, Memory::Track(10), 0.5).into();
    let base_count: Vec<f64> = tables.iter().map(|f| crate::robust::field_share(Runner::Cpu, cfg, &count_only, f, seed, games)).collect();
    println!("\n  the card with E3 and the 10-12 count (share), then the gain from the score rule:");
    println!("  {:<40}{}", "card + E3 + 10-12 count", base_count.iter().map(|b| format!("{:>10.2}%", b * 100.0)).collect::<String>());
    row("+ score rule", &CountCard::new(card, Memory::Track(10), 0.5).with_late(ADVANCED_LATE).into(), &base_count);
    row("+ ahead part only", &CountCard::new(card, Memory::Track(10), 0.5).with_late(ScoreRule { behind_shift: 0, ..ADVANCED_LATE }).into(), &base_count);
    row("+ behind part only", &CountCard::new(card, Memory::Track(10), 0.5).with_late(ScoreRule { ahead_shift: 0, ..ADVANCED_LATE }).into(), &base_count);
    println!("  ({:.0?})", t.elapsed());
}

fn stable(o: &HashMap<String, String>) {
    let counts: Vec<usize> = opt(o, "players", "2,3,4,6,8".to_string()).split(',').map(|s| s.parse().expect("--players 2,3")).collect();
    let games = opt(o, "games", 2_000_000u64);
    let seed = opt(o, "seed", 151u32);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    println!("\nThe best set of rules found against a table of intermediate players, starting from the intermediate level");
    println!("(one setting at a time, every seat, the same deals; the gain on fresh deals, {games} games per seat)");
    for n in counts {
        let t = Instant::now();
        let cfg = Config::new(n);
        let field = spec(intermediate(n));
        let (best, _) = tune(run, cfg, intermediate(n), &field, &SearchOptions::thorough(run), &mut |l| println!("    {l}"));
        let [a, b] = [intermediate(n), best].map(|p| rotated_share(run, cfg, &spec(p), &field, seed, games));
        println!("  {n} players: {:+.2} points: {} ({:.0?})", (b - a) * 100.0, format_param(&best), t.elapsed());
    }
}

fn printed(o: &HashMap<String, String>) {
    let counts: Vec<usize> = o.get("players").map_or(vec![2, 3, 4, 5, 6, 7, 8], |s| s.split(',').map(|x| x.trim().parse().expect("player count")).collect());
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 71u32);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    println!("\nThe advanced level against round-optimal players (CPU, {games} games per seat, same deals):");
    println!("the count calculated without rounding, and the count with the table on the strategy card.");
    println!("\n  {:>7} {:>6} {:>10} {:>10} {:>11}", "players", "fair", "advanced", "as printed", "difference");
    for n in counts {
        let cfg = Config::new(n);
        let field = library(o, n, run).baseline();
        let share = |c: CountCard| 100.0 * rotated_share(Runner::Cpu, cfg, &c.into(), &field, seed, games);
        let (a, b) = (share(advanced(n)), share(advanced_printed(n)));
        println!("  {n:>7} {:>5.2}% {a:>9.2}% {b:>9.2}% {:>+11.2}", 100.0 / n as f64, b - a);
    }
}

fn eval(o: &HashMap<String, String>) {
    let counts: Vec<usize> = o.get("players").map_or(vec![2, 3, 4, 5, 6, 7, 8], |s| s.split(',').map(|x| x.trim().parse().expect("player count")).collect());
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 71u32);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    println!("\nThe three levels: win share of one seat, rotated through every seat (CPU, {games} games per seat, same deals for each level).");
    println!("Simple: {}", simple(4).label());
    println!("Simple, two players: {}", simple(2).label());
    println!("Intermediate: {}", intermediate(4).label());
    println!("Advanced: {}", advanced(4).label());
    println!("Advanced, count from 8: {}", advanced_plus(4).label());
    println!("\n  {:>7} {:>6}   {:>18}   {:>18}   {:>18}   {:>18}", "players", "fair", "simple", "intermediate", "advanced", "advanced, 8-12");
    for n in counts {
        let cfg = Config::new(n);
        let lib = library(o, n, run);
        let fields: [(&str, AnyStrategy); 2] = [("round-optimal", lib.baseline()), ("intermediate", spec(intermediate(n)))];
        for (fname, field) in fields {
            let t = Instant::now();
            let levels: [AnyStrategy; 4] = [spec(simple(n)), spec(intermediate(n)), advanced(n).into(), advanced_plus(n).into()];
            let cells: Vec<String> =
                levels.iter().map(|s| rotated_share(Runner::Cpu, cfg, s, &field, seed, games)).map(|s| format!("{:>7.2}% ({:>+6.2})", s * 100.0, (s - 1.0 / n as f64) * 100.0)).collect();
            println!("  {n:>7} {:>5.2}%   {}   vs {fname} ({:.0?})", 100.0 / n as f64, cells.join("   "), t.elapsed());
        }
    }
}
