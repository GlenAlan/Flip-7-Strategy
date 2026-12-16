//! sim levels --part match [--games 1000000] [--seed 161] [--best-games 0]
//!
//! The three levels against each other and against a player who goes by feel
//! (`sim_strategies::intuitive`):
//! - what the model of an intuitive player does (where they stop, how often they bust,
//!   which way their mistakes go), for several weights on a loss;
//! - one seat against a table of each kind, with two and with four players;
//! - one of each at the same table of four, in every seating order;
//! - every level against intuitive players at every player count, and against other
//!   versions of them; --best-games: the best computer strategy too, with four players.
//!
//! sim levels --part bold [--loss 0.6] [--games 1000000] [--seed 161] [--best-games 0]
//!     an opponent who would rather score big now and then than little and often (a loss
//!     weighs less than a gain): how bold is too bold, the levels against a daring player,
//!     and whether to move your own stay point against one.
//!
//! sim levels --part two [--players 2,3,4,6] [--games 1000000] [--seed 171]
//!     the stay point with two numbers, which add up to at most 23: does it ever matter?

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

use sim_engine::strategy::{DecisionTable, endgame, hand_key};
use sim_engine::{Card, Config, Rng, State, Strategy, StrategySpec, run_parallel};
use sim_strategies::counting::{CountCard, ScoreRule};
use sim_strategies::intuitive::Intuitive;
use sim_strategies::levels::{END_CHART, advanced, advanced_plus, intermediate, simple};
use sim_strategies::{AnyStrategy, Choice, Runner, rotated_share, win_share};

use crate::aim::versions;
use crate::{library, open_gpu, opt, runner};

/// What the intuitive player did at free choices (some numbers held, no Second Chance, no
/// obvious endgame move), next to the points-optimal table.
#[derive(Default)]
struct Tally {
    choices: AtomicU64,
    stays: AtomicU64,
    /// Number cards added up when staying.
    sum: AtomicU64,
    /// Stayed where one more card gains points on average, and the reverse.
    too_soon: AtomicU64,
    too_late: AtomicU64,
}

#[derive(Clone)]
struct Watched<'a> {
    player: Intuitive,
    table: &'a DecisionTable,
    tally: &'a Tally,
}

impl Strategy for Watched<'_> {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let hit = self.player.hit(st, seat, rng);
        let p = &st.players[seat];
        if p.number_count() > 0 && !p.second_chance && endgame(st, seat, true, true, 0).is_none() {
            self.tally.choices.fetch_add(1, Relaxed);
            if !hit {
                self.tally.stays.fetch_add(1, Relaxed);
                self.tally.sum.fetch_add(p.number_sum() as u64, Relaxed);
            }
            match (hit, self.table.hit(hand_key(p))) {
                (false, true) => _ = self.tally.too_soon.fetch_add(1, Relaxed),
                (true, false) => _ = self.tally.too_late.fetch_add(1, Relaxed),
                _ => {}
            }
        }
        hit
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.player.target(st, seat, card, candidates, rng)
    }
}

/// What four players of one kind do at a table of their own, per round.
struct Habits {
    stops_at: f64,
    points: f64,
    busts: f64,
    too_soon: f64,
    too_late: f64,
}

fn habits(player: Intuitive, table: &DecisionTable, seed: u32, games: u64) -> Habits {
    let tally = Tally::default();
    let seats = vec![Watched { player, table, tally: &tally }; 4];
    let s = run_parallel(Config::new(4), &seats, seed, 0, games, 0);
    let rounds = 4.0 * s.rounds as f64;
    let sum = |f: &dyn Fn(usize) -> u64| (0..4).map(f).sum::<u64>() as f64 / rounds;
    let get = |a: &AtomicU64| a.load(Relaxed) as f64;
    Habits {
        stops_at: get(&tally.sum) / get(&tally.stays).max(1.0),
        points: sum(&|i| s.seats[i].points),
        busts: sum(&|i| s.seats[i].busts),
        too_soon: get(&tally.too_soon) / rounds,
        too_late: get(&tally.too_late) / rounds,
    }
}

fn levels_of(n: usize) -> [(&'static str, AnyStrategy); 4] {
    [
        ("intuitive", Intuitive::TYPICAL.into()),
        ("simple", StrategySpec::Param(simple(n)).into()),
        ("intermediate", StrategySpec::Param(intermediate(n)).into()),
        ("advanced", advanced(n).into()),
    ]
}

/// Every order of the numbers below `n`.
fn orders(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    orders(n - 1).iter().flat_map(|o| (0..n).map(move |i| [&o[..i], &[n - 1], &o[i..]].concat())).collect()
}

pub fn matchup(o: &HashMap<String, String>) {
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 161u32);
    let best_games = opt(o, "best-games", 0u64);
    let gpu = open_gpu(o);
    let lib = library(o, 4, runner(&gpu));
    let cfg = Config::new(4);
    let t = Instant::now();
    let share = |n: usize, me: &AnyStrategy, others: &AnyStrategy| 100.0 * rotated_share(Runner::Cpu, Config::new(n), me, others, seed, games);

    println!("\nThe intuitive player, four at a table (a loss weighs `loss` times a gain; {} games):", games);
    println!("  {:<46}{:>9}{:>9}{:>9}{:>10}{:>10}{:>10}", "", "stops at", "points", "busts", "too soon", "too late", "share");
    println!("  {:<46}{:>9}{:>9}{:>9}{:>10}{:>10}{:>10}", "", "average", "a round", "a round", "a round", "a round", "vs opt.");
    let typical = Intuitive::TYPICAL;
    let models = [
        ("very cautious", Intuitive { loss: 3.0, ..typical }),
        ("cautious", Intuitive::CAUTIOUS),
        ("typical", typical),
        ("even", Intuitive::EVEN),
        ("daring", Intuitive::DARING),
        ("typical, always the same", Intuitive { noise: 0.0, ..typical }),
        ("typical, twice as noisy", Intuitive { noise: 2.0, ..typical }),
        ("typical, every target at random", Intuitive { stray: 1.0, ..typical }),
        ("typical, every target the natural one", Intuitive { stray: 0.0, ..typical }),
        ("typical, bolder when behind", Intuitive { swing: 0.5, ..typical }),
    ];
    for (name, m) in models {
        let h = habits(m, &lib.optimal, seed, games);
        println!(
            "  {:<46}{:>9.1}{:>9.2}{:>8.1}%{:>10.3}{:>10.3}{:>9.2}%",
            format!("{name} (loss x{})", m.loss),
            h.stops_at,
            h.points,
            100.0 * h.busts,
            h.too_soon,
            h.too_late,
            share(4, &m.into(), &lib.baseline()),
        );
    }

    for n in [2, 4] {
        let l = levels_of(n);
        let against = if n == 2 { "the opponent plays" } else { "the other three all play" };
        println!("\n{n} players: win share of one seat (rows) when {against} ... ({games} games per seat; a fair share is {:.1}%)", 100.0 / n as f64);
        println!("  {:<16}{}", "", l.iter().map(|x| format!("{:>14}", x.0)).collect::<String>());
        for (name, me) in &l {
            println!("  {name:<16}{}", l.iter().map(|x| format!("{:>13.2}%", share(n, me, &x.1))).collect::<String>());
        }
    }

    let l = levels_of(4);
    one_of_each(&l, seed ^ 0x11, games / 6);

    println!("\nOne seat against a table of intuitive players ({games} games per seat):");
    println!("  {:>7}{:>9}{:>14}{:>14}{:>14}", "players", "fair", "simple", "intermediate", "advanced");
    for n in 2..=8 {
        let l = levels_of(n);
        println!("  {n:>7}{:>8.2}%{}", 100.0 / n as f64, l[1..].iter().map(|x| format!("{:>13.2}%", share(n, &x.1, &l[0].1))).collect::<String>());
    }
    println!("\nOne seat against three of another kind of intuitive player:");
    println!("  {:<46}{:>14}{:>14}{:>14}", "", "simple", "intermediate", "advanced");
    for (name, m) in models {
        println!("  {:<46}{}", format!("{name} (loss x{})", m.loss), l[1..].iter().map(|x| format!("{:>13.2}%", share(4, &x.1, &m.into()))).collect::<String>());
    }
    if best_games > 0 {
        let best = lib.strategy(Choice::Smart, 0.5);
        let s = rotated_share(Runner::Cpu, cfg, &best, &typical.into(), seed, best_games);
        println!("\nThe best computer strategy against three typical intuitive players: {:.2}% ({best_games} games per seat)", 100.0 * s);
    }
    println!("  ({:.0?})", t.elapsed());
}

/// The win share of each player at one table, over every seating order.
fn one_of_each(l: &[(&str, AnyStrategy)], seed: u32, games: u64) {
    let all = orders(l.len());
    let mut shares = vec![0.0; l.len()];
    for (k, order) in all.iter().enumerate() {
        let seats: Vec<AnyStrategy> = order.iter().map(|&i| l[i].1.clone()).collect();
        let s = run_parallel(Config::new(l.len()), &seats, seed, k as u64 * games, games, 0);
        for (seat, &i) in order.iter().enumerate() {
            shares[i] += win_share(&s, seat) / all.len() as f64;
        }
    }
    println!("\nOne of each at the same table of {}, every seating order ({} games):", l.len(), all.len() as u64 * games);
    println!("  {}", l.iter().zip(shares).map(|(x, s)| format!("{} {:.2}%", x.0, 100.0 * s)).collect::<Vec<_>>().join("   "));
}

/// Players who would rather score big now and then than little and often.
pub fn bold(o: &HashMap<String, String>) {
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 161u32);
    let best_games = opt(o, "best-games", 0u64);
    let typical = Intuitive::TYPICAL;
    let daring = Intuitive { loss: opt(o, "loss", Intuitive::DARING.loss), ..typical };
    let gpu = open_gpu(o);
    let lib = library(o, 4, runner(&gpu));
    let t = Instant::now();
    let share = |n: usize, me: &AnyStrategy, others: &AnyStrategy| 100.0 * rotated_share(Runner::Cpu, Config::new(n), me, others, seed, games);

    println!("\nHow bold is too bold? The less a loss weighs, the bigger and rarer the scores (4 players, {games} games per seat):");
    println!("  {:>6}{:>10}{:>10}{:>10}{:>14}{:>14}{:>14}{:>14}{:>14}", "loss", "stops at", "points", "busts", "a round not", "share vs", "share vs", "share vs", "simple level");
    println!("  {:>6}{:>10}{:>10}{:>10}{:>14}{:>14}{:>14}{:>14}{:>14}", "weighs", "average", "a round", "a round", "bust scores", "round-opt.", "typical", "intermediate", "vs them");
    let l = levels_of(4);
    for loss in [2.0f32, 1.5, 1.25, 1.0, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3, 0.2, 0.1] {
        let m = Intuitive { loss, ..typical };
        let h = habits(m, &lib.optimal, seed, games);
        let me = m.into();
        println!(
            "  {loss:>6}{:>10.1}{:>10.2}{:>9.1}%{:>14.1}{:>13.2}%{:>13.2}%{:>13.2}%{:>13.2}%",
            h.stops_at,
            h.points,
            100.0 * h.busts,
            h.points / (1.0 - h.busts),
            share(4, &me, &lib.baseline()),
            share(4, &me, &l[0].1),
            share(4, &me, &l[2].1),
            share(4, &l[1].1, &me),
        );
    }

    let daring_any: AnyStrategy = daring.into();
    println!("\nThe daring player (a loss weighs {}) and the levels ({games} games per seat):", daring.loss);
    for (title, forward) in [("one seat against a table of daring players", true), ("one daring player against a table of the others", false)] {
        println!("  {title}:");
        println!("  {:>7}{:>9}{}", "players", "fair", l.iter().map(|x| format!("{:>14}", x.0)).collect::<String>());
        for n in 2..=8 {
            let cells = levels_of(n).iter().map(|x| format!("{:>13.2}%", if forward { share(n, &x.1, &daring_any) } else { share(n, &daring_any, &x.1) })).collect::<String>();
            println!("  {n:>7}{:>8.2}%{cells}", 100.0 / n as f64);
        }
    }
    let mut five = l.to_vec();
    five.insert(1, ("daring", daring_any.clone()));
    one_of_each(&five, seed ^ 0x13, games / 24);

    println!("\nShould you move your stay point against them? Gain in points over the level as it is (the same deals):");
    let shifts = [-6i32, -4, -2, 2, 4, 6];
    println!("  {:<32}{}", "stay point moved by", shifts.map(|s| format!("{s:>+15}")).concat());
    for n in [2, 4, 6] {
        for (name, level) in [("simple", simple(n)), ("intermediate", intermediate(n))] {
            let moved = shifts.map(|s| -> AnyStrategy {
                let mut p = level;
                for x in p.stay_at.iter_mut().filter(|x| **x != u8::MAX) {
                    *x = (*x as i32 + s) as u8;
                }
                StrategySpec::Param(p).into()
            });
            for (fname, field) in [("typical", typical), ("daring", daring)] {
                let (_, g) = versions(Config::new(n), &StrategySpec::Param(level).into(), &moved, &[field.into()], seed ^ 0x17, games);
                println!("  {:<32}{}", format!("{n} players, {name} vs {fname}"), g.iter().map(|g| format!("  {:>+5.2} +/-{:.2}", g.0 * 100.0, 2.0 * g.1 * 100.0)).collect::<String>());
            }
        }
    }
    if best_games > 0 {
        let s = rotated_share(Runner::Cpu, Config::new(4), &lib.strategy(Choice::Smart, 0.5), &daring_any, seed, best_games);
        println!("\nThe best computer strategy against three daring players: {:.2}% ({best_games} games per seat)", 100.0 * s);
    }
    println!("  ({:.0?})", t.elapsed());
}

/// The stay point with two numbers, for each level that has one.
pub fn two(o: &HashMap<String, String>) {
    let counts: Vec<usize> = o.get("players").map_or(vec![2, 3, 4, 6], |s| s.split(',').map(|x| x.trim().parse().expect("player count")).collect());
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 171u32);
    let gpu = open_gpu(o);
    println!("\nThe stay point with two numbers: gain in points over always hitting with two, against round-optimal players");
    println!("and against intermediate players (CPU, {games} games per seat, the same deals)");
    let points = [21u8, 22, 23, 24, 25, 26, 27, 29];
    for n in counts {
        let cfg = Config::new(n);
        let lib = library(o, n, runner(&gpu));
        let chart = |c: CountCard| c.with_end(END_CHART);
        let levels: [(&str, CountCard); 5] = [
            ("intermediate", CountCard::late_only(intermediate(n), ScoreRule::default())),
            ("intermediate, chart", chart(CountCard::late_only(intermediate(n), ScoreRule::default()))),
            ("advanced", advanced(n)),
            ("advanced, chart", chart(advanced(n))),
            ("advanced, 8-12, chart", chart(advanced_plus(n))),
        ];
        println!("\n{n} players{:>33}{}", "stay with two at", points.map(|p| format!("{p:>15}")).concat());
        for (fname, field) in [("round-optimal", lib.baseline()), ("intermediate", StrategySpec::Param(intermediate(n)).into())] {
            for (name, level) in &levels {
                let at = |x: u8| -> AnyStrategy {
                    let mut c = level.clone();
                    c.base.stay_at[1] = x;
                    c.into()
                };
                let (_, g) = versions(cfg, &at(255), &points.map(at), std::slice::from_ref(&field), seed, games);
                println!("  {name:<24}vs {fname:<14}{}", g.iter().map(|g| format!("  {:>+5.2} +/-{:.2}", g.0 * 100.0, 2.0 * g.1 * 100.0)).collect::<String>());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn every_order_once() {
        let mut all = super::orders(4);
        assert_eq!(all.len(), 24);
        all.sort();
        all.dedup();
        assert_eq!(all.len(), 24);
    }
}
