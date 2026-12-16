//! sim others [--players 2,3,4,5,6,8] [--games 1000000] [--seed 4242] [--part all] [--cpu 1]
//!
//! Our rule sets against the strategies that others have published for this game
//! (`sim_strategies::published`), all in this simulator and on the same deals.
//!
//! --part fields   one seat against a table that all plays one strategy: the round-optimal
//!                 policy, our heuristic, our advanced rules. And the reverse: one seat of
//!                 ours against a table of each published strategy.
//! --part pool     every strategy at the same tables, with opponents drawn at random from
//!                 the published strategies (one per author). Differences are paired.
//! --part duel     two players, everybody against everybody.
//! --part claims   the results their authors report, under the conditions they describe.
//! --part blends   ideas of others put into our own rules (not part of `all`).
//! --part late     the two best of these, on every level of our rules, as paired differences on
//!                 the same deals (not part of `all`).

use std::collections::HashMap;
use std::time::Instant;

use sim_engine::{Card, Config, Rng, State, Strategy, StrategySpec, play_game};
use sim_strategies::counting::{CountCard, Memory, ScoreRule};
use sim_strategies::levels::{END_CHART, advanced, advanced_plus, intermediate, simple};
use sim_strategies::published::{self, Entry};
use sim_strategies::{AnyStrategy, Runner, rotated_share, seat_share};

use crate::{library, open_gpu, opt, runner};

/// Our own rule sets, from the simplest to a count of every card.
fn ours(n: usize) -> Vec<(String, AnyStrategy)> {
    let chart = |c: CountCard| c.with_end(END_CHART);
    vec![
        ("ours: simple rules".into(), StrategySpec::Param(simple(n)).into()),
        ("ours: heuristic".into(), StrategySpec::Param(intermediate(n)).into()),
        ("ours: heuristic + chart".into(), chart(CountCard::late_only(intermediate(n), ScoreRule::default())).into()),
        ("ours: advanced rules".into(), advanced(n).into()),
        ("ours: advanced, 8-12 + chart".into(), chart(advanced_plus(n)).into()),
        ("ours: heuristic + full count".into(), CountCard::new(intermediate(n), Memory::Full, 0.5).into()),
    ]
}

/// A seat that can play any strategy of a list, so that each game can seat others.
#[derive(Clone)]
struct Seat {
    list: Vec<AnyStrategy>,
    now: usize,
}

impl Strategy for Seat {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        self.list[self.now].hit(st, seat, rng)
    }
    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.list[self.now].target(st, seat, card, candidates, rng)
    }
}

/// Sums for the mean and the standard error of a difference.
#[derive(Clone, Copy, Default)]
struct Sum {
    n: f64,
    x: f64,
    xx: f64,
}

impl Sum {
    fn add(&mut self, v: f64) {
        self.n += 1.0;
        self.x += v;
        self.xx += v * v;
    }
    fn join(&mut self, o: &Sum) {
        self.n += o.n;
        self.x += o.x;
        self.xx += o.xx;
    }
    fn mean(&self) -> f64 {
        self.x / self.n
    }
    /// Half width of the 95% interval.
    fn half(&self) -> f64 {
        1.96 * ((self.xx / self.n - self.mean().powi(2)) / self.n).sqrt()
    }
}

/// Every candidate at the same `games` tables: seat `g % n`, the others drawn from `pool`.
/// Returns per candidate the share and the paired difference to candidate `base`.
fn at_mixed_tables(cfg: Config, cands: &[AnyStrategy], pool: &[AnyStrategy], base: usize, seed: u32, games: u64) -> Vec<(Sum, Sum)> {
    let n = cfg.n();
    let list: Vec<AnyStrategy> = cands.iter().chain(pool).cloned().collect();
    let threads = std::thread::available_parallelism().map_or(1, |t| t.get()) as u64;
    let (list, np) = (&list, pool.len() as u32);
    std::thread::scope(|s| {
        let parts: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut seats = vec![Seat { list: list.clone(), now: 0 }; n];
                    let mut out = vec![(Sum::default(), Sum::default()); cands.len()];
                    let mut share = vec![0.0; cands.len()];
                    for g in (t..games).step_by(threads as usize) {
                        let me = (g % n as u64) as usize;
                        let mut pick = Rng::for_game(seed ^ 0x5bd1_e995, g);
                        for (i, s) in seats.iter_mut().enumerate() {
                            if i != me {
                                s.now = cands.len() + pick.below(np) as usize;
                            }
                        }
                        for (c, sh) in share.iter_mut().enumerate() {
                            seats[me].now = c;
                            *sh = seat_share(play_game(cfg, seed, g, &mut seats, &mut ()).winners, me);
                        }
                        for (o, &sh) in out.iter_mut().zip(&share) {
                            o.0.add(sh);
                            o.1.add(sh - share[base]);
                        }
                    }
                    out
                })
            })
            .collect();
        let mut all = vec![(Sum::default(), Sum::default()); cands.len()];
        for p in parts {
            for (a, b) in all.iter_mut().zip(p.join().expect("simulation thread panicked")) {
                a.0.join(&b.0);
                a.1.join(&b.1);
            }
        }
        all
    })
}

fn half(share: f64, games: f64) -> f64 {
    196.0 * (share * (1.0 - share) / games).sqrt()
}

pub fn others(o: &HashMap<String, String>) {
    let counts: Vec<usize> = o.get("players").map_or(vec![2, 3, 4, 5, 6, 8], |s| s.split(',').map(|x| x.trim().parse().expect("player count")).collect());
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 4242u32);
    let part = o.get("part").map_or("all", String::as_str);
    let on = |p: &str| part == "all" || part == p;
    let gpu = open_gpu(o);
    let run = if o.contains_key("cpu") { Runner::Cpu } else { runner(&gpu) };
    let t = Instant::now();

    for &n in &counts {
        let cfg = Config::new(n);
        let theirs: Vec<Entry> = published::all(n);
        let rows: Vec<(String, AnyStrategy)> = ours(n).into_iter().chain(theirs.iter().map(|e| (e.name.clone(), e.strategy.clone()))).collect();
        if on("fields") {
            let lib = library(o, n, runner(&gpu));
            let fields = [lib.baseline(), ours(n)[1].1.clone(), ours(n)[3].1.clone()];
            println!("\n{n} players: win share of one seat (an equal player wins {:.2}%); {games} games per seat, +/-{:.2}", 100.0 / n as f64, half(1.0 / n as f64, (games * n as u64) as f64));
            println!("  {:<44}{:>14}{:>14}{:>14}{:>18}{:>18}", "the row against a table of", "round-optimal", "our heuristic", "our advanced", "our heuristic", "our advanced");
            println!("  {:<44}{:>14}{:>14}{:>14}{:>18}{:>18}", "", "", "", "", "against this table", "against this table");
            for (name, s) in &rows {
                let f = fields.each_ref().map(|x| 100.0 * rotated_share(run, cfg, s, x, seed, games));
                let b = [1, 2].map(|i| 100.0 * rotated_share(run, cfg, &fields[i], s, seed, games));
                println!("  {name:<44}{:>13.2}%{:>13.2}%{:>13.2}%{:>17.2}%{:>17.2}%", f[0], f[1], f[2], b[0], b[1]);
            }
            println!("  ({:.0?})", t.elapsed());
        }
        if on("pool") {
            let pool: Vec<AnyStrategy> = theirs.iter().filter(|e| e.main).map(|e| e.strategy.clone()).collect();
            let names: Vec<&str> = theirs.iter().filter(|e| e.main).map(|e| e.name.as_str()).collect();
            let cands: Vec<AnyStrategy> = rows.iter().map(|r| r.1.clone()).collect();
            let g = games * 4;
            let mut res: Vec<_> = at_mixed_tables(cfg, &cands, &pool, 1, seed, g).into_iter().zip(&rows).collect();
            res.sort_by(|a, b| b.0.0.mean().total_cmp(&a.0.0.mean()));
            println!("\n{n} players, opponents drawn at random from {} published strategies ({}); {g} tables, the same for every row", pool.len(), names.join("; "));
            println!("  {:<44}{:>10}{:>26}", "", "win share", "less our heuristic");
            for ((s, d), (name, _)) in res {
                println!("  {name:<44}{:>9.2}%{:>17.2} +/-{:.2}", 100.0 * s.mean(), 100.0 * d.mean(), 100.0 * d.half());
            }
            println!("  ({:.0?})", t.elapsed());
        }
        if part == "blends" {
            let lib = library(o, n, runner(&gpu));
            let fields = [lib.baseline(), ours(n)[1].1.clone()];
            println!("\n{n} players: ideas of others in our rules; win share of one seat against a table of round-optimal players and of our heuristic, {games} games per seat, +/-{:.2}", half(1.0 / n as f64, (games * n as u64) as f64));
            for (name, s) in published::blends(n) {
                let f = fields.each_ref().map(|x| 100.0 * rotated_share(run, cfg, &s, x, seed, games));
                println!("  {name:<44}{:>10.2}%{:>10.2}%", f[0], f[1]);
            }
            println!("  ({:.0?})", t.elapsed());
        }
        if part == "late" {
            let lib = library(o, n, runner(&gpu));
            let sigma = CountCard::late_only(intermediate(n), ScoreRule::default());
            let mut bases = vec![("heuristic", sigma.clone()), ("heuristic + chart", sigma.with_end(END_CHART)), ("advanced, 8-12 + chart", advanced_plus(n).with_end(END_CHART))];
            bases.insert(2, ("advanced", advanced(n)));
            let fields = [("round-optimal", lib.baseline()), ("our heuristic", ours(n)[1].1.clone())];
            println!("\n{n} players: thresholds moved, less the same rule unmoved, in points of a percent on the same {games} deals");
            println!("  {:<58}{:>24}{:>24}", "", format!("against {}", fields[0].0), format!("against {}", fields[1].0));
            for (name, rule) in bases {
                let mut c = vec![published::slide(name, &rule, 0.0, 999, 0)];
                for (from, late) in [(140, 2), (140, 4), (150, 4), (160, 2), (160, 4), (160, 6), (170, 4), (170, 6)] {
                    c.push(published::slide(&format!("{name}: {late:+} once a rival banked {from}"), &rule, 0.0, from, late));
                }
                for slope in [0.02, 0.035, 0.05, 0.07] {
                    c.push(published::slide(&format!("{name}: gap slope {slope}"), &rule, slope, 999, 0));
                }
                c.push(published::slide(&format!("{name}: gap slope 0.02 and +4 once 160"), &rule, 0.02, 160, 4));
                let cands: Vec<AnyStrategy> = c.iter().map(|x| x.1.clone()).collect();
                let r = fields.each_ref().map(|f| at_mixed_tables(cfg, &cands, std::slice::from_ref(&f.1), 0, seed, games));
                for (i, (label, _)) in c.iter().enumerate() {
                    let cell = |x: &(Sum, Sum)| if i == 0 { format!("{:.2}%", 100.0 * x.0.mean()) } else { format!("{:+.2} +/-{:.2}", 100.0 * x.1.mean(), 100.0 * x.1.half()) };
                    println!("  {label:<58}{:>24}{:>24}", cell(&r[0][i]), cell(&r[1][i]));
                }
            }
            println!("  ({:.0?})", t.elapsed());
        }
        if on("duel") && n == 2 {
            println!("\nTwo players: win share of the row against the column, {games} games per seat, +/-{:.2}", half(0.5, 2.0 * games as f64));
            println!("  {:<44}{}", "", (1..=rows.len()).map(|i| format!("{i:>6}")).collect::<String>());
            for (i, (name, s)) in rows.iter().enumerate() {
                let cells: String = rows.iter().map(|(_, x)| format!("{:>6.1}", 100.0 * rotated_share(run, cfg, s, x, seed, games))).collect();
                println!("  {:<44}{cells}", format!("{:>2} {name}", i + 1));
            }
            println!("  ({:.0?})", t.elapsed());
        }
    }
    if on("claims") {
        published::claims(seed, games, &mut |line| println!("{line}"));
    }
}
