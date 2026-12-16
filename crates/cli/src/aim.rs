//! sim levels --part targets [--players 4] [--games 1000000] [--seed 131] [--level advanced|simple]
//!
//! Other ways to aim the action cards, on top of the advanced level: each rule changes
//! one kind of target, and plays the same deals as the level itself, so the gains are
//! paired differences (a few hundredths of a point). Against round-optimal players and
//! against players using the card with E3. The rules that gain more than twice their error
//! against both are played again on fresh deals.
//!
//! sim levels --part freeze [--players 3,4,5,6,7,8] [--games 1000000] [--seed 141]
//!            [--tables 1] [--best-games 0]
//!     the Freeze rule found that way (the most banked, less the points in front of them)
//!     in every level at every player count, against round-optimal players, card players,
//!     and card players who also use it; --tables 1: at every kind of table of `sim
//!     robust`; --best-games: in the best computer strategy

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use sim_engine::cards::{FLIP_THREE, FREEZE};
use sim_engine::strategy::bust_odds;
use sim_engine::{Card, Config, Rng, State, Strategy, StrategySpec, TargetRule, Targeting, play_game};
use sim_strategies::counting::{CountCard, ScoreRule};
use sim_strategies::distil::{Hybrid, parts};
use sim_strategies::levels::{END_CHART, advanced, advanced_plus, card_for, intermediate, simple};
use sim_strategies::{AnyStrategy, Choice, seat_share};

use crate::{library, open_gpu, opt, runner};

/// How much a rule wants to aim at seat `j` for the player in seat `me`; the highest score
/// wins, the first on a tie.
type Aim = Box<dyn Fn(&State, usize, usize) -> f64 + Sync>;
/// Whether to play a Flip Three on yourself.
type Own = Box<dyn Fn(&State, usize) -> bool + Sync>;

/// A change to the level's targets; `None` = as the level.
#[derive(Default)]
struct Rule {
    name: String,
    freeze: Option<Aim>,
    flip: Option<Aim>,
    own: Option<Own>,
    gift: Option<Aim>,
}

fn round(st: &State, j: usize) -> f64 {
    st.players[j].round_score() as f64
}

fn total(st: &State, j: usize) -> f64 {
    st.players[j].total as f64
}

fn projected(st: &State, j: usize) -> f64 {
    st.projected(j) as f64
}

fn sum(st: &State, j: usize) -> f64 {
    st.players[j].number_sum() as f64
}

/// The chance that the next card busts `j` (0 with a Second Chance), from the cards left.
fn bust(st: &State, j: usize) -> f64 {
    let (danger, left) = bust_odds(st, &st.players[j]);
    if st.players[j].second_chance { 0.0 } else { danger as f64 / left.max(1) as f64 }
}

fn second(st: &State, j: usize) -> f64 {
    st.players[j].second_chance as u8 as f64
}

/// The most anyone but `me` has, by `f`.
fn most(st: &State, me: usize, f: impl Fn(&State, usize) -> f64) -> f64 {
    (0..st.cfg.n()).filter(|&j| j != me).map(|j| f(st, j)).fold(0.0, f64::max)
}

fn empty(st: &State, me: usize) -> bool {
    st.players[me].number_count() == 0
}

fn rules() -> Vec<Rule> {
    let mut out: Vec<Rule> = Vec::new();
    let freeze = |name: &str, f: Aim| Rule { name: format!("Freeze: {name}"), freeze: Some(f), ..Rule::default() };
    let flip = |name: &str, f: Aim| Rule { name: format!("Flip Three: {name}"), flip: Some(f), ..Rule::default() };
    let own = |name: &str, f: Own| Rule { name: format!("Flip Three: {name}"), own: Some(f), ..Rule::default() };
    let gift = |name: &str, f: Aim| Rule { name: format!("gift: {name}"), gift: Some(f), ..Rule::default() };
    // Freeze (the level: the highest banked total plus points in front).
    for w in [0.5, 0.0, -0.5, -1.0, -1.5, -2.0, -3.0] {
        out.push(freeze(&format!("banked total {w:+} x points in front"), Box::new(move |st, _, j| total(st, j) + w * round(st, j))));
    }
    for s in [10.0, 15.0, 20.0, 25.0] {
        out.push(freeze(
            &format!("the highest banked total among those with under {s} in front"),
            Box::new(move |st, _, j| total(st, j) + if round(st, j) < s { 1000.0 } else { 0.0 }),
        ));
    }
    for s in [15.0, 25.0] {
        out.push(freeze(
            &format!("the leader among those with under {s} in front"),
            Box::new(move |st, _, j| projected(st, j) + if round(st, j) < s { 1000.0 } else { 0.0 }),
        ));
    }
    out.push(freeze("the fewest points in front", Box::new(|st, _, j| -round(st, j))));
    out.push(freeze("the lowest sum of numbers", Box::new(|st, _, j| -sum(st, j))));
    for b in [10.0, 20.0, 30.0] {
        out.push(freeze(
            &format!("banked total - points in front, a Second Chance counts as {b} more"),
            Box::new(move |st, _, j| total(st, j) - round(st, j) + b * second(st, j)),
        ));
    }
    // Over the target with what is in front of them, they will stop anyway: freezing
    // them only settles it.
    out.push(freeze(
        "banked total - points in front, nobody it takes to 200",
        Box::new(|st, _, j| total(st, j) - round(st, j) - if st.projected(j) >= st.cfg.target { 1000.0 } else { 0.0 }),
    ));
    out.push(freeze(
        "banked total - points in front, but first whoever has 180 banked",
        Box::new(|st, _, j| total(st, j) - round(st, j) + if st.players[j].total >= 180 { 1000.0 } else { 0.0 }),
    ));
    out.push(freeze("the leader, but nobody it takes to 200", Box::new(|st, _, j| {
        projected(st, j) - if st.projected(j) >= st.cfg.target { 1000.0 } else { 0.0 }
    })));
    for b in [10.0, 25.0] {
        out.push(freeze(&format!("the leader, a Second Chance counts as {b} more"), Box::new(move |st, _, j| projected(st, j) + b * second(st, j))));
    }
    // Flip Three on someone else (the level: the most points in front).
    for w in [0.1, 0.25, 0.5, 1.0] {
        out.push(flip(&format!("points in front + {w} x banked total"), Box::new(move |st, _, j| round(st, j) + w * total(st, j))));
    }
    out.push(flip("the highest sum of numbers", Box::new(|st, _, j| sum(st, j))));
    for b in [10.0, 20.0, 1000.0] {
        out.push(flip(&format!("points in front, a Second Chance counts as {b} less"), Box::new(move |st, _, j| round(st, j) - b * second(st, j))));
    }
    for at in [140.0, 160.0, 180.0] {
        out.push(flip(
            &format!("the leader once they have {at}, else points in front"),
            Box::new(move |st, me, j| if most(st, me, projected) >= at { projected(st, j) } else { round(st, j) }),
        ));
    }
    for s in [25.0, 50.0, 100.0] {
        out.push(flip(
            &format!("points in front x (1 + points ahead of you / {s})"),
            Box::new(move |st, me, j| round(st, j) * (1.0 + (projected(st, j) - projected(st, me)).max(0.0) / s)),
        ));
    }
    // The same with a perfect count of the pile: the chance that the next card busts them.
    out.push(flip("points in front x bust chance (exact count)", Box::new(|st, _, j| round(st, j) * bust(st, j))));
    out.push(flip(
        "points in front x bust chance x (1 + points ahead of you / 50) (exact count)",
        Box::new(|st, me, j| round(st, j) * bust(st, j) * (1.0 + (projected(st, j) - projected(st, me)).max(0.0) / 50.0)),
    ));
    for b in [0.03, 0.06, 0.1] {
        out.push(own(
            &format!("yourself while your bust chance is {:.0}% or less (exact count)", b * 100.0),
            Box::new(move |st, me| empty(st, me) || bust(st, me) <= b),
        ));
    }
    // Flip Three on yourself (the level: while you hold no numbers).
    out.push(own("never on yourself", Box::new(|_, _| false)));
    for t in [10.0, 15.0, 20.0, 25.0, 30.0] {
        out.push(own(
            &format!("yourself with no numbers, unless someone has {t} in front"),
            Box::new(move |st, me| empty(st, me) && most(st, me, |st, j| if st.players[j].is_active() { round(st, j) } else { 0.0 }) < t),
        ));
    }
    for at in [160.0, 180.0, 200.0] {
        out.push(own(
            &format!("yourself with no numbers, unless someone has {at}"),
            Box::new(move |st, me| empty(st, me) && most(st, me, |st, j| if st.players[j].is_active() { projected(st, j) } else { 0.0 }) < at),
        ));
    }
    out.push(own("yourself with no numbers or a Second Chance", Box::new(|st, me| empty(st, me) || st.players[me].second_chance)));
    for s in [5u32, 8, 12] {
        out.push(own(&format!("yourself while your numbers add up to {s} or less"), Box::new(move |st, me| st.players[me].number_sum() <= s)));
    }
    // A spare Second Chance (the level: the lowest projected total).
    out.push(gift("the lowest banked total", Box::new(|st, _, j| -total(st, j))));
    out.push(gift("the fewest points in front", Box::new(|st, _, j| -round(st, j))));
    out
}

/// The level, with one rule changed.
struct Aimed<'a> {
    inner: AnyStrategy,
    /// The level's own targets.
    targeting: Targeting,
    rule: Option<&'a Rule>,
}

impl Strategy for Aimed<'_> {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        self.inner.hit(st, seat, rng)
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let Some(rule) = self.rule else { return self.inner.target(st, seat, card, candidates, rng) };
        if card == FLIP_THREE && candidates >> seat & 1 == 1 {
            let level = self.targeting.flips_self(&st.players[seat]);
            if rule.own.as_ref().map_or(level, |own| own(st, seat)) {
                return seat;
            }
            // The level would take it: give it to the opponent with most in front instead
            // (the advanced level's other choice).
            if level {
                return pick(st, seat, candidates, &|st: &State, _: usize, j: usize| round(st, j));
            }
        }
        let aim = match card {
            FREEZE => &rule.freeze,
            FLIP_THREE => &rule.flip,
            _ => &rule.gift,
        };
        match aim {
            Some(f) => pick(st, seat, candidates, f),
            None => self.inner.target(st, seat, card, candidates, rng),
        }
    }
}

/// The candidate other than `me` with the highest score (or `me`, if there is no other).
fn pick(st: &State, me: usize, candidates: u64, score: &dyn Fn(&State, usize, usize) -> f64) -> usize {
    let mut best = (f64::NEG_INFINITY, me);
    for j in (0..st.cfg.n()).filter(|&j| j != me && candidates >> j & 1 == 1) {
        let s = score(st, me, j);
        if s > best.0 {
            best = (s, j);
        }
    }
    best.1
}

/// The win share of one seat, and how much each of `variants` changes to it gains with the
/// standard error, over the same `games` deals in each seat. `seat(v, i, me)` plays seat
/// `i` when variant `v` (0 = unchanged) sits in seat `me`.
fn paired<S: Strategy>(cfg: Config, seat: &(dyn Fn(usize, usize, usize) -> S + Sync), variants: usize, seed: u32, games: u64) -> (f64, Vec<(f64, f64)>) {
    const CHUNK: u64 = 100;
    let n = cfg.n();
    let next = AtomicU64::new(0);
    let play = |v: usize, me: usize, g: u64| {
        let mut seats: Vec<S> = (0..n).map(|i| seat(v, i, me)).collect();
        seat_share(play_game(cfg, seed, g, &mut seats, &mut ()).winners, me)
    };
    let threads = std::thread::available_parallelism().map_or(1, |t| t.get());
    let parts: Vec<(f64, Vec<(f64, f64)>)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut out = (0.0, vec![(0.0, 0.0); variants]);
                    loop {
                        let c = next.fetch_add(1, Ordering::Relaxed);
                        if c * CHUNK >= games * n as u64 {
                            return out;
                        }
                        for g in c * CHUNK..((c + 1) * CHUNK).min(games * n as u64) {
                            let me = (g % n as u64) as usize;
                            let base = play(0, me, g);
                            out.0 += base;
                            for (v, x) in out.1.iter_mut().enumerate() {
                                let d = play(v + 1, me, g) - base;
                                *x = (x.0 + d, x.1 + d * d);
                            }
                        }
                    }
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("game thread panicked")).collect()
    });
    let all = (games * n as u64) as f64;
    let stat = |i: usize| {
        let (d, q) = parts.iter().fold((0.0, 0.0), |a, p| (a.0 + p.1[i].0, a.1 + p.1[i].1));
        (d / all, ((q / all - (d / all).powi(2)) / all).sqrt())
    };
    (parts.iter().map(|p| p.0).sum::<f64>() / all, (0..variants).map(stat).collect())
}

/// [`paired`] for one strategy against other versions of it, with `field` (repeated if
/// shorter) in the other seats.
pub fn versions(cfg: Config, base: &AnyStrategy, others: &[AnyStrategy], field: &[AnyStrategy], seed: u32, games: u64) -> (f64, Vec<(f64, f64)>) {
    let n = cfg.n();
    let seat = |v: usize, i: usize, me: usize| -> AnyStrategy {
        match v {
            _ if i != me => field[((i + n - me) % n - 1) % field.len()].clone(),
            0 => base.clone(),
            _ => others[v - 1].clone(),
        }
    };
    paired(cfg, &seat, others.len(), seed, games)
}

fn cell((d, se): (f64, f64)) -> String {
    format!("{:+.2} +/-{:.2}", d * 100.0, 2.0 * se * 100.0)
}

pub fn targets(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 131u32);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    // The advanced level as it was when these were tried, with the Freeze on the leader,
    // or the simple level as it is now.
    let (name, level) = match o.get("level").map(String::as_str) {
        Some("simple") => ("the simple level", CountCard::late_only(simple(n), ScoreRule::default())),
        _ => ("the advanced level, Freeze on the leader", freezing(advanced(n), TargetRule::Leader)),
    };
    let targeting = level.base.targeting;
    let level: AnyStrategy = level.into();
    let fields = [lib.baseline(), StrategySpec::Param(card_for(n, 20)).into()];
    let all = rules();
    let t = Instant::now();
    let show = |picked: &[&Rule], seed: u32, games: u64| -> Vec<bool> {
        let res = fields.each_ref().map(|f| {
            let seat = |v: usize, i: usize, me: usize| Aimed {
                inner: if i == me { level.clone() } else { f.clone() },
                targeting,
                rule: (i == me && v > 0).then(|| picked[v - 1]),
            };
            paired(cfg, &seat, picked.len(), seed, games)
        });
        println!("  {:<66}{:>18}{:>18}", "", "round-optimal", "the card with E3");
        println!("  {:<66}{:>17.2}%{:>17.2}%", name, res[0].0 * 100.0, res[1].0 * 100.0);
        let rows = picked.iter().enumerate();
        rows.map(|(i, r)| {
            println!("  {:<66}{:>18}{:>18}", r.name, cell(res[0].1[i]), cell(res[1].1[i]));
            res.iter().all(|x| x.1[i].0 > 2.0 * x.1[i].1)
        })
        .collect()
    };
    println!("\n{n} players: other targets on top of {name}, gain in points (CPU, {games} games per seat, the same deals)");
    let good = show(&all.iter().collect::<Vec<_>>(), seed, games);
    let picked: Vec<&Rule> = all.iter().zip(good).filter(|x| x.1).map(|x| x.0).collect();
    if !picked.is_empty() {
        println!("\nthose that gain against both, on fresh deals ({} games per seat):", 2 * games);
        show(&picked, seed ^ 0x5a5a, 2 * games);
    }
    println!("  ({:.0?})", t.elapsed());
}

/// `card` with its Freeze aimed by `rule`.
fn freezing(card: CountCard, rule: TargetRule) -> CountCard {
    let t = Targeting { freeze: rule, ..card.base.targeting };
    card.with_targeting(t)
}

pub fn freeze(o: &HashMap<String, String>) {
    let counts: Vec<usize> = opt(o, "players", "3,4,5,6,7,8".to_string()).split(',').map(|s| s.parse().expect("--players 3,4")).collect();
    let games = opt(o, "games", 1_000_000u64);
    let seed = opt(o, "seed", 141u32);
    let best_games = opt(o, "best-games", 0u64);
    let tables = opt(o, "tables", 0u8) == 1;
    let gpu = open_gpu(o);
    const RULES: [TargetRule; 2] = [TargetRule::Banked, TargetRule::BankedLessFront];
    println!("\nWhat Freeze by banked total, and by banked total less the points in front, gains over Freeze on the leader (points,");
    println!("CPU, {games} games per seat, the same deals)");
    for n in counts {
        let t = Instant::now();
        let cfg = Config::new(n);
        let lib = library(o, n, runner(&gpu));
        let plain = |p| CountCard::late_only(p, ScoreRule::default());
        let levels = [
            ("simple", plain(simple(n))),
            ("intermediate", plain(intermediate(n))),
            ("advanced", advanced(n)),
            ("advanced, 8-12, chart", advanced_plus(n).with_end(END_CHART)),
        ];
        let card = |rule| -> AnyStrategy { freezing(plain(card_for(n, 20)), rule).into() };
        let fields = [
            ("round-optimal", lib.baseline()),
            ("card + E3", card(TargetRule::Leader)),
            ("card + E3, new Freeze", card(TargetRule::BankedLessFront)),
        ];
        println!("\n{n} players{:<31}{}", "", fields.iter().map(|f| format!("{:>40}", f.0)).collect::<String>());
        for (name, level) in &levels {
            let others = RULES.map(|r| freezing(level.clone(), r).into());
            let row: String = fields
                .iter()
                .map(|f| {
                    let (share, g) = versions(cfg, &freezing(level.clone(), TargetRule::Leader).into(), &others, std::slice::from_ref(&f.1), seed, games);
                    format!("{:>9.2}%{:>15}{:>15}", share * 100.0, cell(g[0]), cell(g[1]))
                })
                .collect();
            println!("  {name:<38}{row}");
        }
        if tables {
            println!("  at each kind of table: the share with Freeze on the leader, then the two gains");
            for f in crate::robust::fields(&lib, n) {
                let row: String = levels[1..3]
                    .iter()
                    .map(|(name, level)| {
                        let others = RULES.map(|r| freezing(level.clone(), r).into());
                        let (share, g) = versions(cfg, &freezing(level.clone(), TargetRule::Leader).into(), &others, &f.seats, seed, games);
                        format!("{:>14}{:>8.2}%{:>15}{:>15}", name, share * 100.0, cell(g[0]), cell(g[1]))
                    })
                    .collect();
                println!("    {:<36}{row}", f.name);
            }
        }
        if best_games > 0 {
            // The best strategy, its Freeze taken over by the rule.
            let AnyStrategy::Smart(best) = lib.strategy(Choice::Smart, 0.5) else { panic!("the best strategy is a Smart") };
            let with = |r| Hybrid::new(freezing(advanced(n), r).into(), (*best).clone(), parts::ALL & !parts::FREEZE).into();
            let others: Vec<AnyStrategy> = [TargetRule::Leader, TargetRule::Banked, TargetRule::BankedLessFront].map(with).to_vec();
            let (share, g) = versions(cfg, &AnyStrategy::Smart(best.clone()), &others, &[lib.baseline()], seed, best_games);
            println!(
                "  the best strategy ({best_games} games per seat): {:.2}%; Freeze on the leader {}, most banked {}, banked less in front {}",
                share * 100.0,
                cell(g[0]),
                cell(g[1]),
                cell(g[2])
            );
        }
        println!("  ({:.0?})", t.elapsed());
    }
}
