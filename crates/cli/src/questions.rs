//! Questions people ask first about the game, answered by simulation:
//! - skill and luck: how often the better strategy wins, and how many games it takes
//!   before it is ahead with 95% probability;
//! - seats: does where you sit matter when everyone plays the same way;
//! - game length: how many rounds a game takes;
//! - comebacks: the chance of winning from behind, and whether the action cards help
//!   players catch up.
//!
//! sim questions [--part skill|seats|length|comeback|all] [--games 4000000] [--seed 5]
//!               [--best-games 0] [--players 4]

use std::collections::HashMap;
use std::path::Path;
use std::time::Instant;

use sim_engine::strategy::rule_value;
use sim_engine::{Card, Config, Event, Observer, Outcome, ParamStrategy, Rng, State, Strategy, StrategySpec, Targeting, play_game, run_parallel};
use sim_strategies::{AnyStrategy, Library, Smart, seat_share, win_share};

use crate::solved::intermediate;
use crate::{cache_root, library, open_gpu, opt, runner};

/// Most players any part records per game.
const MAXP: usize = 8;

/// Each round's starting totals.
#[derive(Default)]
struct Starts(Vec<[u32; MAXP]>);

impl Observer for Starts {
    #[inline]
    fn on(&mut self, st: &State, ev: Event) {
        if matches!(ev, Event::RoundStart) {
            let mut t = [0; MAXP];
            for (i, p) in st.seats().iter().take(MAXP).enumerate() {
                t[i] = p.total;
            }
            self.0.push(t);
        }
    }
}

/// Play games `first .. first + count` of `seed` on every core. `each` folds every
/// game's outcome and round-start totals into a per-thread accumulator; the
/// accumulators are then merged.
#[allow(clippy::too_many_arguments)]
fn par_games<A: Send>(
    cfg: Config,
    strats: &[AnyStrategy],
    seed: u32,
    first: u64,
    count: u64,
    make: impl Fn() -> A + Sync,
    each: impl Fn(&mut A, &Outcome, &[[u32; MAXP]]) + Sync,
    merge: impl Fn(&mut A, A),
) -> A {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(count.max(1) as usize) as u64;
    let per = count.div_ceil(threads);
    let (make, each) = (&make, &each);
    let parts: Vec<A> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut acc = make();
                    let mut st = strats.to_vec();
                    let mut obs = Starts::default();
                    for g in first + t * per..first + ((t + 1) * per).min(count) {
                        obs.0.clear();
                        let out = play_game(cfg, seed, g, &mut st, &mut obs);
                        each(&mut acc, &out, &obs.0);
                    }
                    acc
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().expect("simulation thread panicked")).collect()
    });
    let mut it = parts.into_iter();
    let mut total = it.next().expect("at least one thread");
    for p in it {
        merge(&mut total, p);
    }
    total
}

// Takes `&mut Vec` to match the accumulator type `par_games` merges.
#[allow(clippy::ptr_arg)]
fn add_counts(a: &mut Vec<u64>, b: Vec<u64>) {
    for (x, y) in a.iter_mut().zip(b) {
        *x += y;
    }
}

/// Human-style rules: stay once the numbers reach `at` (always hit with one number), no
/// endgame rules, sensible targets.
fn stay_plain(at: u8) -> ParamStrategy {
    ParamStrategy { stay_at: [255, at, at, at, at, at], endgame: false, chase: false, ..ParamStrategy::default() }
}

fn spec(p: ParamStrategy) -> AnyStrategy {
    StrategySpec::Param(p).into()
}

pub fn questions(o: &HashMap<String, String>) {
    let part = o.get("part").map_or("all", String::as_str);
    let all = part == "all";
    if all || part == "skill" {
        skill(o);
    }
    if all || part == "seats" {
        seats(o);
    }
    if all || part == "length" {
        length(o);
    }
    if all || part == "comeback" {
        comeback(o);
    }
}

// ---- skill and luck --------------------------------------------------------------------

/// Map a winners mask to positions relative to seat `r` (bit j = seat `(r + j) % n`).
fn relative(mask: u64, r: usize, n: usize) -> usize {
    (0..n).filter(|&s| mask >> s & 1 == 1).fold(0, |m, s| m | 1 << ((s + n - r) % n))
}

/// Distribution of the winners mask, relative to the seat of `strong` (bit 0), with
/// `weak` in every other seat. `strong` takes every seat in turn.
fn winner_masks(n: usize, strong: &AnyStrategy, weak: &AnyStrategy, seed: u32, games: u64) -> Vec<f64> {
    let cfg = Config::new(n);
    let per_seat = games / n as u64;
    let mut counts = vec![0u64; 1 << n];
    for r in 0..n {
        let mut strats = vec![weak.clone(); n];
        strats[r] = strong.clone();
        let c = par_games(
            cfg,
            &strats,
            seed,
            r as u64 * per_seat,
            per_seat,
            || vec![0u64; 1 << n],
            |acc, out, _| acc[relative(out.winners, r, n)] += 1,
            add_counts,
        );
        add_counts(&mut counts, c);
    }
    let total = counts.iter().sum::<u64>() as f64;
    counts.iter().map(|&c| c as f64 / total).collect()
}

/// One game's difference in half-wins between position 0 and one opponent picked at
/// random, as probabilities of -2 ..= 2 (index 0 ..= 4).
fn pair_difference(masks: &[f64], n: usize) -> [f64; 5] {
    let mut d = [0.0; 5];
    for (m, &p) in masks.iter().enumerate() {
        let half = |s: usize| (2.0 * seat_share(m as u64, s)).round() as i32;
        for j in 1..n {
            d[(half(0) - half(j) + 2) as usize] += p / (n - 1) as f64;
        }
    }
    d
}

/// Smallest number of games after which position 0 has strictly more wins (a tie
/// counting half) than one opponent with probability at least `conf`, computed exactly
/// from the one-game distribution `d` of the difference in half-wins.
fn games_to_lead(d: [f64; 5], conf: f64, max: usize) -> Option<usize> {
    let mut dist = vec![1.0f64];
    for n in 1..=max {
        let mut next = vec![0.0; dist.len() + 4];
        for (i, &p) in dist.iter().enumerate() {
            if p > 1e-300 {
                for (k, &q) in d.iter().enumerate() {
                    next[i + k] += p * q;
                }
            }
        }
        dist = next;
        let ahead: f64 = dist[2 * n + 1..].iter().sum();
        if ahead >= conf {
            return Some(n);
        }
    }
    None
}

/// Chance that position 0 has strictly more wins than one opponent after `games` games.
fn prob_ahead(d: [f64; 5], games: usize) -> f64 {
    let mut dist = vec![1.0f64];
    for _ in 0..games {
        let mut next = vec![0.0; dist.len() + 4];
        for (i, &p) in dist.iter().enumerate() {
            for (k, &q) in d.iter().enumerate() {
                next[i + k] += p * q;
            }
        }
        dist = next;
    }
    dist[2 * games + 1..].iter().sum()
}

/// Chance that position 0 has strictly the most wins at the table after `games` games,
/// by sampling `series` series from the one-game distribution of the winners.
fn leads_table(masks: &[f64], n: usize, games: usize, series: usize, rng: &mut Rng) -> f64 {
    let mut cum = Vec::with_capacity(masks.len());
    let mut acc = 0.0;
    for &p in masks {
        acc += p;
        cum.push((acc * 4294967296.0).min(4294967295.0) as u64);
    }
    let halves: Vec<[u32; MAXP]> = (0..masks.len())
        .map(|m| {
            let mut h = [0; MAXP];
            for (s, x) in h.iter_mut().enumerate().take(n) {
                *x = (2.0 * seat_share(m as u64, s)).round() as u32;
            }
            h
        })
        .collect();
    let mut wins = 0;
    for _ in 0..series {
        let mut pts = [0u32; MAXP];
        for _ in 0..games {
            let u = rng.next_u32() as u64;
            let m = cum.partition_point(|&c| c <= u).min(masks.len() - 1);
            for s in 0..n {
                pts[s] += halves[m][s];
            }
        }
        if (1..n).all(|s| pts[0] > pts[s]) {
            wins += 1;
        }
    }
    wins as f64 / series as f64
}

/// Smallest number of games (to within 2%) after which position 0 has the most wins at
/// the table with probability at least `conf`, or `None` beyond `max`.
fn games_to_lead_table(masks: &[f64], n: usize, conf: f64, max: usize) -> Option<usize> {
    let mut rng = Rng::for_game(0x7ab1e, 0);
    let series = 20_000;
    let ok = |g: usize, rng: &mut Rng| leads_table(masks, n, g, series, rng) >= conf;
    let mut hi = 1;
    while !ok(hi, &mut rng) {
        if hi >= max {
            return None;
        }
        hi = (hi * 2).min(max);
    }
    let mut lo = hi / 2;
    while hi - lo > (hi / 50).max(1) {
        let mid = (lo + hi) / 2;
        if ok(mid, &mut rng) { hi = mid } else { lo = mid }
    }
    Some(hi)
}

fn fmt_games(g: Option<usize>) -> String {
    g.map_or("more".into(), |g| g.to_string())
}

/// `games_to_lead`, or beyond its limit the normal approximation `(1.645 sd / mean)^2`.
fn lead_text(d: [f64; 5], max: usize) -> String {
    match games_to_lead(d, 0.95, max) {
        Some(g) => g.to_string(),
        None => {
            let mean: f64 = d.iter().enumerate().map(|(k, p)| (k as f64 - 2.0) * p).sum();
            let var: f64 = d.iter().enumerate().map(|(k, p)| (k as f64 - 2.0 - mean).powi(2) * p).sum();
            if mean <= 0.0 { "never".into() } else { format!("~{:.0}", (1.645 * var.sqrt() / mean).powi(2)) }
        }
    }
}

/// The two-player numbers-only game solved exactly (`sim duel --rule NAME`): the rule's
/// share against perfect play over both starts, if the table is cached.
fn duel_share(root: &Path, name: &str) -> Option<f64> {
    let bytes = std::fs::read(root.join("duel").join(format!("{name}.bin"))).ok()?;
    if bytes.len() != 2 * 200 * 200 * 8 {
        return None;
    }
    let f = |i: usize| f64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap());
    // First table: X acts first at (0, 0); second: Y acts first, Y's chance.
    Some(0.5 * (f(0) + 1.0 - f(200 * 200)))
}

fn skill(o: &HashMap<String, String>) {
    let games = opt(o, "games", 4_000_000u64);
    let seed = opt(o, "seed", 5u32);
    let best_games = opt(o, "best-games", 0u64);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    let stay25 = spec(ParamStrategy::default());
    println!("\nSkill and luck. One player uses the stronger strategy, everyone else the weaker one; the stronger");
    println!("player takes every seat in turn. Win share counts a tie as half. 'Lead one' = games until the stronger");
    println!("player has more wins than one given opponent with 95% probability (exact, from the one-game");
    println!("distribution); 'lead table' = more wins than every other player with 95% probability (sampled).\n");
    println!("'Ahead@10' = chance the stronger player has more wins than one given opponent after 10 games.\n");
    println!("  {:<54} {:>7} {:>7} {:>9} {:>9} {:>11}", "stronger vs weaker field", "share", "fair", "ahead@10", "lead one", "lead table");
    let mut rows: Vec<(usize, String, AnyStrategy, AnyStrategy, u64)> = Vec::new();
    for n in [4usize, 2] {
        let lib = library(o, n, run);
        let field = lib.baseline();
        let card = spec(intermediate(n));
        rows.extend([
            (n, format!("{n}p: card vs stay at 25 (with endgame rules)"), card.clone(), stay25.clone(), games),
            (n, format!("{n}p: card vs optimal table (points each round)"), card.clone(), field.clone(), games),
            (n, format!("{n}p: card vs cautious (stay at 15, no endgame)"), card.clone(), spec(stay_plain(15)), games),
            (n, format!("{n}p: card vs reckless (stay at 35, no endgame)"), card.clone(), spec(stay_plain(35)), games),
            (n, format!("{n}p: stay at 25 vs cautious (stay at 15)"), stay25.clone(), spec(stay_plain(15)), games),
        ]);
        if best_games > 0 {
            rows.push((n, format!("{n}p: best computer strategy vs optimal table"), best(&lib).into(), field, best_games));
        }
    }
    for (n, name, strong, weak, g) in rows {
        let t = Instant::now();
        let masks = winner_masks(n, &strong, &weak, seed, g);
        let share: f64 = masks.iter().enumerate().map(|(m, p)| p * seat_share(m as u64, 0)).sum();
        let lead = lead_text(pair_difference(&masks, n), 20_000);
        let ahead10 = prob_ahead(pair_difference(&masks, n), 10);
        let table = if n > 2 { fmt_games(games_to_lead_table(&masks, n, 0.95, 20_000)) } else { "-".into() };
        println!(
            "  {name:<54} {:>6.2}% {:>6.2}% {:>8.1}% {:>9} {:>11}   ({g} games, {:.0?})",
            share * 100.0,
            100.0 / n as f64,
            ahead10 * 100.0,
            lead,
            table,
            t.elapsed()
        );
    }
    // The exact two-player game: perfect play against the card's two-player lines.
    let root = cache_root(o);
    for (name, label) in [("card2", "the card's two-player line"), ("card3", "the card's two-player line + E3")] {
        if let Some(x) = duel_share(&root, name) {
            let p = 1.0 - x;
            let lead = lead_text([x, 0.0, 0.0, 0.0, p], 20_000);
            println!(
                "  {:<54} {:>6.2}% {:>6.2}% {:>8.1}% {:>9} {:>11}   (exact, numbers only; ties ignored)",
                format!("2p exact: perfect play vs {label}"),
                p * 100.0,
                50.0,
                prob_ahead([x, 0.0, 0.0, 0.0, p], 10) * 100.0,
                lead,
                "-"
            );
        }
    }
}

/// The best computer strategy, as in the comparison tables.
fn best(lib: &Library) -> Smart {
    lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods().with_rollouts(lib.rollouts(8000, 50))
}

// ---- seats ------------------------------------------------------------------------------

/// Plays `inner`, but breaks ties between targets at random. The rules break them toward the
/// lowest seat, which is the first dealer, and that would show up as a seat effect.
#[derive(Clone)]
struct FairTies {
    inner: AnyStrategy,
    targeting: Targeting,
}

impl Strategy for FairTies {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        self.inner.hit(st, seat, rng)
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let t = self.inner.target(st, seat, card, candidates, rng);
        if t == seat {
            return t;
        }
        let rule = self.targeting.rule_for(card);
        let best = rule_value(st, t, rule);
        let tied = |i: usize| i != seat && candidates >> i & 1 == 1 && rule_value(st, i, rule) == best;
        let k = (0..st.cfg.n()).filter(|&i| tied(i)).count() as u32;
        let pick = rng.below(k) as usize;
        (0..st.cfg.n()).filter(|&i| tied(i)).nth(pick).unwrap_or(t)
    }
}

fn seats(o: &HashMap<String, String>) {
    let games = opt(o, "seat-games", 40_000_000u64);
    let seed = opt(o, "seed", 5u32);
    let gpu = open_gpu(o);
    let run = runner(&gpu);
    println!("\nSeat advantage: everyone plays the same strategy. Seat 1 acts first in round 1 and seat 0 deals");
    println!("first (acts last); the deal passes to the next seat each round. Win share by seat, a tie counting half.");
    println!("Ties between targets are broken at random (CPU).");
    for (label, which) in [("everyone plays the heuristic", 0), ("everyone plays the optimal table", 1)] {
        println!("\n  {label} ({games} games per count; +/- for one seat is about {:.2} points at 95%):", 196.0 * (0.25 / games as f64).sqrt());
        println!("  {:>7}  {:>7}  shares from seat 1 (first to act) round to seat 0 (first dealer)", "players", "fair");
        for n in 2..=8usize {
            let cfg = Config::new(n);
            let s = if which == 0 {
                FairTies { inner: spec(intermediate(n)), targeting: intermediate(n).targeting }
            } else {
                FairTies { inner: library(o, n, run).baseline(), targeting: Targeting::SENSIBLE }
            };
            let stats = run_parallel(cfg, &vec![s; n], seed, 0, games, 0);
            let order: Vec<usize> = (1..=n).map(|i| i % n).collect();
            let cells: Vec<String> = order.iter().map(|&i| format!("{:.2}", win_share(&stats, i) * 100.0)).collect();
            println!("  {n:>7}  {:>6.2}%  {}", 100.0 / n as f64, cells.join("  "));
        }
    }
}

// ---- game length ------------------------------------------------------------------------

fn length(o: &HashMap<String, String>) {
    let games = opt(o, "length-games", 1_000_000u64);
    let seed = opt(o, "seed", 5u32);
    println!("\nGame length in rounds, everyone playing the heuristic ({games} games per count):");
    println!("  {:>7} {:>6} {:>5}  {:>4} {:>4} {:>4} {:>4} {:>4}  {:>4}  {:>8}", "players", "mean", "sd", "p10", "p25", "p50", "p75", "p90", "max", "<= 6");
    for n in 2..=8usize {
        let cfg = Config::new(n);
        let hist = par_games(
            cfg,
            &vec![spec(intermediate(n)); n],
            seed,
            0,
            games,
            || vec![0u64; 101],
            |acc, out, _| acc[(out.rounds as usize).min(100)] += 1,
            add_counts,
        );
        let total = hist.iter().sum::<u64>() as f64;
        let mean = hist.iter().enumerate().map(|(r, &c)| r as f64 * c as f64).sum::<f64>() / total;
        let var = hist.iter().enumerate().map(|(r, &c)| (r as f64 - mean).powi(2) * c as f64).sum::<f64>() / total;
        let pct = |q: f64| {
            let mut acc = 0.0;
            hist.iter().position(|&c| {
                acc += c as f64;
                acc >= q * total
            })
        };
        let max = hist.iter().rposition(|&c| c > 0).unwrap_or(0);
        let short = hist[..=6].iter().sum::<u64>() as f64 / total;
        println!(
            "  {n:>7} {mean:>6.2} {:>5.2}  {:>4} {:>4} {:>4} {:>4} {:>4}  {max:>4}  {:>7.1}%",
            var.sqrt(),
            pct(0.1).unwrap_or(0),
            pct(0.25).unwrap_or(0),
            pct(0.5).unwrap_or(0),
            pct(0.75).unwrap_or(0),
            pct(0.9).unwrap_or(0),
            short * 100.0
        );
    }
}

// ---- comebacks --------------------------------------------------------------------------

const LEADER_BINS: [u32; 6] = [0, 50, 100, 150, 175, 200];
const GAP_BINS: [u32; 7] = [1, 20, 40, 60, 80, 100, 1000];
const LEAD_BINS: [u32; 6] = [0, 1, 20, 40, 60, 1000];
const FIRST_AT: [u32; 4] = [100, 150, 175, 190];

fn bin(bins: &[u32], x: u32) -> Option<usize> {
    (0..bins.len() - 1).find(|&i| x >= bins[i] && x < bins[i + 1])
}

/// Win credit summed by situation at the start of every round.
#[derive(Clone)]
struct Comebacks {
    /// Trailing players: (leader's total bin, deficit bin) -> (situations, wins).
    behind: Vec<(u64, f64)>,
    /// Leaders (tied counts as lead 0): (leader's total bin, lead over the next bin).
    ahead: Vec<(u64, f64)>,
    /// The leader at the first round start where someone has at least FIRST_AT[i].
    first: Vec<(u64, f64)>,
    /// Of those, the player furthest behind.
    last: Vec<(u64, f64)>,
}

impl Comebacks {
    fn new() -> Self {
        let l = LEADER_BINS.len() - 1;
        Comebacks {
            behind: vec![(0, 0.0); l * (GAP_BINS.len() - 1)],
            ahead: vec![(0, 0.0); l * (LEAD_BINS.len() - 1)],
            first: vec![(0, 0.0); FIRST_AT.len()],
            last: vec![(0, 0.0); FIRST_AT.len()],
        }
    }

    fn merge(&mut self, o: Comebacks) {
        for (a, b) in [(&mut self.behind, o.behind), (&mut self.ahead, o.ahead), (&mut self.first, o.first), (&mut self.last, o.last)] {
            for (x, y) in a.iter_mut().zip(b) {
                x.0 += y.0;
                x.1 += y.1;
            }
        }
    }

    fn record(&mut self, out: &Outcome, starts: &[[u32; MAXP]], n: usize) {
        let mut seen = [false; FIRST_AT.len()];
        for t in starts {
            let t = &t[..n];
            let top = *t.iter().max().unwrap();
            let Some(lb) = bin(&LEADER_BINS, top) else { continue };
            for i in 0..n {
                let w = seat_share(out.winners, i);
                if t[i] < top {
                    if let Some(g) = bin(&GAP_BINS, top - t[i]) {
                        let c = &mut self.behind[lb * (GAP_BINS.len() - 1) + g];
                        c.0 += 1;
                        c.1 += w;
                    }
                } else {
                    let next = (0..n).filter(|&j| j != i).map(|j| t[j]).max().unwrap();
                    if let Some(g) = bin(&LEAD_BINS, t[i] - next) {
                        let c = &mut self.ahead[lb * (LEAD_BINS.len() - 1) + g];
                        c.0 += 1;
                        c.1 += w;
                    }
                }
            }
            for (k, &at) in FIRST_AT.iter().enumerate() {
                if !seen[k] && top >= at {
                    seen[k] = true;
                    // Leaders and last players, a tie sharing the credit.
                    let leaders: Vec<usize> = (0..n).filter(|&i| t[i] == top).collect();
                    let low = *t.iter().min().unwrap();
                    let lasts: Vec<usize> = (0..n).filter(|&i| t[i] == low).collect();
                    self.first[k].0 += 1;
                    self.first[k].1 += leaders.iter().map(|&i| seat_share(out.winners, i)).sum::<f64>() / leaders.len() as f64;
                    self.last[k].0 += 1;
                    self.last[k].1 += lasts.iter().map(|&i| seat_share(out.winners, i)).sum::<f64>() / lasts.len() as f64;
                }
            }
        }
    }
}

fn comeback(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "comeback-games", 4_000_000u64);
    let seed = opt(o, "seed", 5u32);
    let cfg = Config::new(n);
    let mut card = intermediate(n);
    let mut runs = vec![("everyone plays the heuristic", card)];
    card.targeting = Targeting { self_flip: card.targeting.self_flip, ..Targeting::RANDOM };
    runs.push(("everyone plays the heuristic but aims Freeze, Flip Three and gifts at random", card));
    for (label, p) in runs {
        let t = Instant::now();
        let c = par_games(cfg, &vec![spec(p); n], seed, 0, games, Comebacks::new, |acc, out, st| acc.record(out, st, n), Comebacks::merge);
        println!("\nComebacks, {n} players, {label} ({games} games, {:.0?}).", t.elapsed());
        println!("Chance of winning from the start of a round, a tie counting half; fair share {:.1}%.", 100.0 / n as f64);
        let pct = |(k, w): (u64, f64)| if k < 200 { "    -".to_string() } else { format!("{:>5.1}", 100.0 * w / k as f64) };
        println!("  Behind the leader by:            1-19  20-39  40-59  60-79  80-99   100+");
        for lb in 0..LEADER_BINS.len() - 1 {
            let cells: Vec<String> = (0..GAP_BINS.len() - 1).map(|g| pct(c.behind[lb * (GAP_BINS.len() - 1) + g])).collect();
            println!("  leader on {:>3}-{:<3}              {}", LEADER_BINS[lb], LEADER_BINS[lb + 1] - 1, cells.join("  "));
        }
        println!("  Leading by:                        tied   1-19  20-39  40-59    60+");
        for lb in 0..LEADER_BINS.len() - 1 {
            let cells: Vec<String> = (0..LEAD_BINS.len() - 1).map(|g| pct(c.ahead[lb * (LEAD_BINS.len() - 1) + g])).collect();
            println!("  leader on {:>3}-{:<3}              {}", LEADER_BINS[lb], LEADER_BINS[lb + 1] - 1, cells.join("  "));
        }
        for (k, &at) in FIRST_AT.iter().enumerate() {
            println!(
                "  first time anyone has {at}+: the leader then wins {:.1}%, the last player {:.1}%",
                100.0 * c.first[k].1 / c.first[k].0.max(1) as f64,
                100.0 * c.last[k].1 / c.last[k].0.max(1) as f64
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn games_to_lead_matches_a_coin() {
        // A fair coin is never 95% sure to be ahead; a 60/40 coin needs about
        // 1.645^2 * 0.96 / 0.04 = 65 games by the normal approximation.
        assert_eq!(games_to_lead([0.5, 0.0, 0.0, 0.0, 0.5], 0.95, 500), None);
        let g = games_to_lead([0.4, 0.0, 0.0, 0.0, 0.6], 0.95, 500).unwrap();
        assert!((55..=75).contains(&g), "{g}");
    }

    #[test]
    fn relative_masks_rotate() {
        assert_eq!(relative(0b0100, 2, 4), 0b0001);
        assert_eq!(relative(0b0001, 2, 4), 0b0100);
        assert_eq!(relative(0b1001, 3, 4), 0b0011);
    }
}
