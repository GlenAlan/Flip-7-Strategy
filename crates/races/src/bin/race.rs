//! Races to 200 points in which every player plays independent rounds from a full deck.
//!
//! Run: race [--threads 6] COMMAND [numbers|full] [STEPS]
//!   two        two players: both maximise points; best reply to that; ways to break ties
//!   three      best reply to two players who maximise points
//!   four       best reply to three players who maximise points
//!   list       lower bounds with three and more players, from a list of rounds that grows in
//!              STEPS steps (for the full round: `list full 8`)

use rayon::prelude::*;
use races::*;
use std::time::Instant;

/// Totals (a, b) below the target with a + b = s, in groups of L.
fn layer(s: usize) -> Vec<Vec<(usize, usize)>> {
    let all: Vec<_> = (0..TARGET).filter(|&a| s >= a && s - a < TARGET).map(|a| (a, s - a)).collect();
    all.chunks(L).map(<[_]>::to_vec).collect()
}

/// Both players draw their scores from fixed distributions.
fn fixed(p: &[f64], q: &[f64], tie: f64) -> Grid {
    let mut g = Grid::new(tie);
    for s in (0..2 * TARGET - 1).rev() {
        for (a, b) in layer(s).concat() {
            let mut v = 0.0;
            for (x, px) in p.iter().enumerate().filter(|x| *x.1 > 0.0) {
                for (y, qy) in q.iter().enumerate().filter(|y| *y.1 > 0.0) {
                    if x + y > 0 {
                        v += px * qy * g.get(a + x, b + y);
                    }
                }
            }
            g.w[a * TARGET + b] = v / (1.0 - p[0] * q[0]);
        }
    }
    g
}

/// Solve the round of the first player for each lane, where score x is worth `goal[x]` and
/// score 0 is worth `goal[0] + p0 * (value of the round)`. Newton's method.
fn solve_loop(r: &Round, goal: &mut [Lanes], p0: f64, guess: Lanes, w: &mut Work) -> (Lanes, usize) {
    let base = goal[0];
    let mut v = guess;
    for pass in 1..100 {
        for l in 0..L {
            goal[0][l] = base[l] + p0 * v[l];
        }
        let (u, z) = r.solve(goal, w, None);
        let mut change: f64 = 0.0;
        for l in 0..L {
            let next = (u[l] - z[l] * p0 * v[l]) / (1.0 - z[l] * p0);
            change = change.max((next - v[l]).abs());
            v[l] = next;
        }
        // Newton's error after this step is about the square of the change.
        if change < 1e-9 {
            return (v, pass);
        }
    }
    panic!("no convergence");
}

/// The first player maximises the chance of winning, the second scores like `q`.
fn best_reply(r: &Round, q: &[f64], tie: f64) -> (Grid, Vec<[f64; 4]>) {
    let mut g = Grid::new(tie);
    let mut info = vec![[0.0; 4]; TARGET * TARGET];
    for s in (0..2 * TARGET - 1).rev() {
        let solved: Vec<_> = layer(s).par_iter().map_init(|| r.work(), |w, group| {
            let mut goal = vec![[0.0; L]; r.max + 1];
            let mut guess = [0.5; L];
            for (l, &(a, b)) in group.iter().enumerate() {
                for (x, t) in goal.iter_mut().enumerate() {
                    t[l] = (0..q.len()).filter(|y| q[*y] > 0.0 && x + y > 0).map(|y| q[y] * g.get(a + x, b + y)).sum();
                }
                guess[l] = g.get(a + 1, b);
            }
            let v = solve_loop(r, &mut goal, q[0], guess, w).0;
            let p = r.scores(w);
            (0..group.len()).map(|l| {
                let mean: f64 = p.iter().enumerate().map(|(x, p)| x as f64 * p[l]).sum();
                let var: f64 = p.iter().enumerate().map(|(x, p)| (x as f64 - mean).powi(2) * p[l]).sum();
                (group[l], v[l], [p[0][l], mean, var.sqrt(), 0.0])
            }).collect::<Vec<_>>()
        }).collect();
        if s % 20 == 0 {
            eprintln!("totals with sum {s}");
        }
        for ((a, b), v, i) in solved.concat() {
            g.w[a * TARGET + b] = v;
            info[a * TARGET + b] = i;
        }
    }
    (g, info)
}

/// All sorted lists of `n` totals below the target, by their sum.
fn sorted_totals(n: usize) -> Vec<Vec<Vec<usize>>> {
    let mut by_sum = vec![vec![]; n * (TARGET - 1) + 1];
    let mut b = vec![0; n];
    loop {
        by_sum[b.iter().sum::<usize>()].push(b.clone());
        match (0..n).rev().find(|&i| b[i] + 1 < TARGET) {
            Some(i) => { let x = b[i] + 1; b[i..].fill(x) }
            None => return by_sum,
        }
    }
}

/// How the one player against the field chooses the round.
enum Play<'a> {
    Same,
    Best,
    /// The best of these score distributions: a lower bound for `Best`, and much faster.
    Among(&'a [Vec<f64>]),
}

/// One player against `n` who score like `q`.
/// For each sorted list of the opponents' totals there is a row of values by own total.
/// Returns the table, the place of a sorted list in it, and the distribution chosen.
fn against_field(r: &Round, q: &[f64], n: usize, play: Play) -> (Vec<f64>, Vec<u32>, Vec<u16>) {
    let width = TARGET + r.max + 1;
    let lists = sorted_totals(n);
    let key = |b: &[usize]| b.iter().fold(0, |k, &x| k * TARGET + x);
    let mut id = vec![u32::MAX; TARGET.pow(n as u32)];
    lists.iter().flatten().enumerate().for_each(|(i, b)| id[key(b)] = i as u32);
    let mut rows = vec![0.0; lists.iter().map(Vec::len).sum::<usize>() * TARGET];
    let mut choices = vec![0u16; if matches!(play, Play::Among(_)) { rows.len() } else { 0 }];
    // Scores of the opponents in one round, as lists with their chance.
    let some: Vec<usize> = (0..q.len()).filter(|&x| q[x] > 0.0).collect();
    let mut scores = vec![(vec![], 1.0)];
    for _ in 0..n {
        scores = scores.iter().flat_map(|(t, p)| some.iter().map(move |&x| ([&t[..], &[x]].concat(), p * q[x]))).collect();
    }
    let p0 = scores.remove(0).1;
    for s in (0..lists.len()).rev() {
        let solved: Vec<(Vec<f64>, Vec<u16>)> = lists[s].par_chunks(L).map_init(|| r.work(), |w, group| {
            // after[a][l]: value of own total a once the opponents have scored, not all 0.
            let mut after = vec![[0.0; L]; width];
            for (l, b) in group.iter().enumerate() {
                let mut sum = vec![0.0; TARGET];
                let (mut open, mut ahead, mut equal) = (0.0, vec![0.0; width + 1], vec![0.0; width + 1]);
                let mut t = vec![0; n];
                for (x, p) in &scores {
                    (0..n).for_each(|i| t[i] = b[i] + x[i]);
                    t.sort_unstable();
                    let top = t[n - 1];
                    if top < TARGET {
                        let at = id[key(&t)] as usize * TARGET;
                        sum.iter_mut().zip(&rows[at..][..TARGET]).for_each(|(o, v)| *o += p * v);
                        open += p;
                    } else {
                        equal[top.min(width)] += p * share(top, top, t.iter().filter(|&&x| x == top).count(), 0.5);
                        ahead[(top + 1).min(width)] += p;
                    }
                }
                for a in 0..width {
                    after[a][l] = if a < TARGET { sum[a] } else { open += ahead[a]; open + equal[a] + p0 };
                }
            }
            let mut row = vec![[1.0; L]; width];
            let mut choice = vec![[0u16; L]; TARGET];
            for a in (0..TARGET).rev() {
                // Own score 0 leads to the same total, and to the same round if all score 0.
                let value = |x: usize| -> Lanes {
                    let (u, v) = (&after[a + x], &row[a + x]);
                    std::array::from_fn(|l| if x == 0 { u[l] } else if a + x < TARGET { u[l] + p0 * v[l] } else { u[l] })
                };
                let mut goal: Vec<Lanes> = (0..=r.max).map(value).collect();
                let alone = |p: &[f64]| -> Lanes {
                    let mut v = [0.0; L];
                    for (x, p) in p.iter().enumerate().filter(|x| *x.1 > 0.0) {
                        (0..L).for_each(|l| v[l] += p * goal[x][l]);
                    }
                    v.map(|v| v / (1.0 - p[0] * p0))
                };
                row[a] = match &play {
                    Play::Same => alone(q),
                    Play::Among(list) => {
                        let mut best = [0.0; L];
                        for (i, p) in list.iter().enumerate() {
                            let v = alone(p);
                            for l in 0..L {
                                if v[l] > best[l] {
                                    (best[l], choice[a][l]) = (v[l], i as u16);
                                }
                            }
                        }
                        best
                    }
                    Play::Best => {
                        let guess = row[a + 1];
                        solve_loop(r, &mut goal, p0, guess, w).0
                    }
                };
            }
            let lanes = 0..group.len();
            (lanes.clone().flat_map(|l| row[..TARGET].iter().map(move |v| v[l]).collect::<Vec<_>>()).collect(),
             lanes.flat_map(|l| choice.iter().map(move |v| v[l]).collect::<Vec<_>>()).collect())
        }).collect();
        let mut at = id[key(&lists[s][0])] as usize * TARGET;
        for (v, c) in solved {
            rows[at..at + v.len()].copy_from_slice(&v);
            if !choices.is_empty() {
                choices[at..at + c.len()].copy_from_slice(&c);
            }
            at += v.len();
        }
        if s % 20 == 0 {
            eprintln!("sum of the opponents' totals {s}");
        }
    }
    (rows, id, choices)
}

fn equal_totals((rows, id, _): &(Vec<f64>, Vec<u32>, Vec<u16>), n: usize) {
    let at = |t: usize| rows[id[(0..n).fold(0, |k, _| k * TARGET + t)] as usize * TARGET + t];
    println!("  from equal totals 0, 20, ..., 180: {}", (0..10).map(|t| format!("{:.4}", at(20 * t))).collect::<Vec<_>>().join(" "));
}

/// A small generator of random numbers, one stream per seed.
struct Dice(u64);

impl Dice {
    fn new(seed: u64) -> Dice {
        Dice(seed)
    }
    /// SplitMix64.
    fn next(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        ((z ^ z >> 31) >> 11) as f64 / (1u64 << 53) as f64
    }
    fn draw(&mut self, cumulated: &[f64]) -> usize {
        let u = self.next();
        cumulated.partition_point(|&c| c <= u).min(cumulated.len() - 1)
    }
}

fn cumulated(p: &[f64]) -> Vec<f64> {
    p.iter().scan(0.0, |s, p| { *s += p; Some(*s) }).collect()
}

/// The best reply to two players from a growing list of score distributions. Games are
/// played with the list, and the exact best round is found for the totals that occur in
/// them. Its gain over the list, added up over a game, estimates what is missing. The
/// final choices are also played with more opponents, where only the two highest totals
/// are looked at.
fn from_list(r: &Round, q: &[f64], steps: usize) {
    let clock = Instant::now();
    let mut list = vec![q.to_vec()];
    let cq = cumulated(q);
    let mut dice = Dice::new(1);
    for step in 1..=steps {
        let table = against_field(r, q, 2, Play::Among(&list));
        println!("3 players, {} distributions: wins at least {:.6}  [{:.0} s]", list.len(), table.0[0], clock.elapsed().as_secs_f64());
        let place = |own: usize, b: usize, c: usize| table.1[b.min(c) * TARGET + b.max(c)] as usize * TARGET + own;
        let value = |own: usize, b: usize, c: usize| -> f64 {
            if own.max(b).max(c) < TARGET { table.0[place(own, b, c)] } else { share(own, b.max(c), 1 + (b == c) as usize, 0.5) }
        };
        let cumulated_list: Vec<Vec<f64>> = list.iter().map(|p| cumulated(p)).collect();
        let games = 40;
        let mut seen = std::collections::BTreeMap::new();
        for _ in 0..games {
            let (mut own, mut b, mut c) = (0, 0, 0);
            while own.max(b).max(c) < TARGET {
                *seen.entry((own, b.min(c), b.max(c))).or_insert(0.0) += 1.0 / games as f64;
                own += dice.draw(&cumulated_list[table.2[place(own, b, c)] as usize]);
                b += dice.draw(&cq);
                c += dice.draw(&cq);
            }
        }
        let states: Vec<_> = seen.into_iter().collect();
        let found: Vec<(f64, Vec<Vec<f64>>)> = states.par_chunks(L).map_init(|| r.work(), |w, group| {
            let goals: Vec<Vec<f64>> = group.iter().map(|&((own, b, c), _)| {
                (0..=r.max).map(|x| {
                    let others = (0..q.len()).flat_map(|y| (0..q.len()).map(move |z| (y, z)));
                    others.map(|(y, z)| q[y] * q[z] * value(own + x, b + y, c + z)).sum()
                }).collect()
            }).collect();
            let v = r.solve(&stage::lanes(&goals), w, None).0;
            let p = r.scores(w);
            let gain = group.iter().enumerate().map(|(l, &((own, b, c), weight))| weight * (v[l] - value(own, b, c))).sum();
            (gain, (0..group.len()).map(|l| stage::lane(&p, l)).collect())
        }).collect();
        let gain: f64 = found.iter().map(|f| f.0).sum();
        println!("  exact round at {} totals from {games} games: still missing about {gain:.6}  [{:.0} s]", states.len(), clock.elapsed().as_secs_f64());
        if step < steps {
            for p in found.into_iter().flat_map(|f| f.1) {
                if list.iter().all(|q| q.iter().zip(&p).map(|(a, b)| (a - b).abs()).sum::<f64>() > 0.01) {
                    list.push(p);
                }
            }
            continue;
        }
        equal_totals(&table, 2);
        let millions = 16;
        for n in [2, 3, 4, 5] {
            let won: f64 = (0..millions * 100).into_par_iter().map(|batch| {
                let mut dice = Dice::new(batch << 32 | n as u64);
                let mut won = 0.0;
                for _ in 0..10_000 {
                    let (mut own, mut t) = (0, vec![0; n]);
                    while own < TARGET && t[0] < TARGET {
                        let second = t.get(1).copied().unwrap_or(0);
                        own += dice.draw(&cumulated_list[table.2[place(own, t[0], second)] as usize]);
                        t.iter_mut().for_each(|x| *x += dice.draw(&cq));
                        t.sort_unstable_by(|a, b| b.cmp(a));
                    }
                    won += share(own, t[0], t.iter().filter(|&&x| x == t[0]).count(), 0.5);
                }
                won
            }).sum();
            let p = won / (millions * 1_000_000) as f64;
            println!("{} players, {millions} million games with these choices: wins {p:.5} +/- {:.5}", n + 1, 1.96 * (p * (1.0 - p) / (millions * 1_000_000) as f64).sqrt());
        }
    }
}

fn rounds_to(p: &[f64]) -> f64 {
    let mut r = vec![0.0; TARGET + p.len()];
    for t in (0..TARGET).rev() {
        r[t] = (1.0 + (1..p.len()).map(|x| p[x] * r[t + x]).sum::<f64>()) / (1.0 - p[0]);
    }
    r[0]
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut threads = 6;
    if args[0] == "--threads" {
        threads = args[1].parse().unwrap();
        args.drain(..2);
    }
    rayon::ThreadPoolBuilder::new().num_threads(threads).build_global().unwrap();
    let which = args.get(1).map_or("numbers", String::as_str);
    let r = if which == "full" { Round::full() } else { Round::numbers(15) };
    let (mean, p) = r.best_for_points();
    println!("{which}: {} hands, best for points {mean:.7}, score 0 in {:.4}%, {:.4} rounds to {TARGET}", r.nodes(), 100.0 * p[0], rounds_to(&p));
    let clock = Instant::now();
    match args[0].as_str() {
        "two" => {
            for (name, tie) in [("a tie is shared", 0.5), ("a tie is lost", 0.0), ("a tie is won", 1.0)] {
                if which == "full" && tie != 0.5 {
                    continue; // ten minutes each
                }
                let g = fixed(&p, &p, tie);
                println!("{name}: both maximise points {:.6}", g.get(0, 0));
                println!("  18 points ahead: from 18-0 {:.4}, from 100-82 {:.4}, from 180-162 {:.4}", g.get(18, 0), g.get(100, 82), g.get(180, 162));
                let (g, info) = best_reply(&r, &p, tie);
                println!("  best reply wins {:.6}  [{:.0} s]", g.get(0, 0), clock.elapsed().as_secs_f64());
                if tie == 0.5 {
                    println!("  own total, other total: wins, score 0, mean, standard deviation of the round");
                    for (a, b) in [(0, 0), (110, 160), (110, 135), (110, 110), (110, 85), (110, 60), (150, 150), (180, 180), (190, 190)] {
                        let i = info[a * TARGET + b];
                        println!("  {a:3} {b:3}: {:.4} {:.4} {:6.2} {:6.2}", g.get(a, b), i[0], i[1], i[2]);
                    }
                }
            }
        }
        "three" | "four" => {
            let n = if args[0] == "three" { 3 } else { 4 };
            if n == 3 {
                println!("the same program with two players: best reply wins {:.6}", against_field(&r, &p, 1, Play::Best).0[0]);
                println!("3 players who maximise points: {:.12}", against_field(&r, &p, 2, Play::Same).0[0]);
            }
            let v = against_field(&r, &p, n - 1, Play::Best);
            println!("{n} players, the others maximise points: best reply wins {:.6}  [{:.0} s]", v.0[0], clock.elapsed().as_secs_f64());
            equal_totals(&v, n - 1);
        }
        "list" => from_list(&r, &p, args.get(2).map_or(4, |a| a.parse().unwrap())),
        c => panic!("unknown command {c}"),
    }
}
