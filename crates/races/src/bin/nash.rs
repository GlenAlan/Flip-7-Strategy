//! Equilibrium of the two-player race to 200 with independent rounds.
//!
//! In every round both players choose a policy for the round without seeing the other
//! one's cards. If the totals are (a, b) and the round scores x and y, the first player
//! wins with chance V(a + x, b + y), so the round is a matrix game whose strategies are the
//! policies. It is solved by double oracle: keep a few policies for each player, solve the
//! small game as a linear program, add the best reply of each player to the other's mix, and
//! stop when neither reply gains. The best replies come from the exact solver, so the two
//! bounds hold against every policy, not only against those kept.
//!
//! Then one player is held to a single policy at each pair of totals (no mixing), known to
//! the other player, who plays the best reply.
//!
//! Run: nash [--threads 6] [numbers|full]

use rayon::prelude::*;
use races::stage::*;
use races::*;
use std::time::Instant;

fn support(w: &[f64], of: &[Scores]) -> Vec<(f64, Scores)> {
    w.iter().zip(of).filter(|x| *x.0 > 1e-12).map(|(w, p)| (*w, p.clone())).collect()
}

fn mean_of(mix: &[(f64, Scores)]) -> Scores {
    (0..mix[0].1.len()).map(|x| mix.iter().map(|(w, p)| w * p[x]).sum()).collect()
}

/// Value when the first player scores like `p(a, b)` and the second like `q(a, b)`.
fn value_of(p: &dyn Fn(usize, usize) -> Scores, q: &dyn Fn(usize, usize) -> Scores) -> Grid {
    let mut g = Grid::new(0.5);
    for s in (0..2 * TARGET - 1).rev() {
        for a in s.saturating_sub(TARGET - 1)..=s.min(TARGET - 1) {
            let (p, q, b) = (p(a, s - a), q(a, s - a), s - a);
            let mut v = 0.0;
            for (x, px) in p.iter().enumerate().filter(|x| *x.1 > 0.0) {
                for (y, qy) in q.iter().enumerate().filter(|y| x + y.0 > 0 && *y.1 > 0.0) {
                    v += px * qy * g.get(a + x, b + y);
                }
            }
            g.w[a * TARGET + b] = v / (1.0 - p[0] * q[0]);
        }
    }
    g
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut threads = 6;
    if args.first().map(String::as_str) == Some("--threads") {
        threads = args[1].parse().unwrap();
        args.drain(..2);
    }
    rayon::ThreadPoolBuilder::new().num_threads(threads).build_global().unwrap();
    let full = args.first().map(String::as_str) == Some("full");
    let r = if full { Round::full() } else { Round::numbers(15) };
    let (_, greedy) = r.best_for_points();
    let clock = Instant::now();

    // Equilibrium. V(b, a) = 1 - V(a, b), so only a <= b is solved.
    let mut v = Grid::new(0.5);
    let mut mix: Vec<[Vec<(f64, Scores)>; 2]> = vec![[vec![], vec![]]; TARGET * TARGET];
    let mut gap: f64 = 0.0;
    let mut sizes = std::collections::BTreeMap::new();
    for s in (0..2 * TARGET - 1).rev() {
        let all: Vec<usize> = (s.saturating_sub(TARGET - 1)..=s / 2).collect();
        let solved: Vec<Vec<_>> = all.par_chunks(L).map_init(|| r.work(), |w, group| {
            let mut stages: Vec<Stage> = group.iter().map(|&a| {
                let b = s - a;
                let mut start = [vec![greedy.clone()], vec![greedy.clone()]];
                for (a, b) in [(a + 1, b), (a, b + 1)] {
                    if a < TARGET && b < TARGET {
                        for i in 0..2 {
                            start[i].extend(mix[a * TARGET + b][i].iter().map(|m| m.1.clone()));
                        }
                    }
                }
                let [rows, cols] = start;
                Stage::new(&|x, y| v.get(a + x, b + y), r.max, rows, cols, v.get(a + 1, b))
            }).collect();
            solve_stages(&r, w, &mut stages);
            stages.iter().map(|s| (s.v, s.high - s.low, [support(&s.x, &s.rows), support(&s.y, &s.cols)])).collect()
        }).collect();
        for (&a, (value, g, [x, y])) in all.iter().zip(solved.into_iter().flatten()) {
            let b = s - a;
            gap = gap.max(g);
            *sizes.entry((x.len().min(9), y.len().min(9))).or_insert(0) += 1;
            v.w[a * TARGET + b] = value;
            v.w[b * TARGET + a] = 1.0 - value;
            mix[b * TARGET + a] = [y.clone(), x.clone()];
            mix[a * TARGET + b] = [x, y];
        }
        if s % 20 == 0 {
            eprintln!("totals with sum {s}: {:.0} s", clock.elapsed().as_secs_f64());
        }
    }
    println!("equilibrium: V(0,0) = {:.12}, largest gap between the bounds of one round {gap:.1e}  [{:.0} s]", v.get(0, 0), clock.elapsed().as_secs_f64());
    println!("V(a,b) for 50-0 {:.6}, 100-50 {:.6}, 150-100 {:.6}, 190-180 {:.6}", v.get(50, 0), v.get(100, 50), v.get(150, 100), v.get(190, 180));
    println!("policies mixed (first player, second player): pairs of totals with a <= b");
    for (k, n) in &sizes {
        println!("  {k:?}: {n}");
    }
    let mixed: Vec<(usize, usize)> = (0..TARGET * TARGET).map(|i| (i / TARGET, i % TARGET)).filter(|&(a, b)| a <= b && mix[a * TARGET + b].iter().any(|m| m.len() > 1)).collect();
    println!("mixing at {} pairs; the smallest sum of totals is {}, the smallest higher total {}", mixed.len(),
        mixed.iter().map(|(a, b)| a + b).min().unwrap(), mixed.iter().map(|m| m.1).min().unwrap());
    for low in [0, 50, 100, 150, 160, 170, 180, 190] {
        let of = |m: &&(usize, usize)| m.1 >= low && m.1 < if low < 150 { low + 50 } else { low + 10 };
        println!("  higher total from {low}: {} pairs", mixed.iter().filter(of).count());
    }
    let at = |a: usize, b: usize| mean_of(&mix[a * TARGET + b][0]);
    println!("own total, other total: wins, score 0, mean of the equilibrium round");
    for (a, b) in [(0, 0), (110, 160), (110, 110), (110, 60), (150, 150), (180, 180), (190, 190)] {
        let p = at(a, b);
        println!("  {a:3} {b:3}: {:.4} {:.4} {:.2}", v.get(a, b), p[0], p.iter().enumerate().map(|(x, p)| x as f64 * p).sum::<f64>());
    }
    let second = |a: usize, b: usize| mean_of(&mix[a * TARGET + b][1]);
    println!("equilibrium against itself {:.12}", value_of(&at, &second).get(0, 0));
    println!("equilibrium against its best reply {:.12}", held_to(&r, &at));
    let g = |_: usize, _: usize| greedy.clone();
    println!("most points against the equilibrium {:.6}", value_of(&g, &second).get(0, 0));
    println!("most points against its best reply {:.6}", held_to(&r, &g));

    // Single policies. First the likeliest one of each equilibrium mix.
    let likeliest = |a: usize, b: usize| mix[a * TARGET + b][0].iter().max_by(|x, y| x.0.total_cmp(&y.0)).unwrap().1.clone();
    println!("likeliest policy of each mix against its best reply {:.9}", held_to(&r, &likeliest));
    println!("likeliest policy of each mix against the equilibrium {:.9}", value_of(&likeliest, &second).get(0, 0));

    // Then the best single policy that the double oracle finds when the other player knows it.
    let mut u = Grid::new(0.5);
    let mut worst: (f64, usize, usize) = (0.0, 0, 0);
    let mut loss = [0usize; 5];
    for s in (0..2 * TARGET - 1).rev() {
        let all: Vec<usize> = (s.saturating_sub(TARGET - 1)..=s.min(TARGET - 1)).collect();
        let solved: Vec<(f64, f64)> = all.par_iter().map_init(|| r.work(), |w, &a| {
            let b = s - a;
            let m = &mix[a * TARGET + b];
            let start = |i: usize| m[i].iter().map(|m| m.1.clone()).chain([greedy.clone()]).collect::<Vec<_>>();
            let mut stage = [Stage::new(&|x, y| u.get(a + x, b + y), r.max, start(0), start(1), u.get(a + 1, b))];
            solve_stages(&r, w, &mut stage);
            let st = &stage[0];
            let mut best: f64 = 0.0;
            for rows in (0..st.rows.len()).collect::<Vec<_>>().chunks(L) {
                // Value of each policy against the best reply, with the loop at (0, 0).
                let mut v = [st.v; L];
                for _ in 0..200 {
                    let goals: Vec<Vec<f64>> = rows.iter().enumerate().map(|(l, &i)| {
                        let mut g: Vec<f64> = st.row_next[i].iter().map(|v| 1.0 - v).collect();
                        g[0] -= st.rows[i][0] * v[l];
                        g
                    }).collect();
                    let c = r.solve(&lanes(&goals), w, None).0;
                    let change = (0..L).map(|l| (1.0 - c[l] - v[l]).abs()).fold(0.0, f64::max);
                    v = c.map(|c| 1.0 - c);
                    if change < 1e-13 { break }
                }
                best = v[..rows.len()].iter().cloned().fold(best, f64::max);
            }
            (best, st.v)
        }).collect();
        for (&a, (best, mixed)) in all.iter().zip(solved) {
            u.w[a * TARGET + s - a] = best;
            let d = mixed - best;
            loss[if d < 1e-10 { 0 } else if d < 1e-6 { 1 } else if d < 1e-4 { 2 } else if d < 1e-3 { 3 } else { 4 }] += 1;
            if d > worst.0 {
                worst = (d, a, s - a);
            }
        }
    }
    println!("single policy at each pair of totals, known to the other player: wins at least {:.9}", u.get(0, 0));
    println!("  loss in one round against the best mix: pairs below 1e-10, 1e-6, 1e-4, 1e-3, above: {loss:?}; largest {:.2e} at {}-{}", worst.0, worst.1, worst.2);
    println!("[{:.0} s]", clock.elapsed().as_secs_f64());
}
