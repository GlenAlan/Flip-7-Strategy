//! How much does a player lose in the two-player race without mixing?
//!
//! The first player picks one policy for the round at each pair of totals, and the second
//! knows it and plays the best reply. The best such value is the largest over policies of
//! the smallest over replies. It is bounded by branch and bound: if the best mix draws at a
//! hand with one policy and stops there with another, try both choices for that hand.
//! The mixed value of each part bounds its policies from above.
//!
//! Run: pure [--threads 6] [--tries 200] [numbers]      all totals, bounds for 0-0
//!      pure --at 190 198 [--tries 5000]               one pair, after the equilibrium values

use rayon::prelude::*;
use races::stage::*;
use races::*;
use std::time::Instant;

/// One part of the policies: some hands settled, and its best mix.
struct Part {
    fixed: Vec<u8>,
    stage: Stage,
    /// Reach chance and choice at every node, for each policy kept.
    paths: Vec<(Vec<f64>, Vec<bool>)>,
}

/// Double oracle where the first player must respect `fixed`.
fn settle(r: &Round, w: &mut Work, part: &mut Part) {
    for _ in 0..400 {
        let s = &mut part.stage;
        s.mix();
        s.high = r.solve(&lanes(&[s.row_goal()]), w, Some(&part.fixed)).0[0];
        let row = lane(&r.scores(w), 0);
        let path = r.path(w, 0);
        s.low = 1.0 - r.solve(&lanes(&[s.col_goal()]), w, None).0[0];
        let col = lane(&r.scores(w), 0);
        if s.high - s.low < 1e-9 && s.moved < 1e-9 {
            return;
        }
        let before = s.rows.len();
        s.add_row(row);
        s.add_col(col);
        if s.rows.len() > before {
            part.paths.push(path);
        }
    }
}

/// Smallest value of each policy of the mix over all replies.
fn alone(r: &Round, w: &mut Work, s: &Stage) -> f64 {
    let used: Vec<usize> = (0..s.rows.len()).filter(|&i| s.x[i] > 1e-12).collect();
    let mut best: f64 = 0.0;
    for rows in used.chunks(L) {
        let mut v = [s.v; L];
        loop {
            let goals: Vec<Vec<f64>> = rows.iter().enumerate().map(|(l, &i)| {
                let mut g: Vec<f64> = s.row_next[i].iter().map(|v| 1.0 - v).collect();
                g[0] -= s.rows[i][0] * v[l];
                g
            }).collect();
            let c = r.solve(&lanes(&goals), w, None).0;
            let change = (0..rows.len()).map(|l| (1.0 - c[l] - v[l]).abs()).fold(0.0, f64::max);
            v = c.map(|c| 1.0 - c);
            if change < 1e-13 { break }
        }
        best = v[..rows.len()].iter().cloned().fold(best, f64::max);
    }
    best
}

/// (value reached by a single policy, bound for every single policy, value with mixing).
fn bounds(r: &Round, w: &mut Work, next: &dyn Fn(usize, usize) -> f64, start: [Vec<Scores>; 2], guess: f64, tries: usize, tol: f64) -> (f64, f64, f64) {
    let [_, cols] = start;
    let fixed = vec![0; r.nodes() + r.max + 1];
    let mut root = Part { fixed, stage: Stage::new(next, r.max, vec![], cols, guess), paths: vec![] };
    // A first policy: the best reply to the first policy of the other player.
    root.stage.y = vec![0.0; root.stage.cols.len()];
    root.stage.y[0] = 1.0;
    r.solve(&lanes(&[root.stage.row_goal()]), w, None);
    root.stage.add_row(lane(&r.scores(w), 0));
    root.paths.push(r.path(w, 0));
    settle(r, w, &mut root);
    let mixed = root.stage.high;
    let mut best = alone(r, w, &root.stage);
    let mut open = vec![root];
    let mut closed: f64 = 0.0; // largest bound among the parts given up as good enough
    for _ in 0..tries {
        // The part with the highest bound decides the overall bound.
        let Some(i) = (0..open.len()).max_by(|&i, &j| open[i].stage.high.total_cmp(&open[j].stage.high)) else { break };
        if open[i].stage.high <= best + tol {
            break;
        }
        let part = open.swap_remove(i);
        // The hand at which the mix is most undecided.
        let s = &part.stage;
        let (mut draw, mut stop) = (vec![0.0; part.fixed.len()], vec![0.0; part.fixed.len()]);
        for (x, (reach, draws)) in s.x.iter().zip(&part.paths).filter(|p| *p.0 > 0.0) {
            for i in r.max + 1..reach.len() {
                *if draws[i] { &mut draw[i] } else { &mut stop[i] } += x * reach[i];
            }
        }
        let split = |i: usize| draw[i].min(stop[i]);
        let hand = (r.max + 1..draw.len()).max_by(|&i, &j| split(i).total_cmp(&split(j))).unwrap();
        if split(hand) < 1e-15 {
            closed = closed.max(s.high);
            continue;
        }
        for choice in [1u8, 2] {
            let mut fixed = part.fixed.clone();
            fixed[hand] = choice;
            let keep: Vec<usize> = (0..s.rows.len()).filter(|&i| part.paths[i].1[hand] == (choice == 1)).collect();
            let used: Vec<Scores> = (0..s.cols.len()).filter(|&j| s.y[j] > 0.0).map(|j| s.cols[j].clone()).collect();
            let rows = keep.iter().map(|&i| s.rows[i].clone()).collect();
            let mut child = Part { fixed, stage: Stage::new(next, r.max, rows, used, s.v), paths: keep.iter().map(|&i| part.paths[i].clone()).collect() };
            if child.stage.rows.is_empty() {
                continue;
            }
            settle(r, w, &mut child);
            if child.stage.high > best {
                best = best.max(alone(r, w, &child.stage));
                open.push(child);
            }
        }
    }
    let bound = open.iter().map(|p| p.stage.high).fold(best.max(closed), f64::max);
    (best, bound, mixed)
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut option = |name: &str, n: usize| -> Option<Vec<usize>> {
        let i = args.iter().position(|a| a == name)?;
        let v = args[i + 1..=i + n].iter().map(|a| a.parse().unwrap()).collect();
        args.drain(i..=i + n);
        Some(v)
    };
    let threads = option("--threads", 1).map_or(6, |v| v[0]);
    let tries = option("--tries", 1).map_or(200, |v| v[0]);
    let at = option("--at", 2);
    rayon::ThreadPoolBuilder::new().num_threads(threads).build_global().unwrap();
    let r = Round::numbers(15);
    let greedy = r.best_for_points().1;
    let clock = Instant::now();
    let tol = 1e-6;
    // low: reached by single policies. high: no single policy does better. both: mixing.
    let (mut low, mut high, mut both) = (Grid::new(0.5), Grid::new(0.5), Grid::new(0.5));
    let mut worst = (0.0, 0, 0);
    let mut open = 0;
    for s in (0..2 * TARGET - 1).rev() {
        let all: Vec<usize> = (s.saturating_sub(TARGET - 1)..=s.min(TARGET - 1)).collect();
        let solved: Vec<[f64; 4]> = all.par_iter().map_init(|| r.work(), |w, &a| {
            let b = s - a;
            let mut run = |g: &Grid, tries| bounds(&r, w, &|x, y| g.get(a + x, b + y), [vec![], vec![greedy.clone()]], g.get(a + 1, b), tries, tol);
            let m = run(&both, 0);
            if let Some(t) = &at {
                if t[..] == [a, b] {
                    let (x, y, z) = run(&both, tries);
                    println!("{a}-{b}: with mixing {z:.9}, one policy at least {x:.9}, at most {y:.9}");
                }
                return [0.0, 0.0, m.2, 0.0];
            }
            let (x, y, _) = run(&low, tries);
            let (_, h, _) = run(&high, tries);
            [x, h, m.2, y - x]
        }).collect();
        for (&a, [x, h, m, d]) in all.iter().zip(solved) {
            let b = s - a;
            low.w[a * TARGET + b] = x;
            high.w[a * TARGET + b] = h;
            both.w[a * TARGET + b] = m;
            open += (d > 2.0 * tol) as usize;
            if at.is_none() && m - h > worst.0 {
                worst = (m - h, a, b);
            }
        }
        if at.as_ref().is_some_and(|t| t[0] + t[1] == s) {
            return;
        }
        if s % 10 == 0 || s > 390 {
            eprintln!("totals with sum {s}: {:.0} s, {open} pairs not closed", clock.elapsed().as_secs_f64());
        }
    }
    println!("from 0-0 with mixing {:.9}; with one policy at each pair of totals at least {:.9}, at most {:.9}", both.get(0, 0), low.get(0, 0), high.get(0, 0));
    println!("largest proved loss without mixing {:.6} at {}-{}; {open} of {} pairs not closed to {tol:.0e}  [{:.0} s]", worst.0, worst.1, worst.2, TARGET * TARGET, clock.elapsed().as_secs_f64());
}
