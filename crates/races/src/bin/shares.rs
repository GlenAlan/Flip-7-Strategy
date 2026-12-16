//! Win shares in a race to 200 of independent rounds: a second program for the shares of
//! `tools/race/shares.py`, organised differently and written without looking at its output.
//!
//! Scores. For a rule that looks only at the number cards and at whether a Second Chance is held, the
//! identity of the modifiers does not matter while drawing: given that j of them were drawn, every set of j
//! is equally likely. So the state is (numbers, j, Second Chances seen, held), and the modifiers are put in
//! at the end. The optimal rule depends on the modifiers, so there the full state is used, with its own
//! backward induction over a flat array.
//!
//! Race. Each player can be run alone: let N be the first round after which the total is at least the goal
//! and T the total then. The winner is the player with the smallest N and, among those, the largest T. So
//! the race compares independent keys (N, T), and the share against n-1 equal opponents is
//!   sum over keys k of  P_own(k) * ((W(k) + w(k))^n - W(k)^n) / (n w(k)),
//! where w is the opponents' probability of the key and W that of all worse keys.
//! Arithmetic: f64, all terms nonnegative, sums from small to large where it matters.
//!
//! Run: shares   (prints MODEL PLAYERS FIELD OWN SHARE for every pair of rules)

const C: [f64; 13] = [1., 1., 2., 3., 4., 5., 6., 7., 8., 9., 10., 11., 12.];
const FULL: usize = 1 << 13;

fn pop(m: usize) -> usize { m.count_ones() as usize }
fn sum(m: usize) -> usize { (0..13).filter(|n| m >> n & 1 == 1).sum() }
fn plus(q: usize) -> usize { (0..5).filter(|j| q >> j & 1 == 1).map(|j| 2 * j + 2).sum() }
fn points(m: usize, q: usize, bonus: usize) -> usize {
    sum(m) * (1 + (q >> 5 & 1)) + plus(q) + if pop(m) == 7 { bonus } else { 0 }
}

/// Score distribution of a threshold rule t[k-2] for k numbers, with the modifiers lumped.
fn lumped(t: [usize; 5], modifiers: bool, bonus: usize) -> Vec<f64> {
    let (jmax, smax) = if modifiers { (6, 3) } else { (0, 0) };
    let at = |m: usize, j: usize, s: usize, h: usize| ((m * 7 + j) * 4 + s) * 2 + h;
    let mut p = vec![0f64; FULL * 56];
    let mut end = vec![[0f64; 7]; FULL]; // stopped with numbers m and j modifiers
    let mut bust = 0.0;
    p[0] = 1.0;
    // every move adds a bit to m, or raises j, or raises s, or (same m, j, s) uses the held card
    for m in 0..FULL {
        let (k, total) = (pop(m), sum(m));
        if k > 7 { continue; }
        for j in 0..=jmax { for s in 0..=smax { for h in [1usize, 0] {
            let x = p[at(m, j, s, h)];
            if x == 0.0 { continue; }
            let go = k < 7 && (h == 1 || k < 2 || total < t[k - 2]);
            if !go { end[m][j] += x; continue; }
            let cards = (79 - k + (jmax - j) + (smax - s)) as f64;
            let w = x / cards;
            for n in 0..13 {
                if m >> n & 1 == 0 { p[at(m | 1 << n, j, s, h)] += w * C[n]; }
            }
            let dup = (total - k + (m & 1)) as f64; // sum of (copies - 1) of the numbers held
            if h == 1 { p[at(m, j, s, 0)] += w * dup } else { bust += w * dup }
            if j < jmax { p[at(m, j + 1, s, h)] += w * (jmax - j) as f64; }
            if s < smax { p[at(m, j, s + 1, 1)] += w * (smax - s) as f64; }
        }}}
    }
    let mut out = vec![0f64; 172];
    out[0] += bust;
    let sets = |j: usize| (0..64usize).filter(move |q| pop(*q) == j);
    for (m, row) in end.iter().enumerate() { for (j, &x) in row.iter().enumerate() { if x > 0.0 {
        let c = if modifiers { sets(j).count() } else { 1 } as f64;
        for q in sets(j) { out[points(m, q, bonus)] += x / c; if !modifiers { break; } }
    }}}
    out
}

/// Score distribution of the rule with the most expected points (stopping when the two are equal).
fn optimal(modifiers: bool, bonus: usize) -> (Vec<f64>, f64) {
    let (q_all, smax) = if modifiers { (64, 3) } else { (1, 0) };
    let at = |m: usize, q: usize, s: usize, h: usize| ((m * 64 + q) * 4 + s) * 2 + h;
    let mut v = vec![0f64; FULL * 512];
    let mut go = vec![false; FULL * 512];
    for m in (0..FULL).rev() { if pop(m) > 7 { continue; } for q in (0..q_all).rev() { for s in (0..=smax).rev() { for h in 0..2 {
        let stop = points(m, q, bonus) as f64;
        if pop(m) == 7 { v[at(m, q, s, h)] = stop; continue; }
        let left = if modifiers { 6 - pop(q) } else { 0 };
        let cards = (79 - pop(m) + left + smax - s) as f64;
        // work with gains over stopping, so that equal choices compare equal
        let mut gain = 0.0;
        for n in 0..13 {
            if m >> n & 1 == 0 { gain += C[n] * (v[at(m | 1 << n, q, s, h)] - stop); }
            else if h == 1 { gain += (C[n] - 1.0) * (v[at(m, q, s, 0)] - stop); }
            else { gain -= (C[n] - 1.0) * stop; }
        }
        if modifiers { for j in 0..6 { if q >> j & 1 == 0 { gain += v[at(m, q | 1 << j, s, h)] - stop; } } }
        if s < smax { gain += (smax - s) as f64 * (v[at(m, q, s + 1, 1)] - stop); }
        gain /= cards;
        go[at(m, q, s, h)] = gain > 1e-9;
        v[at(m, q, s, h)] = stop + gain.max(0.0);
    }}}}
    let mut p = vec![0f64; FULL * 512];
    p[0] = 1.0;
    let mut out = vec![0f64; 172];
    for m in 0..FULL { if pop(m) > 7 { continue; } for q in 0..q_all { for s in 0..=smax { for h in [1usize, 0] {
        let x = p[at(m, q, s, h)];
        if x == 0.0 { continue; }
        if !go[at(m, q, s, h)] { out[points(m, q, bonus)] += x; continue; }
        let left = if modifiers { 6 - pop(q) } else { 0 };
        let w = x / (79 - pop(m) + left + smax - s) as f64;
        for n in 0..13 {
            if m >> n & 1 == 0 { p[at(m | 1 << n, q, s, h)] += w * C[n]; }
            else if h == 1 { p[at(m, q, s, 0)] += w * (C[n] - 1.0); }
            else { out[0] += w * (C[n] - 1.0); }
        }
        if modifiers { for j in 0..6 { if q >> j & 1 == 0 { p[at(m, q | 1 << j, s, h)] += w; } } }
        if s < smax { p[at(m, q, s + 1, 1)] += w * (smax - s) as f64; }
    }}}}
    (out, v[0])
}

/// Probabilities of the keys (N, T), best key first.
fn keys(d: &[f64], goal: usize) -> Vec<f64> {
    let mut below = vec![0f64; goal];
    below[0] = 1.0;
    let mut out = vec![];
    for _ in 0..400 {
        let mut next = vec![0f64; goal + d.len()];
        for (t, &x) in below.iter().enumerate() { if x > 0.0 { for (s, &y) in d.iter().enumerate() { next[t + s] += x * y; } } }
        out.extend(next[goal..].iter().rev());
        below.copy_from_slice(&next[..goal]);
    }
    out
}

fn share(own: &[f64], field: &[f64], n: i32) -> f64 {
    let mut worse = 0.0;
    let mut total = 0.0;
    for k in (0..own.len()).rev() {
        let w = field[k];
        if own[k] > 0.0 {
            // ((worse + w)^n - worse^n) / (n w), written as a sum so that nothing cancels
            let a = worse + w;
            let mut s = 0.0;
            for i in 0..n { s += a.powi(i) * worse.powi(n - 1 - i); }
            total += own[k] * s / n as f64;
        }
        worse += w;
    }
    total
}

fn main() {
    const D: usize = 1_000_000;
    for (model, modifiers, bonus) in [("full", true, 15), ("numbers", false, 15), ("numbers0", false, 0)] {
        let (rho, v) = optimal(modifiers, bonus);
        let mut list = vec![("rho".to_string(), rho)];
        list.push(("tau".into(), lumped([23, 24, 25, 27, 35], modifiers, bonus)));
        list.push(("tau'".into(), lumped([D, 27, 29, 31, 40], modifiers, bonus)));
        for x in 15..=40 { list.push((x.to_string(), lumped([x; 5], modifiers, bonus))); }
        let mean: f64 = list[0].1.iter().enumerate().map(|(s, p)| s as f64 * p).sum();
        eprintln!("{model}: optimal value {v:.12}, mean of its distribution {mean:.12}");
        let ks: Vec<Vec<f64>> = list.iter().map(|(_, d)| keys(d, 200)).collect();
        for n in 2..=8 { for (i, (f, _)) in list.iter().enumerate() { for (j, (o, _)) in list.iter().enumerate() {
            println!("{model} {n} {f} {o} {:.15}", share(&ks[j], &ks[i], n));
        }}}
    }
}
