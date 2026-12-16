//! One player, one round, all 94 cards without replacement: the most points. Exact.
//!
//! The player must take every Freeze and Flip Three. A Flip Three drawn during another
//! adds three cards. A Freeze drawn during one waits until no card is left to take. A
//! duplicate cancelled by a Second Chance is discarded with it, and so is a spare one.
//!
//! State: numbers held, modifiers held, Second Chances drawn, one held or not, duplicates
//! cancelled (at most three), and the mode (Flip Threes drawn, Freezes drawn, cards that
//! must be taken). States are solved in groups, the most cards drawn first.
//!
//! Run: short94   (about half a minute and 4 GB with six threads)

use rayon::prelude::*;
use std::collections::HashMap;

type Past = (usize, bool, Vec<usize>); // Second Chances drawn, one held, cards cancelled

fn copies(n: usize) -> usize {
    n.max(1)
}

fn score(mask: usize, q: usize) -> f64 {
    let sum: usize = (0..13).filter(|n| mask >> n & 1 == 1).sum();
    let plus: usize = (0..5).filter(|j| q >> j & 1 == 1).map(|j| 2 * (j + 1)).sum();
    ((sum << (q >> 5)) + plus + if mask.count_ones() == 7 { 15 } else { 0 }) as f64
}

fn main() {
    rayon::ThreadPoolBuilder::new().num_threads(6).build_global().unwrap();
    // Modes (f, z, left). The player chooses if left = 0. Then no Freeze has been drawn.
    let mut modes = vec![(0, 0, 0)];
    for f in 1..=3usize {
        for z in 0..=3 {
            modes.extend((0..=2 * f + 1 - z).filter(|&left| left > 0 || z == 0).map(|left| (f, z, left)));
        }
    }
    modes.sort_by_key(|(f, z, _)| f + z);
    let k = modes.len();
    let mode_id = |m: (usize, usize, usize)| modes.iter().position(|x| *x == m).unwrap();

    let mut pasts: Vec<Past> = vec![];
    for code in 0..14usize.pow(3) {
        // Cards cancelled, in order, written with the digits 0..=13; 0 stands for none.
        let c = [code % 14, code / 14 % 14, code / 196];
        let gone: Vec<usize> = c.iter().filter(|&&d| d > 0).map(|d| d - 1).collect();
        let sorted = c[0] <= c[1] && c[1] <= c[2];
        if sorted && gone.iter().all(|n| gone.iter().filter(|m| *m == n).count() < copies(*n)) {
            for drawn in gone.len()..=3 {
                if drawn > gone.len() { pasts.push((drawn, true, gone.clone())) }
                if !gone.is_empty() || drawn == 0 { pasts.push((drawn, false, gone.clone())) }
            }
        }
    }
    let past_id: HashMap<Past, usize> = pasts.iter().cloned().enumerate().map(|(i, p)| (p, i)).collect();

    // Groups of states with the same numbers and past, by a level that every card raises.
    let mut levels: Vec<Vec<(usize, usize)>> = vec![vec![]; 32];
    let mut place = HashMap::new();
    for mask in (0..1usize << 13).filter(|m| m.count_ones() <= 6) {
        for (i, (drawn, held, gone)) in pasts.iter().enumerate() {
            if gone.iter().all(|n| mask >> n & 1 == 1) {
                let level = 2 * (mask.count_ones() as usize + drawn + gone.len()) + !held as usize;
                place.insert((mask, i), (level, levels[level].len()));
                levels[level].push((mask, i));
            }
        }
    }

    let mut value: Vec<Vec<f64>> = vec![vec![]; 36];
    for level in (0..32).rev() {
        value[level + 4] = vec![]; // no card skips so far
        let mut here = vec![0.0; levels[level].len() * 64 * k];
        here.par_chunks_mut(64 * k).zip(&levels[level]).for_each(|(v, &(mask, past))| {
            let (drawn, held, gone) = &pasts[past];
            let group = |mask: usize, past: Past| {
                let (l, at) = place[&(mask, past_id[&past])];
                &value[l][at * 64 * k..][..64 * k]
            };
            let spare = (*drawn < 3).then(|| group(mask, (drawn + 1, true, gone.clone())));
            // For each number: copies left, numbers held after it, values (None: round over).
            let numbers: Vec<(usize, usize, Option<&[f64]>)> = (0..13).map(|n| {
                let next = mask | 1 << n;
                let left = copies(n) - (next == mask) as usize - gone.iter().filter(|m| **m == n).count();
                let values = if next != mask {
                    (next.count_ones() < 7).then(|| group(next, (*drawn, *held, gone.clone())))
                } else {
                    let mut gone = [&gone[..], &[n]].concat();
                    gone.sort();
                    (*held && left > 0).then(|| group(mask, (*drawn, false, gone)))
                };
                (left, next, values)
            }).collect();
            for q in (0..64usize).rev() {
                let now = score(mask, q);
                // Over all cards but Freeze and Flip Three: copies times the value after the
                // card in each mode (`then`), and if the player is stopped (`stopped`).
                let (mut then, mut stopped, mut ends, mut cards) = (vec![0.0; k], 0.0, 0.0, 0);
                let mut add = |w: usize, values: &[f64], points: f64| {
                    then.iter_mut().zip(values).for_each(|(t, x)| *t += w as f64 * x);
                    stopped += w as f64 * points;
                    cards += w;
                };
                for next in (0..6).map(|j| q | 1 << j).filter(|&next| next != q) {
                    add(1, &v[next * k..][..k], score(mask, next));
                }
                if let Some(values) = spare {
                    add(3 - drawn, &values[q * k..][..k], now);
                }
                let mut over = 0; // cards that end the round: duplicates and the seventh number
                for &(left, next, values) in &numbers {
                    match values {
                        Some(values) => add(left, &values[q * k..][..k], score(next, q)),
                        None => {
                            ends += if next != mask { left as f64 * score(next, q) } else { 0.0 };
                            over += left;
                        }
                    }
                }
                let cards = cards + over;
                for m in (0..k).rev() {
                    let (f, z, left) = modes[m];
                    let mut sum = ends + match left {
                        0 => then[m],
                        1 if z > 0 => stopped,
                        _ => then[mode_id((f, z, left - 1))],
                    };
                    if f < 3 {
                        sum += (3 - f) as f64 * v[q * k + mode_id((f + 1, z, left.max(1) + 2))];
                    }
                    if z < 3 {
                        sum += (3 - z) as f64 * if left <= 1 { now } else { v[q * k + mode_id((f, z + 1, left - 1))] };
                    }
                    let draw = sum / (cards + 6 - f - z) as f64;
                    v[q * k + m] = if left == 0 && draw < now { now } else { draw };
                }
            }
        });
        value[level] = here;
    }
    let (l, at) = place[&(0, past_id[&(0, false, vec![])])];
    println!("{} states x {k} modes: {:.8} points", place.len() * 64, value[l][at * 64 * k + mode_id((0, 0, 0))]);
}
