//! The model of one round puts a duplicate cancelled by a Second Chance back into the deck. The
//! rules discard it. This measures the difference, for the optimum and for two rules that draw
//! with a Second Chance: stay at 25, and stay when 21 cards of the deck would be duplicates (a
//! rule by Dearlove). It is a separate program and does not use the solver.
//!
//! State: numbers (at most 7), modifiers, Second Chances drawn, held or not, and the multiset of
//! duplicates discarded so far.

use std::collections::HashMap;

/// Values for one (discarded, drawn, held), indexed by modifiers and hand.
type Values = HashMap<(Vec<u8>, u32, u32), Vec<f64>>;

struct Hands {
    masks: Vec<u32>,
    pos: Vec<usize>,
    sum: Vec<u32>,
}

impl Hands {
    fn new() -> Self {
        let mut masks: Vec<u32> = (0..1u32 << 13).filter(|m| m.count_ones() <= 7).collect();
        masks.sort_by_key(|m| std::cmp::Reverse(m.count_ones()));
        let mut pos = vec![usize::MAX; 1 << 13];
        for (i, &m) in masks.iter().enumerate() {
            pos[m as usize] = i;
        }
        let sum = (0..1u32 << 13).map(|m| (0..13).filter(|n| m >> n & 1 == 1).sum()).collect();
        Hands { masks, pos, sum }
    }

    fn score(&self, m: u32, q: u32) -> f64 {
        let plus: u32 = (0..5).filter(|j| q >> j & 1 == 1).map(|j| 2 * j + 2).sum();
        let times = if q >> 5 & 1 == 1 { 2 } else { 1 };
        let bonus = if m.count_ones() == 7 { 15 } else { 0 };
        (self.sum[m as usize] * times + plus + bonus) as f64
    }
}

/// Every sorted list of `size` numbers from 2 to 12 (a 0 or a 1 has no duplicate).
fn multisets(size: usize) -> Vec<Vec<u8>> {
    let mut all: Vec<Vec<u8>> = vec![vec![]];
    for _ in 0..size {
        all = all
            .iter()
            .flat_map(|d| {
                let low = d.last().copied().unwrap_or(2);
                (low..=12).map(move |n| [d.as_slice(), &[n]].concat())
            })
            .collect();
    }
    all
}

#[derive(Clone, Copy)]
enum Rule {
    Optimal,
    /// Stay at this sum of the numbers.
    StayAt(u32),
    /// Stay when this many cards of a full deck would be duplicates: the sum less the number of
    /// non-zero cards.
    Duplicates(u32),
}

/// Expected points of a round. `discard`: whether a cancelled duplicate leaves the deck.
fn round_value(h: &Hands, rule: Rule, discard: bool) -> f64 {
    let width = h.masks.len();
    let mut up: Values = HashMap::new(); // one more duplicate discarded
    let mut answer = 0.0;
    for size in (0..=3usize).rev() {
        let mut cur: Values = HashMap::new();
        for gone in multisets(size) {
            let mut c = [0i32; 13];
            for &n in &gone {
                c[n as usize] += 1;
            }
            if discard && (2..13).any(|n| c[n] > n as i32 - 1) {
                continue; // more duplicates than the deck has
            }
            let need = if discard { gone.iter().fold(0, |m, &n| m | 1u32 << n) } else { 0 };
            for seen in (size as u32..=3).rev() {
                for held in [0u32, 1] {
                    if held + size as u32 > seen {
                        continue;
                    }
                    let more = cur.get(&(gone.clone(), seen + 1, 1));
                    let used: Vec<Option<&Vec<f64>>> = (0..13u8)
                        .map(|n| {
                            let mut g = gone.clone();
                            g.push(n);
                            g.sort();
                            if held == 1 { up.get(&(g, seen, 0)) } else { None }
                        })
                        .collect();
                    let mut a = vec![0f64; width * 64];
                    for q in (0..64u32).rev() {
                        let row = q as usize * width;
                        for (i, &m) in h.masks.iter().enumerate() {
                            let stop = h.score(m, q);
                            if m.count_ones() == 7 || m & need != need {
                                a[row + i] = stop;
                                continue;
                            }
                            let mut left = 6 - q.count_ones() as i32 + 3 - seen as i32;
                            let mut e = 0.0;
                            for n in 0..13usize {
                                let mut k = (n as i32).max(1);
                                if m >> n & 1 == 1 {
                                    k -= 1 + if discard { c[n] } else { 0 };
                                    left += k;
                                    if k > 0 && held == 1 {
                                        e += k as f64 * used[n].expect("solved before")[row + i];
                                    }
                                } else {
                                    left += k;
                                    e += k as f64 * a[row + h.pos[(m | 1 << n) as usize]];
                                }
                            }
                            for j in (0..6).filter(|j| q >> j & 1 == 0) {
                                e += a[(q | 1 << j) as usize * width + i];
                            }
                            if seen < 3 {
                                e += (3 - seen) as f64 * more.expect("solved before")[row + i];
                            }
                            let draw = e / left as f64;
                            let enough = match rule {
                                Rule::Optimal => stop >= draw,
                                Rule::StayAt(t) => h.sum[m as usize] >= t,
                                Rule::Duplicates(d) => h.sum[m as usize] - (m >> 1).count_ones() >= d,
                            };
                            let free = !matches!(rule, Rule::Optimal) && (held == 1 || m.count_ones() < 2);
                            a[row + i] = if enough && !free { stop } else { draw };
                        }
                    }
                    if size == 0 && seen == 0 {
                        answer = a[h.pos[0]];
                    }
                    cur.insert((gone.clone(), seen, held), a);
                }
            }
        }
        up = cur;
    }
    answer
}

pub(crate) fn discard() {
    let h = Hands::new();
    println!("Expected points of one round, by what happens to a duplicate cancelled by a Second Chance\n");
    println!("  {:<42} {:>10} {:>10}", "", "put back", "discarded");
    for (name, rule) in [
        ("optimal", Rule::Optimal),
        ("stay at 25, draw with a Second Chance", Rule::StayAt(25)),
        ("stay at 21 duplicates, same", Rule::Duplicates(21)),
    ] {
        println!("  {name:<42} {:>10.4} {:>10.4}", round_value(&h, rule, false), round_value(&h, rule, true));
    }
}
