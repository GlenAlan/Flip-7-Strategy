//! Rounds of one player as a graph, solved for any value of the final score.
//!
//! Eight values are handled at once (`Lanes`), because a race needs the same round solved
//! for very many different goals.

pub mod stage;

pub const L: usize = 8;
pub type Lanes = [f64; L];
pub const TARGET: usize = 200;

/// Nodes 0..=max are the final scores. Every other node is a hand; its draws lead to
/// nodes with a smaller index (a duplicate leads to score 0). The last node is the start.
pub struct Round {
    pub max: usize,
    /// Score when stopping at each node (the node itself for final scores).
    stay: Vec<u32>,
    first: Vec<u32>,
    to: Vec<u32>,
    chance: Vec<f64>,
}

/// Memory for one thread.
pub struct Work {
    value: Vec<Lanes>,
    zero: Vec<Lanes>,
    mass: Vec<Lanes>,
    draws: Vec<u8>,
}

fn copies(n: usize) -> usize {
    n.max(1)
}

impl Round {
    /// Number cards only, with or without the 15 points for seven numbers.
    pub fn numbers(bonus: usize) -> Round {
        Round::build(false, bonus)
    }

    /// The full round of the paper: numbers, modifiers and Second Chance. Freeze, Flip
    /// Three and a spare Second Chance go to others, and a cancelled duplicate returns.
    pub fn full() -> Round {
        Round::build(true, 15)
    }

    fn build(full: bool, bonus: usize) -> Round {
        let sum = |m: usize| (0..13).filter(|n| m >> n & 1 == 1).sum::<usize>();
        let score = |m: usize, q: usize| {
            let plus: usize = (0..5).filter(|j| q >> j & 1 == 1).map(|j| 2 * (j + 1)).sum();
            (sum(m) << (q >> 5)) + plus + if m.count_ones() == 7 { bonus } else { 0 }
        };
        let max = score(0b1111111000000, if full { 63 } else { 0 });
        let mut r = Round { max, stay: (0..=max as u32).collect(), first: vec![0; max + 2], to: vec![], chance: vec![] };
        let mut hands: Vec<usize> = (0..1usize << 13).filter(|m| m.count_ones() <= 6).collect();
        hands.sort_by_key(|m| std::cmp::Reverse(m.count_ones()));
        let (mods, chances) = if full { (6, 3) } else { (0, 0) };
        let mut id = std::collections::HashMap::new();
        for seen in (0..=chances).rev() {
            for held in [false, true] {
                if held && seen == 0 {
                    continue;
                }
                for q in (0..1usize << mods).rev() {
                    for &m in &hands {
                        let k = m.count_ones() as usize;
                        let mut cards: Vec<(usize, usize)> = vec![];
                        for n in 0..13 {
                            if m >> n & 1 == 0 {
                                let next = m | 1 << n;
                                cards.push((copies(n), if k == 6 { score(next, q) } else { id[&(seen, held, q, next)] }));
                            } else if copies(n) > 1 {
                                cards.push((copies(n) - 1, if held { id[&(seen, false, q, m)] } else { 0 }));
                            }
                        }
                        cards.extend((0..mods).filter(|j| q >> j & 1 == 0).map(|j| (1, id[&(seen, held, q | 1 << j, m)])));
                        if seen < chances {
                            cards.push((chances - seen, id[&(seen + 1, true, q, m)]));
                        }
                        let left: usize = cards.iter().map(|c| c.0).sum();
                        let mut merged = std::collections::BTreeMap::new();
                        for (w, t) in cards {
                            *merged.entry(t).or_insert(0) += w;
                        }
                        id.insert((seen, held, q, m), r.stay.len());
                        r.stay.push(score(m, q) as u32);
                        for (t, w) in merged {
                            r.to.push(t as u32);
                            r.chance.push(w as f64 / left as f64);
                        }
                        r.first.push(r.to.len() as u32);
                    }
                }
            }
        }
        r
    }

    pub fn nodes(&self) -> usize {
        self.stay.len() - self.max - 1
    }

    pub fn work(&self) -> Work {
        let z = vec![[0.0; L]; self.stay.len()];
        Work { value: z.clone(), zero: z.clone(), mass: z, draws: vec![0; self.stay.len()] }
    }

    /// Best value of the round when a final score x is worth `goal[x]`, and the chance of
    /// score 0 under the policy found. Ties are stops. `fixed` can settle the choice at a
    /// node: 1 draw, 2 stop, 0 free.
    pub fn solve(&self, goal: &[Lanes], w: &mut Work, fixed: Option<&[u8]>) -> (Lanes, Lanes) {
        let top = self.stay.len() - 1;
        for x in 0..=self.max {
            w.value[x] = goal[x];
            w.zero[x] = [(x == 0) as u8 as f64; L];
        }
        for i in self.max + 1..=top {
            let (mut v, mut z) = ([0.0; L], [0.0; L]);
            for e in self.first[i] as usize..self.first[i + 1] as usize {
                let (p, t) = (self.chance[e], self.to[e] as usize);
                let (vt, zt) = (&w.value[t], &w.zero[t]);
                for l in 0..L {
                    v[l] += p * vt[l];
                    z[l] += p * zt[l];
                }
            }
            let s = self.stay[i] as usize;
            let stop = &goal[s];
            let mut bits = 0u8;
            let rule = fixed.map_or(0, |f| f[i]);
            for l in 0..L {
                let draw = i == top || rule == 1 || rule == 0 && v[l] > stop[l];
                bits |= (draw as u8) << l;
                if !draw {
                    v[l] = stop[l];
                    z[l] = (s == 0) as u8 as f64;
                }
            }
            w.value[i] = v;
            w.zero[i] = z;
            w.draws[i] = bits;
        }
        (w.value[top], w.zero[top])
    }

    /// Distribution of the score under the policy of the last `solve`.
    pub fn scores(&self, w: &mut Work) -> Vec<Lanes> {
        let top = self.stay.len() - 1;
        w.mass.fill([0.0; L]);
        w.mass[top] = [1.0; L];
        for i in (self.max + 1..=top).rev() {
            let m = w.mass[i];
            let mut draw = [0.0; L];
            let stop = &mut w.mass[self.stay[i] as usize];
            for l in 0..L {
                if w.draws[i] >> l & 1 == 1 { draw[l] = m[l] } else { stop[l] += m[l] }
            }
            if draw == [0.0; L] {
                continue;
            }
            for e in self.first[i] as usize..self.first[i + 1] as usize {
                let p = self.chance[e];
                let t = &mut w.mass[self.to[e] as usize];
                for l in 0..L {
                    t[l] += p * draw[l];
                }
            }
        }
        w.mass[..=self.max].to_vec()
    }

    /// Score distribution of the policy that maximises points.
    pub fn best_for_points(&self) -> (f64, Vec<f64>) {
        let mut w = self.work();
        let goal: Vec<Lanes> = (0..=self.max).map(|x| [x as f64; L]).collect();
        let v = self.solve(&goal, &mut w, None).0[0];
        (v, self.scores(&mut w).iter().map(|p| p[0]).collect())
    }

    /// For lane `l` of the last `solve` and `scores`: the chance of reaching each node, and
    /// whether the policy draws there.
    pub fn path(&self, w: &Work, l: usize) -> (Vec<f64>, Vec<bool>) {
        (w.mass.iter().map(|m| m[l]).collect(), w.draws.iter().map(|d| d >> l & 1 == 1).collect())
    }
}

/// Share of the win of a player with total `a` if the best opponent has `top` and `n`
/// opponents have it, when the game is over. `tie` is the share of a two-way tie.
pub fn share(a: usize, top: usize, n: usize, tie: f64) -> f64 {
    match a.cmp(&top) {
        std::cmp::Ordering::Greater => 1.0,
        std::cmp::Ordering::Less => 0.0,
        _ => if tie == 0.5 { 1.0 / (n + 1) as f64 } else { tie },
    }
}

/// Table of a two-player race: chance that the first player wins from totals (a, b).
pub struct Grid {
    pub tie: f64,
    pub w: Vec<f64>,
}

impl Grid {
    pub fn new(tie: f64) -> Grid {
        Grid { tie, w: vec![f64::NAN; TARGET * TARGET] }
    }
    pub fn get(&self, a: usize, b: usize) -> f64 {
        if a >= TARGET || b >= TARGET { share(a, b, 1, self.tie) } else { self.w[a * TARGET + b] }
    }
}
