//! Strategies that others have published for this game, programmed from their own
//! descriptions or source files, to be played against ours in this simulator.
//!
//! A source that gives no rule for an action card gets our own targets (`Aim::Ours`), so
//! that it is not held back by a choice it did not make. Deviations are noted at each rule.
//! One deck only.

use std::sync::OnceLock;

use sim_engine::cards::*;
use sim_engine::strategy::{endgame, rule_target};
use sim_engine::{Card, Config, ParamStrategy, Player, Rng, State, Strategy, StrategySpec, Targeting, variant};

use crate::counting::CountCard;
use crate::levels::intermediate;
use crate::{AnyStrategy, Runner, win_share};

/// The cards a rule takes its odds from.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Pile {
    /// All cards but the ones in front of the player.
    Own,
    /// All cards but the numbers, modifiers and Second Chances in front of anybody.
    Seen,
    /// The cards really left (a full count).
    True,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Fss {
    pub stay_at: i32,
    pub gap: [i32; 7],
    pub danger: i32,
    pub lock: Option<u32>,
    pub must_beat: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Hit {
    Param(ParamStrategy),
    Fss(Fss),
    DirckTuned,
    DirckGap,
    /// Stop at `at[k]` points; `sum`: number cards only; `sc`: always draw with a Second Chance.
    Stop { at: [u32; 7], sum: bool, sc: bool },
    /// Stop with this many numbers, with and without a Second Chance.
    Cards { with: u32, without: u32 },
    WatchHigh,
    Step(Pile),
    Risk(Pile, [f64; 7]),
    MurchEnd,
    Adaptive2222,
    AlefireTally,
    AlefireRace,
    Eppie,
    Gaffney,
    Hub { push: f64, seven: f64 },
    Bolle,
    /// Stop when at least this many cards of the deck would bust the player; `ends`: our end rules.
    Danger { at: u32, ends: bool },
    JunHu,
    Hannay,
    Donald,
    /// Our rules, moved by a slope on the gap between the banked totals, by the bands of
    /// FlipSevenSim and by its danger offset.
    Blend { base: ParamStrategy, slope: f64, gap: [i32; 7], danger: i32 },
    /// One of our rules of any level with its thresholds moved by a slope on the gap between
    /// the banked totals and by `late` points once a rival has banked `from`. `copies` holds the
    /// rule with its thresholds moved by -12 to 12. Where its endgame chart speaks, the chart decides.
    Slide { copies: Vec<CountCard>, slope: f64, from: u32, late: i32 },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Aim {
    Ours(Targeting),
    Fss,
    Dirck,
    Lab,
    LabRisk,
    LabCount,
    LabCountRisk,
    Murch,
    T2222,
    Alefire,
    Eppie,
    Hendrik,
    Hub,
    Bolle,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Published {
    pub name: String,
    pub hit: Hit,
    pub aim: Aim,
}

/// A hand on its own, for looking ahead.
#[derive(Clone, Copy)]
struct Hand {
    numbers: u16,
    mods: u8,
    sc: bool,
}

const PLUS: [u32; 5] = [2, 4, 6, 8, 10];

impl Hand {
    fn of(p: &Player) -> Self {
        Hand { numbers: p.numbers, mods: p.mods, sc: p.second_chance }
    }
    fn k(&self) -> u32 {
        self.numbers.count_ones()
    }
    fn sum(&self) -> u32 {
        (0..13).filter(|n| self.numbers >> n & 1 == 1).sum()
    }
    fn plus(&self) -> u32 {
        (0..5).filter(|i| self.mods >> i & 1 == 1).map(|i| PLUS[i]).sum()
    }
    /// Points without the bonus.
    fn points(&self) -> u32 {
        self.sum() * if self.mods >> 5 & 1 == 1 { 2 } else { 1 } + self.plus()
    }
    fn score(&self) -> f64 {
        self.points() as f64 + if self.k() == 7 { 15.0 } else { 0.0 }
    }
    fn has(&self, card: usize) -> bool {
        card <= 12 && self.numbers >> card & 1 == 1
    }
    /// The hand after a card that is not a duplicate. Freeze and Flip Three change nothing.
    fn with(mut self, card: usize) -> Self {
        match card {
            0..=12 => self.numbers |= 1 << card,
            13..=18 => self.mods |= 1 << (card - 13),
            21 => self.sc = true,
            _ => {}
        }
        self
    }
}

type Cards = [u8; NUM_TYPES];

fn pile(st: &State, seat: usize, which: Pile) -> Cards {
    if which == Pile::True {
        return if st.deck_len > 0 { st.deck } else { st.discard };
    }
    let mut c: Cards = std::array::from_fn(|i| st.deck[i] + st.discard[i] + st.table[i]);
    for (i, p) in st.seats().iter().enumerate() {
        if which == Pile::Seen || i == seat {
            for (t, c) in c.iter_mut().enumerate() {
                let held = match t {
                    0..=12 => p.numbers >> t & 1 == 1,
                    13..=18 => p.mods >> (t - 13) & 1 == 1,
                    21 => p.second_chance,
                    _ => false,
                };
                *c = c.saturating_sub(held as u8);
            }
        }
    }
    c
}

fn size(c: &Cards) -> f64 {
    c.iter().map(|&x| x as f64).sum::<f64>().max(1.0)
}

/// Copies of the hand's own numbers among the cards, divided by their number.
fn risk(h: Hand, c: &Cards) -> f64 {
    (0..13).filter(|&n| h.has(n)).map(|n| c[n] as f64).sum::<f64>() / size(c)
}

/// Average score after one more card.
fn step(h: Hand, c: &Cards) -> f64 {
    let s = h.score();
    let mut e = 0.0;
    for (t, &n) in c.iter().enumerate().filter(|x| *x.1 > 0) {
        let v = match (h.has(t), h.sc) {
            (true, true) => s,
            (true, false) => 0.0,
            _ => h.with(t).score(),
        };
        e += n as f64 * v;
    }
    e / size(c)
}

/// Value of one draw and then at most `depth - 1` more, stopping when that is worth more.
/// Freeze, Flip Three and a second Second Chance are skipped.
fn ahead(h: Hand, c: &mut Cards, depth: u32) -> f64 {
    let (mut e, mut w) = (0.0, 0.0);
    for t in 0..NUM_TYPES {
        if c[t] == 0 || t == 19 || t == 20 || t == 21 && h.sc {
            continue;
        }
        let n = c[t] as f64;
        w += n;
        let next = if h.has(t) {
            if !h.sc {
                continue;
            }
            Hand { sc: false, ..h }
        } else {
            h.with(t)
        };
        e += n * if next.k() == 7 || depth <= 1 {
            next.score()
        } else {
            c[t] -= 1;
            let v = ahead(next, c, depth - 1);
            c[t] += 1;
            v.max(next.score())
        };
    }
    if w == 0.0 { h.score() } else { e / w }
}

/// Expected score after three forced cards (action cards do nothing).
fn after_three(h: Hand, c: &mut Cards, left: u32) -> f64 {
    if left == 0 || h.k() == 7 {
        return h.score();
    }
    let total = size(c);
    let mut e = 0.0;
    for t in 0..NUM_TYPES {
        if c[t] == 0 {
            continue;
        }
        let n = c[t] as f64;
        let next = if h.has(t) {
            if !h.sc {
                continue;
            }
            Hand { sc: false, ..h }
        } else {
            h.with(t)
        };
        c[t] -= 1;
        e += n * after_three(next, c, left - 1);
        c[t] += 1;
    }
    e / total
}

/// strategy-lab's exact chance to bust in three cards drawn together.
fn risk3(h: Hand, c: &Cards) -> Option<f64> {
    let c2 = |x: f64| x * (x - 1.0) / 2.0;
    let c3 = |x: f64| x * (x - 1.0) * (x - 2.0) / 6.0;
    let s: f64 = c[13..].iter().map(|&x| x as f64).sum();
    let k: f64 = (0..13).filter(|&n| h.has(n)).map(|n| c[n] as f64).sum();
    let new: Vec<f64> = (0..13).filter(|&n| !h.has(n)).map(|n| c[n] as f64).collect();
    let (u, sq, cu) = new.iter().fold((0.0, 0.0, 0.0), |a, x| (a.0 + x, a.1 + x * x, a.2 + x * x * x));
    let p = (u * u - sq) / 2.0;
    let t = (u * u * u - 3.0 * u * sq + 2.0 * cu) / 6.0;
    let all = s + k + u;
    if all < 3.0 {
        return None;
    }
    let mut safe = c3(s) + u * c2(s) + p * s + t;
    if h.sc {
        let pairs: f64 = new.iter().map(|&x| c2(x)).sum();
        safe += k * (c2(s) + u * s + p) + (u + s) * pairs - new.iter().map(|&x| c2(x) * x).sum::<f64>();
        // three copies of one new number: two duplicates, so a bust
    }
    Some(1.0 - safe / c3(all))
}

/// Eppie's optimum for one player on the 85 cards without action cards: draw or not, per hand.
fn eppie() -> &'static Vec<bool> {
    static TABLE: OnceLock<Vec<bool>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut v = vec![0f64; 1 << 19];
        let mut hit = vec![false; 1 << 19];
        let mut hands: Vec<u32> = (0..1u32 << 13).filter(|m| m.count_ones() <= 7).collect();
        hands.sort_by_key(|m| std::cmp::Reverse(m.count_ones()));
        for q in (0..64u32).rev() {
            for &m in &hands {
                let i = (m | q << 13) as usize;
                let h = Hand { numbers: m as u16, mods: q as u8, sc: false };
                v[i] = h.score();
                if h.k() == 7 {
                    continue;
                }
                let mut e = 0.0;
                for n in 0..13u32 {
                    if m >> n & 1 == 0 {
                        e += n.max(1) as f64 * v[i | 1 << n];
                    }
                }
                for j in 0..6u32 {
                    if q >> j & 1 == 0 {
                        e += v[i | 1 << (13 + j)];
                    }
                }
                e /= (85 - h.k() - q.count_ones()) as f64;
                hit[i] = e > v[i];
                v[i] = v[i].max(e);
            }
        }
        hit
    })
}

/// What a rule can see of the table.
struct View<'a> {
    st: &'a State,
    seat: usize,
    h: Hand,
    score: i64,
    banked: i64,
    /// Largest banked total of the others.
    best: i64,
    /// Largest projected total of the others.
    proj: i64,
    /// Largest projected total among the others who stopped or were frozen (or bust).
    done: i64,
}

impl<'a> View<'a> {
    fn new(st: &'a State, seat: usize) -> Self {
        let p = &st.players[seat];
        let others = || (0..st.cfg.n()).filter(move |&i| i != seat);
        View {
            st,
            seat,
            h: Hand::of(p),
            score: p.round_score() as i64,
            banked: p.total as i64,
            best: others().map(|i| st.players[i].total).max().unwrap_or(0) as i64,
            proj: others().map(|i| st.projected(i)).max().unwrap_or(0) as i64,
            done: others().filter(|&i| !st.players[i].is_active()).map(|i| st.projected(i)).max().unwrap_or(0) as i64,
        }
    }
    fn pile(&self, which: Pile) -> Cards {
        pile(self.st, self.seat, which)
    }
    fn mine(&self) -> i64 {
        self.banked + self.score
    }
}

fn band(gap: i64) -> usize {
    [-75, -40, -15, 15, 40, 75].iter().filter(|&&e| e < gap).count()
}

impl Hit {
    fn hit(&self, v: &View) -> bool {
        let (h, k, score) = (v.h, v.h.k(), v.score as f64);
        match self {
            Hit::Param(p) => p.hit(v.st, v.seat),
            Hit::Fss(f) => {
                if f.must_beat && v.done >= 200 && v.mine() <= v.done {
                    return true;
                }
                if f.lock.is_some_and(|l| v.mine() >= 200 && v.mine() - v.proj >= l as i64) {
                    return false;
                }
                let t = f.stay_at as i64 + f.gap[band(v.banked - v.best)] as i64 + if v.best >= 160 { f.danger as i64 } else { 0 };
                h.sc || v.score < t
            }
            // The text: the exception looks at active opponents too.
            Hit::DirckTuned => h.sc || (v.proj > 200 && v.proj > v.mine()) || score < 25.0 + 0.1 * (v.best - v.banked) as f64,
            Hit::Slide { .. } => unreachable!("Published plays this one"),
            Hit::DirckGap => h.sc || score < 25.0 + 0.1 * (v.best - v.banked) as f64,
            Hit::Stop { at, sum, sc } => *sc && h.sc || (if *sum { h.sum() } else { v.score as u32 }) < at[k as usize],
            Hit::Cards { with, without } => k < if h.sc { *with } else { *without },
            Hit::WatchHigh => h.sc || !(k >= 5 || k >= 3 && (h.numbers >> 8).count_ones() >= 2),
            Hit::Step(p) => step(h, &v.pile(*p)) > score,
            Hit::Risk(p, limit) => h.sc || risk(h, &v.pile(*p)) < limit[k as usize],
            Hit::MurchEnd => {
                let c = v.pile(Pile::Seen);
                let ev = step(h, &c) > score;
                let r = if h.sc { 0.0 } else { risk(h, &c) };
                let lead = v.best.max(v.banked);
                if lead < 140 {
                    ev
                } else if v.banked == lead {
                    ev && r < 0.25
                } else if v.mine() >= 200 {
                    false
                } else {
                    ev || r < 0.5
                }
            }
            Hit::Adaptive2222 => {
                if h.sc {
                    return true;
                }
                let c = v.pile(Pile::True);
                if v.done.max(v.best) >= 200 {
                    let r = risk(h, &c);
                    k == 6 && r < 0.5 || r <= 0.30
                } else {
                    step(h, &c) > score
                }
            }
            Hit::AlefireTally => {
                const T: [[u32; 6]; 5] = [[23, 21, 20, 22, 22, 21], [24, 23, 21, 23, 23, 22], [25, 24, 22, 24, 23, 23], [27, 26, 24, 25, 24, 24], [36, 35, 33, 31, 30, 30]];
                let plus = match h.plus() {
                    0 => 0,
                    1..=5 => 1,
                    _ => 2,
                };
                h.sc || k < 2 || h.sum() < T[k as usize - 2][plus + if h.mods >> 5 & 1 == 1 { 3 } else { 0 }]
            }
            // The value of drawing looks three cards ahead instead of to the end.
            Hit::AlefireRace => h.sc && v.st.active > 1 || alefire_value(v) > score,
            Hit::Eppie => eppie()[h.numbers as usize | (h.mods as usize) << 13],
            Hit::Gaffney => {
                let at = match v.banked - v.best {
                    70.. => 10,
                    20..=69 => 20,
                    -19..=19 => 30,
                    -49..=-20 => 40,
                    _ => i64::MAX,
                };
                h.sc || v.score < at
            }
            Hit::Hub { push, seven } => {
                if v.mine() >= 200 {
                    return false;
                }
                let c = v.pile(Pile::True);
                let eff = risk(h, &c) * if h.sc { 0.25 } else { 1.0 };
                if k == 6 && eff < *seven {
                    return true;
                }
                let (mut safe, mut gain) = (0.0, 0.0);
                for t in (0..NUM_TYPES).filter(|&t| !h.has(t)) {
                    let n = c[t] as f64;
                    safe += n;
                    gain += n * match t {
                        0..=12 => t as f64,
                        13..=17 => PLUS[t - 13] as f64,
                        18 => h.sum() as f64,
                        _ => 2.0,
                    };
                }
                let leader = v.best.max(v.banked);
                let push = push + if leader - v.banked > 55 { 3.0 } else { 0.0 } + if leader > 160 { 1.5 } else { 0.0 };
                (1.0 - eff) * if safe > 0.0 { gain / safe } else { 0.0 } - eff * score > -push
            }
            Hit::Bolle => {
                let c = v.pile(Pile::True);
                let r = if h.sc { 0.0 } else { risk(h, &c) };
                let m = (v.mine() - v.proj) as f64 / 200.0;
                step(h, &c) - score + (1.0 - r) * (-m).clamp(0.0, 1.0) * 4.0 - r * m.clamp(0.0, 1.0) * 80.0 > 0.0
            }
            Hit::Danger { at, ends } => {
                if let Some(x) = endgame(v.st, v.seat, *ends, *ends, 0) {
                    return x;
                }
                h.sc || h.sum() - (h.numbers >> 1).count_ones() < *at
            }
            // A Second Chance counts as 20 points; the average runs over all cards.
            Hit::JunHu => {
                let c = v.pile(Pile::Own);
                let worth = |t: usize| match t {
                    0..=12 => t as f64,
                    13..=17 => PLUS[t - 13] as f64,
                    18 => h.sum() as f64,
                    21 => 20.0,
                    _ => 0.0,
                };
                let mean = (0..NUM_TYPES).map(|t| c[t] as f64 * worth(t)).sum::<f64>() / size(&c);
                h.sc || (1.0 - risk(h, &c)) * (score + mean) > score
            }
            Hit::Hannay => v.done >= 200 && v.mine() < v.done || h.sc || h.sum() < 23,
            Hit::Donald => !(k >= 5 || (h.numbers >> 10).count_ones() >= 3),
            Hit::Blend { base, slope, gap, danger } => {
                let g = v.banked - v.best;
                let x = (-slope * g as f64).round() as i32 + gap[band(g)] + if v.best >= 160 { *danger } else { 0 };
                base.hit_shifted(v.st, v.seat, x)
            }
        }
    }
}

fn alefire_value(v: &View) -> f64 {
    let mut c = v.pile(Pile::True);
    let value = ahead(v.h, &mut c, 3);
    let threat = v.proj >= 200 || (0..v.st.cfg.n()).any(|i| i != v.seat && v.st.players[i].is_active() && v.st.players[i].number_count() == 6);
    if !threat {
        value
    } else if v.mine() >= v.proj {
        value - 6.0
    } else {
        value + 0.25 * (v.proj - v.mine()).min(40) as f64
    }
}

/// The candidate with the largest key, scanning clockwise from the next seat, oneself last.
fn best(st: &State, seat: usize, cand: u64, own: bool, key: impl Fn(usize) -> f64) -> usize {
    let n = st.cfg.n();
    let mut top: Option<(usize, f64)> = None;
    for i in (1..=n).map(|d| (seat + d) % n).filter(|&i| cand >> i & 1 == 1 && (own || i != seat)) {
        let x = key(i);
        if top.is_none_or(|t| x > t.1) {
            top = Some((i, x));
        }
    }
    top.map_or(seat, |t| t.0)
}

impl Aim {
    fn target(&self, hit: &Hit, st: &State, seat: usize, card: Card, cand: u64) -> usize {
        let v = View::new(st, seat);
        let p = |i: usize| &st.players[i];
        let h = |i: usize| Hand::of(p(i));
        let banked = |i: usize| p(i).total as f64;
        let points = |i: usize| p(i).round_score() as f64;
        let proj = |i: usize| st.projected(i) as f64;
        let can_self = cand >> seat & 1 == 1;
        let others = |key: &dyn Fn(usize) -> f64| best(st, seat, cand, false, key);
        let truly = || pile(st, seat, Pile::True);
        let gift = card == SECOND_CHANCE;
        let freeze = card == FREEZE;
        let high = |i: usize| (p(i).numbers >> 8).count_ones() as f64;
        match self {
            Aim::Ours(t) => {
                if card == FLIP_THREE && can_self && t.flips_self(p(seat)) { seat } else { rule_target(st, seat, t.rule_for(card), cand) }
            }
            Aim::Fss if gift => others(&|_| 0.0),
            Aim::Fss => others(&|i| banked(i) * 1000.0 + points(i)),
            Aim::Dirck if gift => others(&|i| -banked(i)),
            Aim::Dirck if !freeze && can_self && v.h.numbers == 0 && v.h.mods == 0 => seat,
            Aim::Dirck => others(&banked),
            Aim::Lab | Aim::LabRisk | Aim::LabCount | Aim::LabCountRisk if gift => others(&|i| -banked(i)),
            Aim::Lab | Aim::LabRisk if freeze => {
                if can_self && !hit.hit(&v) { seat } else { others(&|i| p(i).number_count() as f64) }
            }
            Aim::LabCount | Aim::LabCountRisk if freeze => {
                let win = v.mine() >= 200 && v.proj < v.mine();
                if can_self && (win || !hit.hit(&v) && v.score > 0) { seat } else { others(&|i| 5.0 * p(i).number_count() as f64 + proj(i) / 20.0) }
            }
            Aim::LabRisk | Aim::LabCountRisk if can_self && flips_self_by_risk(st, seat, &v) => seat,
            Aim::Lab | Aim::LabRisk => others(&|i| high(i) - if p(i).second_chance || p(i).number_count() == 6 { 10.0 } else { 0.0 }),
            Aim::LabCount | Aim::LabCountRisk => {
                let c = truly();
                let key = |i: usize| {
                    let r = risk(h(i), &c);
                    let k = p(i).number_count() as f64;
                    let bust = if p(i).second_chance { 3.0 * r * r * (1.0 - r) + r * r * r } else { 1.0 - (1.0 - r).powi(3) };
                    if i == seat {
                        0.35 - bust + if k == 6.0 { 0.4 } else { 0.0 }
                    } else {
                        bust * (1.0 + points(i) / 35.0 + banked(i) / 200.0) - (k - 3.0).max(0.0) / 3.0 * (1.0 - bust)
                    }
                };
                // with the suffix the answer "another" leaves the choice among the others
                best(st, seat, cand, *self == Aim::LabCount, key)
            }
            Aim::Murch if gift => others(&|i| -proj(i)),
            Aim::Murch => {
                let r = if v.h.sc { 0.0 } else { risk(v.h, &v.pile(Pile::Seen)) };
                let me = if freeze { v.score >= 15 && r > 0.35 } else { v.h.k() <= 2 && r < 0.15 };
                if me && can_self { seat } else { others(&|i| p(i).number_count() as f64 * 1000.0 + proj(i)) }
            }
            // "Total" in their program is the projected total once a player has stopped, and
            // banked otherwise; every candidate here is active.
            Aim::T2222 if gift => others(&|i| -banked(i)),
            Aim::T2222 if freeze => {
                let t = others(&banked);
                if can_self && banked(seat) > banked(t) && !v.h.sc && risk(v.h, &truly()) > 0.5 { seat } else { t }
            }
            Aim::T2222 => {
                let c = truly();
                let likely = |i: usize| risk3(h(i), &c).unwrap_or(0.0) > 0.8;
                others(&|i| banked(i) + if likely(i) { 10_000.0 } else { 0.0 })
            }
            Aim::Alefire if gift => others(&|_| 0.0),
            Aim::Alefire if freeze => others(&|i| proj(i) + if p(i).number_count() == 6 { 10_000.0 + 100.0 * points(i) } else { 0.0 }),
            Aim::Alefire => {
                if can_self && alefire_value(&v) > v.score as f64 { seat } else { others(&proj) }
            }
            Aim::Eppie if gift => others(&|_| 0.0),
            Aim::Eppie if freeze => others(&|i| banked(i) * 10.0 + p(i).number_count() as f64),
            Aim::Eppie => {
                let t = others(&|i| p(i).number_count() as f64 * 1000.0 + banked(i));
                if p(t).number_count() >= 3 || !can_self { t } else { seat }
            }
            Aim::Hendrik if gift => others(&|i| -banked(i)),
            Aim::Hendrik if freeze => others(&banked),
            Aim::Hendrik => {
                if can_self && v.h.k() <= 2 { seat } else { others(&points) }
            }
            Aim::Hub if gift => others(&|i| -banked(i)),
            Aim::Hub if freeze => others(&|i| banked(i) * 0.3 + points(i) * 1.5),
            Aim::Hub => {
                let c = truly();
                if can_self && v.h.k() <= 2 && risk(v.h, &c) < 0.16 {
                    seat
                } else {
                    others(&|i| risk(h(i), &c) * 120.0 + points(i) * 0.5 - if p(i).second_chance { 25.0 } else { 0.0 })
                }
            }
            Aim::Bolle if gift => others(&|i| -proj(i)),
            Aim::Bolle if freeze => {
                if can_self && v.h.k() > 0 && !hit.hit(&v) { seat } else { others(&proj) }
            }
            Aim::Bolle => {
                let mut c = truly();
                let after: Vec<f64> = (0..st.cfg.n()).map(|i| if cand >> i & 1 == 1 { banked(i) + after_three(h(i), &mut c, 3) } else { 0.0 }).collect();
                let value = |t: usize| {
                    let at = |i: usize| if i == t { after[i] } else { proj(i) };
                    at(seat) - (0..st.cfg.n()).filter(|&i| i != seat).map(at).fold(f64::MIN, f64::max)
                };
                best(st, seat, cand, true, value)
            }
        }
    }
}

/// strategy-lab's rule for taking a Flip Three oneself ("-flip-risk").
fn flips_self_by_risk(st: &State, seat: usize, v: &View) -> bool {
    let c = pile(st, seat, Pile::True);
    let k = v.h.k();
    let Some(r) = risk3(v.h, &c) else {
        let high = (v.h.numbers >> 8).count_ones();
        return k <= 1 && high == 0 || v.h.sc && (k <= 3 || k == 6);
    };
    let other = (0..st.cfg.n()).any(|i| {
        let p = &st.players[i];
        i != seat && p.is_active() && p.number_count() != 6 && st.projected(i) as i64 >= v.mine() + 10 && risk3(Hand::of(p), &c).unwrap_or(0.0) >= 0.65
    });
    if other {
        return false;
    }
    let chase = v.done >= 200 && v.mine() <= v.done;
    k == 6 && v.h.sc || r <= if chase { 0.45 } else { 0.20 } && (k <= 3 || k == 6 || chase)
}

impl Strategy for Published {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        if let Hit::Slide { copies, slope, from, late } = &mut self.hit {
            let best = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.players[i].total).max().unwrap_or(0);
            let gap = best as f64 - st.players[seat].total as f64;
            let mut d = (*slope * gap).round() as i32 + if best >= *from { *late } else { 0 };
            if copies[12].end.cell(st, seat).is_some() {
                d = 0;
            }
            return copies[(d.clamp(-12, 12) + 12) as usize].hit(st, seat, rng);
        }
        self.hit.hit(&View::new(st, seat))
    }
    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, _: &mut Rng) -> usize {
        self.aim.target(&self.hit, st, seat, card, candidates)
    }
}

/// One published strategy. `main`: the one that stands for its author at mixed tables.
#[derive(Clone, Debug)]
pub struct Entry {
    pub name: String,
    pub strategy: AnyStrategy,
    pub main: bool,
}

fn entry(name: &str, hit: Hit, aim: Aim, main: bool) -> Entry {
    Entry { name: name.into(), strategy: AnyStrategy::Published(Box::new(Published { name: name.into(), hit, aim })), main }
}

const NONE: [i32; 7] = [0; 7];

/// FlipSevenSim: 0 the simple threshold, 1 the short table rule, 2 the fully tuned rule.
/// Parameters exist for two to six players; larger tables use those for six.
fn fss(n: usize, level: u32) -> Hit {
    let i = n.clamp(2, 6) - 2;
    let stay_at = [25, 28, 29, 30, 30][i];
    Hit::Fss(match level {
        0 => Fss { stay_at, gap: NONE, danger: 0, lock: None, must_beat: false },
        1 => Fss { stay_at, gap: [5, 5, 0, 0, 0, -5, -5], danger: 5, lock: Some(25), must_beat: true },
        _ => Fss {
            stay_at,
            gap: [[2, 6, 2, 2, 0, -2, 0], [0, 2, 2, 0, -2, -6, -10], [12, 2, 2, 0, -2, -6, -8], [10, 0, 0, 0, -4, -8, -12], [14, 0, 0, 0, -4, -8, 14]][i],
            danger: 5,
            lock: Some([20, 30, 30, 30, 20][i]),
            must_beat: true,
        },
    })
}

/// Every published strategy for tables of `n`.
pub fn all(n: usize) -> Vec<Entry> {
    let ours = || Aim::Ours(intermediate(n).targeting);
    let by_count = [1.1, 1.1, 0.22, 0.23, 0.24, 0.25, 0.34];
    let sum = |at: u32| Hit::Stop { at: [at; 7], sum: true, sc: true };
    vec![
        entry("FlipSevenSim, table rule", fss(n, 1), Aim::Fss, true),
        entry("FlipSevenSim, fully tuned", fss(n, 2), Aim::Fss, false),
        entry("Van den Ende, final rule", Hit::DirckTuned, Aim::Dirck, true),
        entry("Van den Ende, 25 + 0.1 gap", Hit::DirckGap, Aim::Dirck, false),
        entry("2222-42, adaptive", Hit::Adaptive2222, Aim::T2222, true),
        entry("strategy-lab, count, best targets", Hit::Step(Pile::True), Aim::LabCountRisk, true),
        entry("strategy-lab, count, plain targets", Hit::Step(Pile::True), Aim::LabCount, false),
        entry("strategy-lab, watch high", Hit::WatchHigh, Aim::Lab, false),
        entry("strategy-lab, bank 30", Hit::Stop { at: [30; 7], sum: false, sc: false }, Aim::Lab, false),
        entry("Murch, bust risk 25%", Hit::Risk(Pile::Seen, [0.25; 7]), Aim::Murch, true),
        entry("Murch, one card ahead", Hit::Step(Pile::Seen), Aim::Murch, false),
        entry("Murch, with end rule", Hit::MurchEnd, Aim::Murch, false),
        entry("Murch, risk by number of cards", Hit::Risk(Pile::Own, by_count), Aim::Murch, false),
        entry("AleFire99, race-aware", Hit::AlefireRace, Aim::Alefire, true),
        entry("AleFire99, tally card", Hit::AlefireTally, ours(), false),
        entry("Eppie, one-round optimum", Hit::Eppie, Aim::Eppie, true),
        entry("flip_seven_bots, risk-adjusted", Hit::Bolle, Aim::Bolle, true),
        entry("flip7-hub, balanced", Hit::Hub { push: 1.5, seven: 0.52 }, Aim::Hub, true),
        entry("Goh, one card ahead", Hit::Step(Pile::Own), ours(), true),
        entry("jdettinger, risk 22%, full count", Hit::Risk(Pile::True, [0.22; 7]), ours(), true),
        entry("King Panda, 25, or 35 with six", Hit::Stop { at: [25, 25, 25, 25, 25, 25, 35], sum: true, sc: true }, ours(), true),
        entry("gaffney2010, by the gap", Hit::Gaffney, ours(), true),
        entry("lilian-miakito, 5 or 4 cards", Hit::Cards { with: 5, without: 4 }, ours(), true),
        entry("KCClarke, 22", sum(22), ours(), true),
        entry("Dearlove, 21 cards would bust", Hit::Danger { at: 21, ends: false }, ours(), true),
        entry("Hendrik J, 23", sum(23), Aim::Hendrik, true),
        entry("Hannay, 23 and chase", Hit::Hannay, ours(), false),
        entry("Jun Hu, one card ahead", Hit::JunHu, ours(), true),
        entry("donald323, best of 575", Hit::Donald, ours(), true),
    ]
}

/// A rule of ours with its thresholds moved as in [`Hit::Slide`].
pub fn slide(name: &str, rule: &CountCard, slope: f64, from: u32, late: i32) -> (String, AnyStrategy) {
    let copies = (-12i32..=12)
        .map(|d| {
            let base = ParamStrategy { stay_at: rule.base.stay_at.map(|t| if t >= 200 { t } else { (t as i32 + d).clamp(0, 199) as u8 }), ..rule.base };
            CountCard::new(base, rule.memory, rule.per_point).with_late(rule.late).with_end(rule.end)
        })
        .collect();
    let aim = Aim::Ours(rule.base.targeting);
    (name.into(), AnyStrategy::Published(Box::new(Published { name: name.into(), hit: Hit::Slide { copies, slope, from, late }, aim })))
}

/// Ideas of others put into our own rules.
pub fn blends(n: usize) -> Vec<(String, AnyStrategy)> {
    let sigma = intermediate(n);
    let plain = |at: u8, ends: bool| ParamStrategy { stay_at: [255, at, at, at, at, at], sc_hit: true, endgame: ends, chase: ends, lead: 0, adapt: 0, push: 0, targeting: sigma.targeting };
    let mut out: Vec<(String, Hit)> = Vec::new();
    let blend = |base, slope, gap, danger| Hit::Blend { base, slope, gap, danger };
    for (name, base) in [("heuristic", sigma), ("25, no end rules", plain(25, false)), ("27, no end rules", plain(27, false)), ("27, two end rules", plain(27, true))] {
        for slope in [-0.05, 0.0, 0.02, 0.05, 0.1, 0.15, 0.2] {
            out.push((format!("{name}, gap slope {slope:+.2}"), blend(base, slope, NONE, 0)));
        }
    }
    out.push(("heuristic + FlipSevenSim bands".into(), blend(sigma, 0.0, [5, 5, 0, 0, 0, -5, -5], 0)));
    out.push(("heuristic + half of the bands".into(), blend(sigma, 0.0, [2, 2, 0, 0, 0, -2, -2], 0)));
    out.push(("heuristic, only earlier when ahead".into(), blend(sigma, 0.0, [0, 0, 0, 0, 0, -3, -5], 0)));
    for d in [2, 3, 5] {
        out.push((format!("heuristic + {d} once a rival banked 160"), blend(sigma, 0.0, NONE, d)));
    }
    for lead in [10, 25] {
        out.push((format!("heuristic + lead of {lead} to stop at 200"), Hit::Param(ParamStrategy { lead, ..sigma })));
    }
    for at in [20, 21, 22, 23, 24, 25, 26] {
        out.push((format!("{at} cards would bust"), Hit::Danger { at, ends: false }));
        out.push((format!("{at} cards would bust, two end rules"), Hit::Danger { at, ends: true }));
    }
    for at in [24, 25, 26, 27, 28, 29] {
        out.push((format!("threshold {at}"), Hit::Param(plain(at, false))));
        out.push((format!("threshold {at}, two end rules"), Hit::Param(plain(at, true))));
    }
    out.into_iter()
        .map(|(name, hit)| {
            let s = match hit {
                Hit::Param(p) => StrategySpec::Param(p).into(),
                hit => AnyStrategy::Published(Box::new(Published { name: name.clone(), hit, aim: Aim::Ours(sigma.targeting) })),
            };
            (name, s)
        })
        .collect()
}

/// Win share of `hero` with the given opponents, averaged over the hero's seats.
fn share(cfg: Config, hero: &AnyStrategy, others: &[AnyStrategy], seed: u32, games: u64) -> f64 {
    let n = cfg.n();
    (0..n)
        .map(|r| {
            let mut s = others.to_vec();
            s.insert(r, hero.clone());
            win_share(&Runner::Cpu.run(cfg, &s, seed, r as u64 * games, games), r)
        })
        .sum::<f64>()
        / n as f64
}

/// The authors' own results, played in this simulator under their conditions as far as it
/// can take them on, to check that the rules above are theirs.
pub fn claims(seed: u32, games: u64, line: &mut dyn FnMut(String)) {
    let pct = |x: f64| format!("{:.2}", 100.0 * x);
    line(format!("\nResults reported by the authors, and the same matches here ({games} games per seat)"));
    line("FlipSevenSim (no Freeze in the deck, another round after a tie): against a table of its simple rule".into());
    for n in 2..=6 {
        let mut cfg = Config::new(n);
        cfg.rules = variant::NO_FREEZE | variant::TIE_REPLAY;
        let s = |l| entry("", fss(n, l), Aim::Fss, false).strategy;
        let f = vec![s(0); n - 1];
        let theirs = [(54.236, 54.580), (37.493, 37.330), (28.696, 28.532), (23.217, 23.133), (19.682, 19.859)][n - 2];
        line(format!("  {n} players: table rule {:.2}, here {}; fully tuned {:.2}, here {}", theirs.0, pct(share(cfg, &s(1), &f, seed, games)), theirs.1, pct(share(cfg, &s(2), &f, seed, games))));
    }
    let murch = |h| entry("", h, Aim::Murch, false).strategy;
    let (ev, risk) = (murch(Hit::Step(Pile::Seen)), murch(Hit::Risk(Pile::Seen, [0.25; 7])));
    line(format!("Murch, two players: one card ahead 50.4, here {}", pct(share(Config::new(2), &ev, std::slice::from_ref(&risk), seed, games))));
    for (n, theirs) in [(4, 25.6), (6, 17.4)] {
        let mut t = vec![ev.clone(); n / 2];
        t.extend(vec![risk.clone(); n / 2 - 1]);
        let mut total = 0.0;
        for r in 0..t.len() {
            t.rotate_left(1);
            total += share(Config::new(n), &risk, &t, seed ^ r as u32, games / t.len() as u64);
        }
        line(format!("Murch, {n} players, half of each: risk 25% {theirs}, here {}", pct(total / t.len() as f64)));
    }
    let lab = |h, a| entry("", h, a, false).strategy;
    let four = lab(Hit::Cards { with: 4, without: 4 }, Aim::Lab);
    let thirty = lab(Hit::Stop { at: [30; 7], sum: false, sc: false }, Aim::Lab);
    let high = lab(Hit::WatchHigh, Aim::Lab);
    let freq = lab(Hit::Step(Pile::Own), Aim::Lab);
    let count = lab(Hit::Step(Pile::True), Aim::Lab);
    let targets = lab(Hit::Step(Pile::True), Aim::LabCount);
    let always = lab(Hit::Cards { with: 7, without: 7 }, Aim::Lab);
    line("strategy-lab, four players (their standard errors are 1.4; they deal no first card)".into());
    let tables = [vec![four.clone(), thirty.clone(), high.clone()], vec![always, high, freq.clone()], vec![thirty, freq, targets.clone()]];
    for (name, hero) in [("count-targets", targets), ("count-ev", count), ("bank-four", four)] {
        let c: Vec<String> = tables.iter().map(|t| pct(share(Config::new(4), &hero, t, seed, games))).collect();
        line(format!("  {name:<14} against the first three line-ups, here {}", c.join(", ")));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn risk_of_three_cards_is_the_sum_over_all_triples() {
        for h in [Hand { numbers: 1 << 12 | 1 << 5, mods: 0, sc: false }, Hand { numbers: 1 << 12 | 1 << 11 | 1 << 3, mods: 0, sc: true }] {
            let c: Cards = std::array::from_fn(|t| copies_per_deck(t as Card) - h.has(t) as u8);
            let all: Vec<usize> = (0..NUM_TYPES).flat_map(|t| vec![t; c[t] as usize]).collect();
            let (mut bust, mut total) = (0u64, 0u64);
            for i in 0..all.len() {
                for j in 0..i {
                    for l in 0..j {
                        let mut seen = h.numbers;
                        let mut dup = 0;
                        for t in [all[i], all[j], all[l]].into_iter().filter(|&t| t <= 12) {
                            dup += (seen >> t & 1) as u32;
                            seen |= 1 << t;
                        }
                        total += 1;
                        bust += (dup > h.sc as u32) as u64;
                    }
                }
            }
            assert!((risk3(h, &c).unwrap() - bust as f64 / total as f64).abs() < 1e-12);
        }
    }

    #[test]
    fn eppie_stops_where_the_published_table_does() {
        // without modifiers: one card always draws, two cards stop at 23
        assert!(eppie()[1 << 12]);
        assert!(eppie()[1 << 12 | 1 << 10]);
        assert!(!eppie()[1 << 12 | 1 << 11]);
    }
}
