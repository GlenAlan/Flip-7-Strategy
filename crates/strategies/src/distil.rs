//! Simple rules from the best computer strategy.
//!
//! - [`Hybrid`]: the strategy card (or any of its levels), with the best computer strategy
//!   taking over one or more kinds of decision, to see where the gap between the two
//!   comes from.
//! - [`features`]: what a player sees when deciding Hit or Stay, as numbers.
//! - [`record`]: the best strategy's choice at every Hit/Stay decision of many games, how
//!   much it mattered, and the features, for fitting simple rules (`tools/distil.py`).
//! - [`Tree`] / [`TreeStrategy`]: a fitted decision tree played as a strategy.

use std::sync::Arc;

use sim_engine::cards::{FLIP_THREE, FREEZE};
use sim_engine::strategy::bust_odds;
use sim_engine::{Card, Config, Rng, State, Strategy, play_game};

use crate::{AnyStrategy, Smart};

/// Kinds of decision, for [`Hybrid::expert_parts`].
pub mod parts {
    /// Hit or Stay while nobody's projected total is near the target.
    pub const HIT: u8 = 1;
    /// Near the end (the best strategy's rollout zone), Hit or Stay when banking now
    /// takes you to the target.
    pub const END_BANK: u8 = 2;
    pub const FREEZE: u8 = 4;
    /// Flip Three targets, including playing it on yourself.
    pub const FLIP_THREE: u8 = 8;
    /// Second Chance gifts.
    pub const GIFT: u8 = 16;
    /// Near the end, banking now does not reach the target but an opponent's projected
    /// total does.
    pub const END_PASSED: u8 = 32;
    /// Near the end, nobody's projected total has reached the target and yours is at
    /// least as high as everyone else's.
    pub const END_LEAD: u8 = 64;
    /// The same, but someone's projected total is higher than yours.
    pub const END_TRAIL: u8 = 128;
    /// Hit or Stay near the end, in any of the four situations.
    pub const HIT_END: u8 = END_BANK | END_PASSED | END_LEAD | END_TRAIL;
    pub const TARGETS: u8 = FREEZE | FLIP_THREE | GIFT;
    pub const ALL: u8 = 255;
}

/// The kind ([`parts`]) of `seat`'s Hit/Stay decision; "near the end" means someone's
/// projected total is within `within` of the target.
pub fn hit_part(st: &State, seat: usize, within: u32) -> u8 {
    let target = st.cfg.target;
    let mine = st.projected(seat);
    let best = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.projected(i)).max().unwrap_or(0);
    if mine.max(best) + within < target {
        parts::HIT
    } else if mine >= target {
        parts::END_BANK
    } else if best >= target {
        parts::END_PASSED
    } else if mine >= best {
        parts::END_LEAD
    } else {
        parts::END_TRAIL
    }
}

/// The strategy card (or any strategy), except that the best strategy (`expert`) decides
/// the kinds of decision in `expert_parts`. "Near the end" means someone's projected total
/// is within `within` of the target, as for the expert's rollouts.
#[derive(Clone, Debug, PartialEq)]
pub struct Hybrid {
    pub card: AnyStrategy,
    pub expert: Smart,
    pub expert_parts: u8,
    pub within: u32,
}

impl Hybrid {
    pub fn new(card: AnyStrategy, expert: Smart, expert_parts: u8) -> Self {
        let within = expert.rollouts.as_ref().map_or(50, |r| r.within);
        Hybrid { card, expert, expert_parts, within }
    }

    pub fn label(&self) -> String {
        let names = [
            (parts::HIT, "hit/stay"),
            (parts::END_BANK, "banking a win"),
            (parts::END_PASSED, "an opponent past the target"),
            (parts::END_LEAD, "leading near the end"),
            (parts::END_TRAIL, "trailing near the end"),
            (parts::FREEZE, "Freeze"),
            (parts::FLIP_THREE, "Flip Three"),
            (parts::GIFT, "gifts"),
        ];
        let list: Vec<&str> = names.iter().filter(|(b, _)| self.expert_parts & b != 0).map(|&(_, n)| n).collect();
        format!("Card, best strategy for: {}", if list.is_empty() { "nothing".to_string() } else { list.join(", ") })
    }
}

impl Strategy for Hybrid {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        if self.expert_parts & hit_part(st, seat, self.within) != 0 { self.expert.hit(st, seat, rng) } else { self.card.hit(st, seat, rng) }
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let part = match card {
            FREEZE => parts::FREEZE,
            FLIP_THREE => parts::FLIP_THREE,
            _ => parts::GIFT,
        };
        if self.expert_parts & part != 0 {
            self.expert.target(st, seat, card, candidates, rng)
        } else {
            self.card.target(st, seat, card, candidates, rng)
        }
    }
}

/// Feature names, in the order [`features`] returns them.
pub const FEATURES: [&str; 19] = [
    "numbers",           // number cards held
    "sum",               // their sum
    "plus",              // points from +N modifiers held
    "x2",                // holds x2 (0/1)
    "second_chance",     // holds a Second Chance (0/1)
    "round_points",      // points in front of you this round
    "total",             // banked total
    "projected",         // total + round points
    "lead",              // total minus the best opponent's total
    "behind_projected",  // best opponent's projected total minus yours
    "to_target",         // target minus total
    "banking_wins",      // banking now reaches the target and beats every projected total (0/1)
    "chase",             // an opponent out of the round has reached the target and is not behind you (0/1)
    "active_opponents",  // opponents still in the round
    "best_active_round", // most points in front of an opponent still in the round
    "card_hit",          // the strategy card (or the level the trees start from) says hit (0/1)
    "danger",            // cards left that would bust you (card counting)
    "cards_left",        // drawable cards left (card counting)
    "bust_chance",       // danger / cards left (card counting)
];

pub const NF: usize = FEATURES.len();

/// The features of `seat`'s Hit/Stay decision, where the card says `card_hit`.
pub fn features(st: &State, seat: usize, card_hit: bool) -> [f32; NF] {
    let p = &st.players[seat];
    let n = st.cfg.n();
    let mine = st.projected(seat);
    let (mut best_total, mut best_proj, mut best_active, mut best_done, mut active, mut active_round) = (0, 0, 0, 0, 0, 0);
    for i in (0..n).filter(|&i| i != seat) {
        let q = &st.players[i];
        let proj = st.projected(i);
        best_total = best_total.max(q.total);
        best_proj = best_proj.max(proj);
        if q.is_active() {
            active += 1;
            best_active = best_active.max(proj);
            active_round = active_round.max(q.round_score());
        } else {
            best_done = best_done.max(proj);
        }
    }
    let target = st.cfg.target;
    let banking_wins = mine >= target && mine > best_done && mine > best_active;
    let chase = best_done >= target && best_done >= mine;
    let (danger, left) = bust_odds(st, p);
    [
        p.number_count() as f32,
        p.number_sum() as f32,
        p.bonus as f32,
        (p.doubles > 0) as u8 as f32,
        p.second_chance as u8 as f32,
        p.round_score() as f32,
        p.total as f32,
        mine as f32,
        p.total as f32 - best_total as f32,
        best_proj as f32 - mine as f32,
        target as f32 - p.total as f32,
        banking_wins as u8 as f32,
        chase as u8 as f32,
        active as f32,
        active_round as f32,
        card_hit as u8 as f32,
        danger as f32,
        left as f32,
        if left > 0 { danger as f32 / left as f32 } else { 1.0 },
    ]
}

/// Values per recorded decision: the features, then the best strategy's choice (0/1),
/// then its margin (value of hitting minus staying; see [`Smart::decide`]).
pub const ROW: usize = NF + 2;

/// Plays the best strategy and writes a row at each of its Hit/Stay decisions with
/// at least one number held.
#[derive(Clone, Debug)]
struct Recorder {
    expert: Smart,
    card: AnyStrategy,
    rows: Vec<f32>,
}

#[derive(Clone, Debug)]
enum Seat {
    Rec(Box<Recorder>),
    Field(AnyStrategy),
}

impl Strategy for Seat {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        match self {
            Seat::Field(s) => s.hit(st, seat, rng),
            Seat::Rec(r) => {
                if st.players[seat].number_count() == 0 {
                    return true;
                }
                // A copy of the generator, so asking the card does not change the deals.
                let x = features(st, seat, r.card.hit(st, seat, &mut rng.clone()));
                let (hit, margin) = r.expert.decide(st, seat);
                r.rows.extend_from_slice(&x);
                r.rows.push(hit as u8 as f32);
                r.rows.push(margin as f32);
                hit
            }
        }
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        match self {
            Seat::Field(s) => s.target(st, seat, card, candidates, rng),
            Seat::Rec(r) => r.expert.target(st, seat, card, candidates, rng),
        }
    }
}

/// Play `games` games (the expert's seat rotating, everyone else `field`) on every core
/// and return the rows ([`ROW`] values each) of every expert Hit/Stay decision.
/// `card`: whose answer goes in the `card_hit` feature.
pub fn record(cfg: Config, expert: &Smart, field: &AnyStrategy, card: &AnyStrategy, seed: u32, games: u64) -> Vec<f32> {
    let n = cfg.n();
    let threads = std::thread::available_parallelism().map_or(1, |t| t.get()).min(games.max(1) as usize);
    let per = games.div_ceil(threads as u64);
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads as u64)
            .map(|t| {
                s.spawn(move || {
                    let mut strats: Vec<Seat> = (0..n).map(|_| Seat::Field(field.clone())).collect();
                    strats[0] = Seat::Rec(Box::new(Recorder { expert: expert.clone(), card: card.clone(), rows: Vec::new() }));
                    let mut pos = 0;
                    for g in t * per..((t + 1) * per).min(games) {
                        let r = (g % n as u64) as usize;
                        strats.swap(pos, r);
                        pos = r;
                        play_game(cfg, seed, g, &mut strats, &mut ());
                    }
                    match std::mem::replace(&mut strats[pos], Seat::Field(field.clone())) {
                        Seat::Rec(r) => r.rows,
                        Seat::Field(_) => unreachable!("the recorder moved"),
                    }
                })
            })
            .collect();
        handles.into_iter().flat_map(|h| h.join().expect("recording thread")).collect()
    })
}

/// A decision tree over [`FEATURES`]: at a split, go to `below` if the feature is at
/// most the threshold, else to `above` (as scikit-learn does). Node 0 is the root.
#[derive(Clone, Debug, PartialEq)]
pub enum Node {
    Split { feature: u8, threshold: f64, below: u32, above: u32 },
    Leaf { hit: bool },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Tree {
    pub nodes: Vec<Node>,
}

impl Tree {
    /// One node per line, in id order: `split FEATURE THRESHOLD BELOW ABOVE` or
    /// `leaf 0|1`. Blank lines and lines starting with `#` are skipped.
    pub fn parse(text: &str) -> Result<Tree, String> {
        let mut nodes = Vec::new();
        for (i, line) in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).enumerate() {
            let w: Vec<&str> = line.split_whitespace().collect();
            let bad = || format!("node {i}: cannot read {line:?}");
            nodes.push(match w.as_slice() {
                ["leaf", v] => Node::Leaf { hit: *v == "1" },
                ["split", f, t, b, a] => Node::Split {
                    feature: f.parse().map_err(|_| bad())?,
                    threshold: t.parse().map_err(|_| bad())?,
                    below: b.parse().map_err(|_| bad())?,
                    above: a.parse().map_err(|_| bad())?,
                },
                _ => return Err(bad()),
            });
        }
        let ok = |j: u32| (j as usize) < nodes.len();
        for (i, node) in nodes.iter().enumerate() {
            if let Node::Split { feature, below, above, .. } = *node
                && ((feature as usize) >= NF || !ok(below) || !ok(above) || below as usize <= i || above as usize <= i)
            {
                return Err(format!("node {i}: bad feature or child"));
            }
        }
        if nodes.is_empty() {
            return Err("empty tree".into());
        }
        Ok(Tree { nodes })
    }

    pub fn hit(&self, x: &[f32; NF]) -> bool {
        let mut i = 0;
        loop {
            match self.nodes[i] {
                Node::Leaf { hit } => return hit,
                Node::Split { feature, threshold, below, above } => {
                    i = if x[feature as usize] as f64 <= threshold { below } else { above } as usize;
                }
            }
        }
    }

    pub fn leaves(&self) -> usize {
        self.nodes.iter().filter(|n| matches!(n, Node::Leaf { .. })).count()
    }
}

/// Hit or Stay by a fitted tree (always hit with no numbers); targets as `card`, the
/// strategy whose answer the tree sees as `card_hit`.
#[derive(Clone, Debug, PartialEq)]
pub struct TreeStrategy {
    pub name: String,
    pub tree: Arc<Tree>,
    pub card: AnyStrategy,
}

impl Strategy for TreeStrategy {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        st.players[seat].number_count() == 0 || self.tree.hit(&features(st, seat, self.card.hit(st, seat, rng)))
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.card.target(st, seat, card, candidates, rng)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn near_end_decisions_split_into_four_situations() {
        let mut st = State::new(Config::new(3));
        st.start_round();
        let mut part = |totals: [u32; 3]| {
            for (p, t) in st.players.iter_mut().zip(totals) {
                p.total = t;
            }
            hit_part(&st, 0, 50)
        };
        assert_eq!(part([100, 149, 20]), parts::HIT);
        assert_eq!(part([100, 150, 20]), parts::END_TRAIL);
        assert_eq!(part([160, 160, 20]), parts::END_LEAD);
        assert_eq!(part([160, 200, 20]), parts::END_PASSED);
        // Reaching the target yourself comes first, whatever the others have.
        assert_eq!(part([200, 210, 20]), parts::END_BANK);
        let all = [parts::HIT, parts::END_BANK, parts::END_PASSED, parts::END_LEAD, parts::END_TRAIL, parts::TARGETS];
        assert_eq!(all.iter().fold(0, |a, b| a | b), parts::ALL);
        assert_eq!(all.iter().map(|p| p.count_ones()).sum::<u32>(), 8);
    }

    #[test]
    fn trees_parse_and_decide() {
        // Stay at 25 unless banking wins (feature 11).
        let t = Tree::parse("# test\nsplit 11 0.5 1 4\nsplit 1 24.5 2 3\nleaf 1\nleaf 0\nleaf 0\n").unwrap();
        assert_eq!(t.leaves(), 3);
        let mut x = [0.0f32; NF];
        x[1] = 20.0;
        assert!(t.hit(&x));
        x[1] = 25.0;
        assert!(!t.hit(&x));
        x[1] = 20.0;
        x[11] = 1.0;
        assert!(!t.hit(&x));
        assert!(Tree::parse("split 99 1 1 2\nleaf 0\nleaf 1").is_err());
        assert!(Tree::parse("split 1 1 0 1\nleaf 0").is_err());
        assert!(Tree::parse("").is_err());
    }
}
