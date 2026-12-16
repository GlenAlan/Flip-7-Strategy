//! Exact expectimax over the real rules.
//!
//! From a Hit/Stay choice, every card that can come next is enumerated with its exact
//! probability (the pile is stored as counts), and the engine itself plays each one out
//! to the next choice, Flip Three chains and all. One seat (`me`) chooses Hit or Stay to
//! maximise its value; every other seat, and `me`'s choice of targets, follow their
//! strategies, which must be deterministic. Positions are merged when their states are
//! equal, so the result is a game tree folded into a graph ([`Tree`]).
//!
//! A Flip Three pauses before each of its later draws, so positions inside a chain are
//! merged too (otherwise nested chains would multiply into millions of sequences).
//!
//! [`Tree::build`] stops at the end of the round: the caller maps each final state to
//! an outcome id, and [`Tree::values`] values outcomes however it likes, so one tree can
//! be valued for many end-of-round utilities.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use crate::cards::{Card, NUM_TYPES};
use crate::game::{DrawEnum, Frame, Game, MAX_STEP_DRAWS, State, Step};
use crate::rng::Rng;
use crate::strategy::Strategy;

/// A value and its derivative in one designated outcome's value.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Vs {
    pub v: f64,
    pub s: f64,
}

/// Where an edge leads: a node, or (with [`LEAF`] set) an outcome id.
pub const LEAF: u32 = 1 << 31;

#[derive(Clone, Copy, Debug)]
pub struct Edge {
    pub p: f64,
    pub to: u32,
}

/// A Hit/Stay choice. For `me`, `hit` and `stay` are both expanded (`stay` is empty when
/// staying is not allowed); for anyone else only the action its strategy takes, in
/// `hit` (with `takes_hit` saying which it was). A pause inside a Flip Three is a node
/// with `me` false, its draws in `hit`, and tag [`PAUSE_TAG`].
#[derive(Clone, Copy, Debug)]
pub struct Node {
    pub seat: u8,
    pub me: bool,
    pub takes_hit: bool,
    /// Caller's tag for the position (see [`Tree::build`]).
    pub tag: u32,
    pub hit: (u32, u32),
    pub stay: (u32, u32),
}

/// Tag of a pause inside a Flip Three.
pub const PAUSE_TAG: u32 = u32::MAX;

/// Nodes in an order where every edge leads to an earlier node.
#[derive(Default)]
pub struct Tree {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
    /// Index of the starting position.
    pub root: u32,
}

#[derive(Default)]
struct PassHasher(u64);

impl Hasher for PassHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!("keys are pre-hashed")
    }
    fn write_u128(&mut self, k: u128) {
        self.0 = k as u64 ^ (k >> 64) as u64;
    }
}

/// 128-bit fingerprint of everything that can affect the rest of the round from a
/// choice by `seat`, or from a pause in `seat`'s step with Flip Threes `frames` in
/// progress (cards in front only matter as "any or none").
pub fn fingerprint(st: &State, seat: usize, frames: &[Frame]) -> u128 {
    let mut h = Fp::default();
    h.word(
        seat as u64
            | (st.dealer as u64) << 8
            | (st.active as u64) << 16
            | (frames.len() as u64) << 24
            | (st.round_over as u64) << 48,
    );
    for f in frames {
        h.word(
            f.target as u64
                | (f.left as u64) << 8
                | (f.n_deferred as u64) << 16
                | (f.next as u64) << 24
                | (f.deferred[0] as u64) << 32
                | (f.deferred[1] as u64) << 40
                | (f.deferred[2] as u64) << 48,
        );
    }
    for p in st.seats() {
        h.word(
            p.numbers as u64
                | (p.mods as u64) << 16
                | (p.bonus as u64) << 24
                | (p.doubles as u64) << 32
                | (p.second_chance as u64) << 40
                | (p.status as u64) << 41
                | ((p.front > 0) as u64) << 44
                | (p.total as u64) << 45,
        );
    }
    for arr in [&st.deck, &st.discard, &st.table] {
        for chunk in arr.chunks(8) {
            let mut w = 0u64;
            for (i, &c) in chunk.iter().enumerate() {
                w |= (c as u64) << (8 * i);
            }
            h.word(w);
        }
    }
    h.finish()
}

#[derive(Default)]
struct Fp(u64, u64);

impl Fp {
    #[inline]
    fn word(&mut self, w: u64) {
        self.0 = mix(self.0 ^ w);
        self.1 = mix(self.1.wrapping_add(w).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x632b_e59b_d9b4_e019);
    }

    fn finish(&self) -> u128 {
        (self.0 as u128) << 64 | self.1 as u128
    }
}

#[inline]
fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Enumerates every sequence of draws a step can take, up to the next choice, the end
/// of the round or a pause: calls `f(game after, where it stopped, probability)` once
/// per sequence. With `frames` empty the step is `seat` taking `hit`; otherwise it
/// resumes `seat`'s step paused with those Flip Threes in progress.
pub fn for_each_outcome<S: Strategy>(
    st: &State,
    seat: usize,
    frames: &[Frame],
    hit: bool,
    strats: &mut [S],
    mut f: impl FnMut(&mut Game<'_, S, ()>, Step, f64),
) {
    let mut forced: Vec<Card> = Vec::with_capacity(MAX_STEP_DRAWS);
    let mut obs = ();
    loop {
        let mut g = Game::resume_from(st.clone(), Rng::for_game(0x5eed, 0), strats, &mut obs);
        let mut e = Box::<DrawEnum>::default();
        e.forced[..forced.len()].copy_from_slice(&forced);
        e.forced_len = forced.len();
        e.pause = true;
        g.draws = Some(e);
        let next = if frames.is_empty() {
            g.step(seat, hit)
        } else {
            g.set_stack(frames);
            g.resume_step(seat)
        };
        let e = g.draws.take().expect("draw log");
        let mut p = 1.0;
        for &(card, ref pile, len) in &e.log[..e.len] {
            p *= pile[card as usize] as f64 / len as f64;
        }
        f(&mut g, next, p);
        // Next sequence: bump the last draw that has a later card type left.
        let Some((j, t)) = (0..e.len).rev().find_map(|j| {
            let (card, pile, _) = &e.log[j];
            ((*card as usize + 1)..NUM_TYPES).find(|&t| pile[t] > 0).map(|t| (j, t as Card))
        }) else {
            return;
        };
        forced.clear();
        forced.extend(e.log[..j].iter().map(|x| x.0));
        forced.push(t);
    }
}

/// Builds a [`Tree`]. `outcome(state)` maps a finished round (scores banked) to an
/// outcome id below [`LEAF`]; `tag(state, seat)` labels each choice for the caller.
pub struct Builder<'a, S: Strategy> {
    pub strats: &'a mut [S],
    pub me: usize,
    pub outcome: &'a mut dyn FnMut(&State) -> u32,
    pub tag: &'a mut dyn FnMut(&State, usize) -> u32,
    /// Give up (return `None`) beyond this many nodes.
    pub budget: usize,
    /// Applied to every position reached (not the start) and its Flip Threes in
    /// progress, before it is merged: a simplified model (see
    /// [`return_discarded_numbers`], [`set_aside_nested_flip_threes`]).
    pub normalize: Option<fn(&mut State, &mut Vec<Frame>)>,
    ids: HashMap<u128, u32, BuildHasherDefault<PassHasher>>,
    tree: Tree,
}

impl<'a, S: Strategy> Builder<'a, S> {
    pub fn new(
        strats: &'a mut [S],
        me: usize,
        outcome: &'a mut dyn FnMut(&State) -> u32,
        tag: &'a mut dyn FnMut(&State, usize) -> u32,
        budget: usize,
    ) -> Self {
        Builder { strats, me, outcome, tag, budget, normalize: None, ids: HashMap::default(), tree: Tree::default() }
    }

    pub fn with_normalize(mut self, f: fn(&mut State, &mut Vec<Frame>)) -> Self {
        self.normalize = Some(f);
        self
    }

    /// The tree of the rest of the round from `seat`'s choice in `st` (stack empty), or
    /// `None` if it has more than `budget` nodes.
    pub fn build(mut self, st: &State, seat: usize) -> Option<Tree> {
        self.tree.root = self.node(st, seat, &[])?;
        Some(self.tree)
    }

    /// Number of nodes so far.
    pub fn len(&self) -> usize {
        self.tree.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tree.nodes.is_empty()
    }

    fn node(&mut self, st: &State, seat: usize, frames: &[Frame]) -> Option<u32> {
        let key = fingerprint(st, seat, frames);
        if let Some(&id) = self.ids.get(&key) {
            return Some(id);
        }
        if self.tree.nodes.len() >= self.budget {
            return None;
        }
        let forced = st.players[seat].front == 0;
        let me = seat == self.me && frames.is_empty();
        let (hit, stay, takes_hit) = if !frames.is_empty() {
            (self.expand(st, seat, frames, true)?, (0, 0), true)
        } else if me {
            let h = self.expand(st, seat, frames, true)?;
            let s = if forced { (0, 0) } else { self.expand(st, seat, frames, false)? };
            (h, s, true)
        } else {
            let mut rng = Rng::for_game(0x5eed, 0);
            let h = forced || self.strats[seat].hit(st, seat, &mut rng);
            (self.expand(st, seat, frames, h)?, (0, 0), h)
        };
        let tag = if frames.is_empty() { (self.tag)(st, seat) } else { PAUSE_TAG };
        let id = self.tree.nodes.len() as u32;
        self.tree.nodes.push(Node { seat: seat as u8, me, takes_hit, tag, hit, stay });
        self.ids.insert(key, id);
        Some(id)
    }

    /// Edges for one action, merged by destination; returns their range in `edges`.
    fn expand(&mut self, st: &State, seat: usize, frames: &[Frame], hit: bool) -> Option<(u32, u32)> {
        let mut out: Vec<Edge> = Vec::new();
        let mut children: Vec<(State, Vec<Frame>, usize, f64)> = Vec::new();
        let outcome = &mut *self.outcome;
        for_each_outcome(st, seat, frames, hit, self.strats, |g, next, p| {
            match next {
                Step::Choice(s) => children.push((g.st.clone(), Vec::new(), s, p)),
                Step::Paused => children.push((g.st.clone(), g.stack().to_vec(), seat, p)),
                Step::RoundOver => {
                    g.close_round();
                    out.push(Edge { p, to: LEAF | outcome(&g.st) });
                }
            }
        });
        for (mut cst, mut fr, s, p) in children {
            if let Some(f) = self.normalize {
                f(&mut cst, &mut fr);
            }
            let to = self.node(&cst, s, &fr)?;
            out.push(Edge { p, to });
        }
        out.sort_unstable_by_key(|e| e.to);
        let start = self.tree.edges.len();
        for e in out {
            let len = self.tree.edges.len();
            if len > start && self.tree.edges[len - 1].to == e.to {
                self.tree.edges[len - 1].p += e.p;
            } else {
                self.tree.edges.push(e);
            }
        }
        let start = start as u32;
        Some((start, self.tree.edges.len() as u32 - start))
    }
}

/// A simplified model for [`Builder::normalize`]: number cards in the discard (the
/// duplicates thrown away with a Second Chance) go straight back into the deck, so the
/// search need not remember which ones they were.
pub fn return_discarded_numbers(st: &mut State) {
    for c in 0..=crate::cards::MAX_NUMBER as usize {
        let k = st.discard[c];
        if k > 0 {
            st.discard[c] = 0;
            st.deck[c] += k;
            st.discard_len -= k as u32;
            st.deck_len += k as u32;
        }
    }
}

/// A simplified model for [`Builder::normalize`]: a Flip Three drawn during a Flip
/// Three is set aside on the table with no effect. Only the outermost Flip Three is
/// kept (a nested one is dropped before its first draw), and any Flip Three waiting in
/// its deferred cards is removed.
pub fn set_aside_nested_flip_threes(st: &mut State, frames: &mut Vec<Frame>) {
    use crate::cards::FLIP_THREE;
    if frames.is_empty() {
        return;
    }
    for f in &frames[1..] {
        debug_assert!(f.left == 3 && f.n_deferred == 0, "nested Flip Three dropped late");
        st.table[FLIP_THREE as usize] += 1;
    }
    frames.truncate(1);
    let f = &mut frames[0];
    let mut kept = f.next;
    for k in f.next..f.n_deferred {
        let c = f.deferred[k as usize];
        if c == FLIP_THREE {
            st.table[FLIP_THREE as usize] += 1;
        } else {
            f.deferred[kept as usize] = c;
            kept += 1;
        }
    }
    for k in kept..3 {
        f.deferred[k as usize] = 0;
    }
    f.n_deferred = kept;
}

impl Tree {
    fn sum(&self, (start, len): (u32, u32), vals: &[Vs], leaf: &impl Fn(u32) -> Vs) -> Vs {
        let mut acc = Vs::default();
        for e in &self.edges[start as usize..(start + len) as usize] {
            let v = if e.to & LEAF != 0 { leaf(e.to & !LEAF) } else { vals[e.to as usize] };
            acc.v += e.p * v.v;
            acc.s += e.p * v.s;
        }
        acc
    }

    /// Value of every node (for `me`: the better of Hit and Stay, staying on ties), with
    /// outcomes valued by `leaf`; slopes carried along with the chosen actions. With
    /// `rule`, `me` follows `rule(tag)` (`true` = hit) instead of choosing.
    pub fn values(&self, leaf: impl Fn(u32) -> Vs, rule: Option<&dyn Fn(u32) -> bool>) -> Vec<Vs> {
        let mut vals = vec![Vs::default(); self.nodes.len()];
        for (i, n) in self.nodes.iter().enumerate() {
            let h = self.sum(n.hit, &vals, &leaf);
            vals[i] = if !n.me || n.stay.1 == 0 {
                h
            } else {
                let s = self.sum(n.stay, &vals, &leaf);
                let hit = match rule {
                    Some(r) => r(n.tag),
                    None => h.v > s.v,
                };
                if hit { h } else { s }
            };
        }
        vals
    }

    /// (hit, stay) values at `node` for `me` (stay = hit when staying is not allowed).
    pub fn action_values(&self, node: u32, vals: &[Vs], leaf: impl Fn(u32) -> Vs) -> (Vs, Vs) {
        let n = &self.nodes[node as usize];
        let h = self.sum(n.hit, vals, &leaf);
        let s = if n.stay.1 == 0 { h } else { self.sum(n.stay, vals, &leaf) };
        (h, s)
    }
}
