//! What a choice is worth: your chance of winning after each option of one decision.
//!
//! A game is a fixed function of the answers given and the random stream, so a game can
//! be replayed up to any decision from the list of answers so far ([`Made`]), even in the
//! middle of a Flip Three. From there each option is tried, and the game is played on to
//! the end many times with fresh random numbers (the same ones for every option, so the
//! options differ only through the choice). As in [`crate::audit`], but for one decision
//! of one game, as the trainer needs.
//!
//! The rollouts know which cards are left in the pile (as a player with a perfect memory
//! would) but not their order.

use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use sim_engine::rng::mix32;
use sim_engine::{Card, Config, Rng, State, Strategy, play_game};

use crate::AnyStrategy;

/// One answer given in a game, by any seat: 1 = hit, 0 = stay, or the target seat; and
/// the random stream just after it (a strategy may draw from the stream to decide).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Made {
    pub answer: u8,
    pub rng: Rng,
}

/// A decision in a game in progress.
#[derive(Clone, Debug)]
pub struct Position {
    pub cfg: Config,
    pub seed: u32,
    pub game: u64,
    /// Every answer so far, of every seat, in order. The decision is the next one.
    pub made: Vec<Made>,
    /// Who decides.
    pub seat: usize,
    /// The options: 1 = hit and 0 = stay, or the seats that can be chosen.
    pub options: Vec<u8>,
    /// How each seat plays after the decision.
    pub players: Vec<AnyStrategy>,
}

/// Win shares of each option over the same rollouts.
#[derive(Clone, Debug, PartialEq)]
pub struct Values {
    pub options: Vec<u8>,
    pub rollouts: u32,
    /// Total win share of each option.
    sum: Vec<f64>,
    /// Total product of the win shares of options `i` and `j`, at `i * options + j`.
    prod: Vec<f64>,
}

impl Values {
    pub fn new(options: &[u8]) -> Self {
        let k = options.len();
        Values { options: options.to_vec(), rollouts: 0, sum: vec![0.0; k], prod: vec![0.0; k * k] }
    }

    /// One more rollout: the win share of each option.
    pub fn add(&mut self, shares: &[f64]) {
        let k = shares.len();
        self.rollouts += 1;
        for i in 0..k {
            self.sum[i] += shares[i];
            for j in 0..k {
                self.prod[i * k + j] += shares[i] * shares[j];
            }
        }
    }

    pub fn merge(&mut self, o: &Values) {
        assert_eq!(self.options, o.options, "the same decision");
        self.rollouts += o.rollouts;
        self.sum.iter_mut().zip(&o.sum).for_each(|(a, b)| *a += b);
        self.prod.iter_mut().zip(&o.prod).for_each(|(a, b)| *a += b);
    }

    fn index(&self, option: u8) -> Option<usize> {
        self.options.iter().position(|&o| o == option)
    }

    /// Your chance of winning after `option` (a tie counts half).
    pub fn chance(&self, option: u8) -> Option<f64> {
        (self.rollouts > 0).then(|| self.index(option).map(|i| self.sum[i] / self.rollouts as f64)).flatten()
    }

    /// The option that won most.
    pub fn best(&self) -> u8 {
        let i = (0..self.sum.len()).fold(0, |b, i| if self.sum[i] > self.sum[b] { i } else { b });
        self.options[i]
    }

    /// How much more often the best option wins than `option`, and the standard error of
    /// that difference.
    pub fn behind(&self, option: u8) -> Option<(f64, f64)> {
        let (i, b) = (self.index(option)?, self.index(self.best())?);
        if self.rollouts == 0 {
            return None;
        }
        let (n, k) = (self.rollouts as f64, self.options.len());
        let diff = (self.sum[b] - self.sum[i]) / n;
        let square = (self.prod[b * k + b] - 2.0 * self.prod[b * k + i] + self.prod[i * k + i]) / n;
        Some((diff, ((square - diff * diff).max(0.0) / n).sqrt()))
    }

    /// The win chance given up by choosing `option`: how far it is behind the best one,
    /// or 0 if the rollouts cannot tell them apart (within two standard errors).
    pub fn cost(&self, option: u8) -> Option<f64> {
        self.behind(option).map(|(d, se)| if d > 2.0 * se { d } else { 0.0 })
    }

    /// For every other option, the difference from the best is known to within a standard
    /// error of `se`, or of `4 * se` if it is clearly worse (by four standard errors).
    pub fn settled(&self, se: f64) -> bool {
        let best = self.best();
        self.rollouts > 0 && self.options.iter().filter(|&&o| o != best).all(|&o| self.behind(o).is_some_and(|(d, e)| (d > 4.0 * e && e < 4.0 * se) || e < se))
    }
}

/// Replays the answers so far, then takes the option being tried, then plays on.
struct Seat<'a> {
    inner: AnyStrategy,
    made: &'a [Made],
    /// Answers given in this replay, by every seat.
    next: &'a Cell<usize>,
    /// The option being tried, and the random stream from then on.
    option: &'a Cell<(u8, Rng)>,
}

impl Seat<'_> {
    /// The scripted answer, or `None` once the decision has been taken.
    fn scripted(&self, rng: &mut Rng) -> Option<u8> {
        let k = self.next.get();
        self.next.set(k + 1);
        let (answer, stream) = match self.made.get(k) {
            Some(m) => (m.answer, m.rng),
            None if k == self.made.len() => self.option.get(),
            None => return None,
        };
        *rng = stream;
        Some(answer)
    }
}

impl Strategy for Seat<'_> {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        self.scripted(rng).map_or_else(|| self.inner.hit(st, seat, rng), |a| a == 1)
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.scripted(rng).map_or_else(|| self.inner.target(st, seat, card, candidates, rng), usize::from)
    }
}

impl Position {
    /// Rollouts `first..first + count`, on this thread, until `stop` is set.
    pub fn rollouts(&self, first: u32, count: u32, stop: &AtomicBool) -> Values {
        let next = Cell::new(0);
        let option = Cell::new((0, Rng::for_game(0, 0)));
        let mut seats: Vec<Seat> =
            self.players.iter().map(|s| Seat { inner: s.clone(), made: &self.made, next: &next, option: &option }).collect();
        let key = mix32(self.seed ^ 0x7a1f_0000 ^ mix32(self.game as u32 ^ (self.made.len() as u32) << 20));
        let mut v = Values::new(&self.options);
        let mut shares = vec![0.0; self.options.len()];
        for r in first..first + count {
            if stop.load(Ordering::Relaxed) {
                break;
            }
            let stream = Rng::for_game(key, r as u64);
            for (x, &o) in shares.iter_mut().zip(&self.options) {
                next.set(0);
                option.set((o, stream));
                *x = crate::seat_share(play_game(self.cfg, self.seed, self.game, &mut seats, &mut ()).winners, self.seat);
            }
            v.add(&shares);
        }
        v
    }

    /// `count` rollouts from `first` on, shared between `threads` threads.
    pub fn parallel(&self, first: u32, count: u32, threads: usize, stop: &AtomicBool) -> Values {
        const CHUNK: u32 = 64;
        let next = AtomicU32::new(0);
        let chunks = count.div_ceil(CHUNK);
        let mut total = Values::new(&self.options);
        std::thread::scope(|s| {
            let handles: Vec<_> = (0..threads.max(1))
                .map(|_| {
                    s.spawn(|| {
                        let mut v = Values::new(&self.options);
                        loop {
                            let c = next.fetch_add(1, Ordering::Relaxed);
                            if c >= chunks || stop.load(Ordering::Relaxed) {
                                return v;
                            }
                            v.merge(&self.rollouts(first + c * CHUNK, CHUNK.min(count - c * CHUNK), stop));
                        }
                    })
                })
                .collect();
            for h in handles {
                total.merge(&h.join().expect("rollout thread panicked"));
            }
        });
        total
    }
}

/// A strategy that also writes down its answers, for a [`Position`] later on. Every seat
/// of a game shares one log.
pub struct Logged<'a, S> {
    pub inner: S,
    pub log: &'a std::cell::RefCell<Vec<Made>>,
}

impl<S: Strategy> Strategy for Logged<'_, S> {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let h = self.inner.hit(st, seat, rng);
        self.log.borrow_mut().push(Made { answer: h as u8, rng: *rng });
        h
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let t = self.inner.target(st, seat, card, candidates, rng);
        self.log.borrow_mut().push(Made { answer: t as u8, rng: *rng });
        t
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::{Outcome, ParamStrategy, StrategySpec};
    use std::cell::RefCell;

    fn mixed() -> Vec<AnyStrategy> {
        // A random player draws from the game's stream to decide, so replaying it needs
        // the stream after each answer.
        vec![
            StrategySpec::Param(ParamStrategy::default()).into(),
            StrategySpec::Random { hit_chance: 0.7 }.into(),
            crate::levels::advanced(3).into(),
        ]
    }

    fn logged_game(seed: u32, game: u64) -> (Outcome, Vec<Made>) {
        let log = RefCell::new(Vec::new());
        let mut seats: Vec<_> = mixed().into_iter().map(|inner| Logged { inner, log: &log }).collect();
        let out = play_game(Config::new(3), seed, game, &mut seats, &mut ());
        drop(seats);
        (out, log.into_inner())
    }

    /// Replaying the answers up to any decision, then the answer really given on the
    /// stream really used, ends the game the same way.
    #[test]
    fn a_replay_with_the_same_answer_is_the_same_game() {
        for g in 0..30 {
            let (out, made) = logged_game(5, g);
            for k in (0..made.len()).step_by(7) {
                let next = Cell::new(0);
                let option = Cell::new((made[k].answer, made[k].rng));
                let mut seats: Vec<Seat> =
                    mixed().into_iter().map(|inner| Seat { inner, made: &made[..k], next: &next, option: &option }).collect();
                assert_eq!(play_game(Config::new(3), 5, g, &mut seats, &mut ()), out, "game {g}, decision {k}");
                assert_eq!(next.get(), made.len(), "game {g}, decision {k}");
            }
        }
    }

    #[test]
    fn rollouts_do_not_depend_on_the_threads() {
        let (_, made) = logged_game(5, 3);
        let p = Position { cfg: Config::new(3), seed: 5, game: 3, made: made[..10].to_vec(), seat: 0, options: vec![1, 0], players: mixed() };
        let stop = AtomicBool::new(false);
        let one = p.rollouts(0, 500, &stop);
        assert_eq!(one.rollouts, 500);
        assert_eq!(p.parallel(0, 500, 4, &stop), one);
        let mut two = p.parallel(0, 200, 3, &stop);
        two.merge(&p.parallel(200, 300, 3, &stop));
        assert_eq!(two, one);
    }

    #[test]
    fn costs_need_a_clear_difference() {
        let mut v = Values::new(&[1, 0]);
        assert_eq!((v.chance(1), v.cost(1), v.settled(0.1)), (None, None, false));
        for i in 0..1000 {
            v.add(&[(i % 2) as f64, (i % 4 == 1) as u8 as f64]);
        }
        assert_eq!(v.best(), 1);
        assert_eq!((v.chance(1), v.chance(0), v.chance(7)), (Some(0.5), Some(0.25), None));
        let (d, se) = v.behind(0).unwrap();
        assert!((d - 0.25).abs() < 1e-12 && (se - (0.1875f64 / 1000.0).sqrt()).abs() < 1e-12, "{d} {se}");
        assert_eq!((v.cost(0), v.cost(1)), (Some(d), Some(0.0)));
        assert!(v.settled(0.01));
        // Two options that win equally often, independently: no cost either way.
        let mut v = Values::new(&[2, 3]);
        for i in 0..1000 {
            v.add(&[(i % 2) as f64, (i % 4 < 2) as u8 as f64]);
        }
        assert_eq!((v.cost(2), v.cost(3)), (Some(0.0), Some(0.0)));
        assert!(!v.settled(0.001) && v.settled(0.05));
    }
}
