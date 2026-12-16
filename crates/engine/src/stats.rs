//! Batch simulation on the CPU and the statistics it produces. The GPU crate fills
//! the same [`Stats`] so results can be compared exactly.

use crate::game::{Config, Event, Game, MAX_PLAYERS, Observer, State};
use crate::rng::Rng;
use crate::strategy::Strategy;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SeatStats {
    /// Games won outright.
    pub wins: u64,
    /// Games where this seat tied for the highest score.
    pub ties: u64,
    /// Sum of final scores.
    pub points: u64,
    pub busts: u64,
    /// Rounds ended by this seat collecting seven unique numbers.
    pub sevens: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stats {
    pub players: usize,
    pub games: u64,
    pub rounds: u64,
    /// Games stopped by the round cap.
    pub capped: u64,
    pub seats: Vec<SeatStats>,
}

impl Stats {
    pub fn new(players: usize) -> Self {
        Stats { players, games: 0, rounds: 0, capped: 0, seats: vec![SeatStats::default(); players] }
    }

    pub fn merge(&mut self, o: &Stats) {
        assert_eq!(self.players, o.players);
        self.games += o.games;
        self.rounds += o.rounds;
        self.capped += o.capped;
        for (a, b) in self.seats.iter_mut().zip(&o.seats) {
            a.wins += b.wins;
            a.ties += b.ties;
            a.points += b.points;
            a.busts += b.busts;
            a.sevens += b.sevens;
        }
    }

    pub fn report(&self, labels: &[String]) -> String {
        use std::fmt::Write;
        let g = self.games.max(1) as f64;
        let mut out = String::new();
        let _ = writeln!(
            out,
            "games {}  rounds/game {:.2}  capped {}",
            self.games,
            self.rounds as f64 / g,
            self.capped
        );
        let _ = writeln!(out, "seat  win%    tie%   avg-final  pts/round  busts/round  7s/round  strategy");
        let rounds = self.rounds.max(1) as f64;
        for (i, s) in self.seats.iter().enumerate() {
            let _ = writeln!(
                out,
                "{:>4}  {:>5.2}  {:>5.2}  {:>9.1}  {:>9.2}  {:>11.3}  {:>8.4}  {}",
                i,
                100.0 * s.wins as f64 / g,
                100.0 * s.ties as f64 / g,
                s.points as f64 / g,
                s.points as f64 / rounds,
                s.busts as f64 / rounds,
                s.sevens as f64 / rounds,
                labels.get(i).map(String::as_str).unwrap_or("")
            );
        }
        out
    }
}

/// Counts busts and seven-card rounds per seat.
#[derive(Clone, Copy)]
pub struct Counter {
    pub busts: [u64; MAX_PLAYERS],
    pub sevens: [u64; MAX_PLAYERS],
}

impl Default for Counter {
    fn default() -> Self {
        Counter { busts: [0; MAX_PLAYERS], sevens: [0; MAX_PLAYERS] }
    }
}

impl Observer for Counter {
    #[inline(always)]
    fn on(&mut self, _state: &State, event: Event) {
        match event {
            Event::Bust { seat, .. } => self.busts[seat as usize] += 1,
            Event::SevenCards { seat } => self.sevens[seat as usize] += 1,
            _ => {}
        }
    }
}

/// Games `first .. first + count` of the run `seed`, on this thread.
pub fn run_batch<S: Strategy + Clone>(cfg: Config, strats: &[S], seed: u32, first: u64, count: u64) -> Stats {
    let n = cfg.n();
    let mut strats = strats.to_vec();
    let mut counter = Counter::default();
    let mut stats = Stats::new(n);
    for g in first..first + count {
        let mut game = Game::new(cfg, Rng::for_game(seed, g), &mut strats, &mut counter);
        let out = game.play();
        stats.games += 1;
        stats.rounds += out.rounds as u64;
        stats.capped += out.capped as u64;
        let tie = out.winners.count_ones() > 1;
        for (i, p) in game.st.seats().iter().enumerate() {
            stats.seats[i].points += p.total as u64;
            if out.winners >> i & 1 == 1 {
                if tie {
                    stats.seats[i].ties += 1;
                } else {
                    stats.seats[i].wins += 1;
                }
            }
        }
    }
    for i in 0..n {
        stats.seats[i].busts = counter.busts[i];
        stats.seats[i].sevens = counter.sevens[i];
    }
    stats
}

/// Split `count` games across `threads` OS threads (0 = all available cores).
pub fn run_parallel<S: Strategy + Clone + Send + Sync>(
    cfg: Config,
    strats: &[S],
    seed: u32,
    first: u64,
    count: u64,
    threads: usize,
) -> Stats {
    let threads = if threads == 0 {
        std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1)
    } else {
        threads
    };
    let threads = threads.min(count.max(1) as usize);
    let per = count / threads as u64;
    let extra = count % threads as u64;
    let mut total = Stats::new(cfg.n());
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        let mut start = first;
        for t in 0..threads {
            let len = per + ((t as u64) < extra) as u64;
            let begin = start;
            start += len;
            handles.push(s.spawn(move || run_batch(cfg, strats, seed, begin, len)));
        }
        for h in handles {
            total.merge(&h.join().expect("simulation thread panicked"));
        }
    });
    total
}
