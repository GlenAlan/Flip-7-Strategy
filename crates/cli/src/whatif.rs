//! What each level of the strategy card gives up, decision by decision.
//!
//! sim whatif [--players 4] [--games 1000] [--rollouts 2000] [--seed 101] [--share-games 1000000]
//!
//! Every decision of one seat is priced by rollouts (`sim_strategies::whatif`, as in the
//! trainer), playing on after it as the strongest rules on the card do (the advanced
//! level, counting 8 to 12, with the endgame chart). Two results for each level:
//!
//! - A check of the prices. Added up over a game, the differences between the choices of
//!   the play-on strategy and the level's own are, on average, exactly the difference of
//!   their win shares; the table shows both.
//! - Where the level gives points away: how much the best option gains over its choice,
//!   by kind of decision. The option is picked on half of the rollouts and measured on
//!   the other half, so noise does not count as a gain.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

use sim_engine::cards::{FLIP_THREE, FREEZE};
use sim_engine::{Card, Config, Rng, State, Strategy, StrategySpec, play_game};
use sim_strategies::distil::{hit_part, parts};
use sim_strategies::levels::{END_CHART, advanced, advanced_plus, intermediate, simple};
use sim_strategies::whatif::{Logged, Made, Position};
use sim_strategies::{AnyStrategy, Runner, rotated_share};

use crate::{library, open_gpu, opt, runner};

const KINDS: [(u8, &str); 8] = [
    (parts::HIT, "hit/stay, away from the end"),
    (parts::END_BANK, "hit/stay, banking now reaches the target"),
    (parts::END_PASSED, "hit/stay, only an opponent is there"),
    (parts::END_LEAD, "hit/stay, nobody is, leading or level"),
    (parts::END_TRAIL, "hit/stay, nobody is, behind"),
    (parts::FREEZE, "Freeze targets"),
    (parts::FLIP_THREE, "Flip Three targets"),
    (parts::GIFT, "spare Second Chances"),
];

/// A decision of the seat being priced.
struct Note {
    /// Answers given before it, by every seat.
    at: usize,
    kind: u8,
    options: Vec<u8>,
    chosen: u8,
    /// What the play-on strategy would have chosen.
    play_on: u8,
}

/// Plays `inner` and notes its decisions.
struct Watched<'a> {
    inner: AnyStrategy,
    play_on: AnyStrategy,
    log: &'a RefCell<Vec<Made>>,
    notes: &'a RefCell<Vec<Note>>,
}

impl Watched<'_> {
    fn note(&self, kind: u8, options: Vec<u8>, chosen: u8, play_on: u8) {
        self.notes.borrow_mut().push(Note { at: self.log.borrow().len(), kind, options, chosen, play_on });
    }
}

impl Strategy for Watched<'_> {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let play_on = self.play_on.hit(st, seat, &mut rng.clone());
        let h = self.inner.hit(st, seat, rng);
        self.note(hit_part(st, seat, 50), vec![1, 0], h as u8, play_on as u8);
        h
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let play_on = self.play_on.target(st, seat, card, candidates, &mut rng.clone());
        let t = self.inner.target(st, seat, card, candidates, rng);
        let kind = match card {
            FREEZE => parts::FREEZE,
            FLIP_THREE => parts::FLIP_THREE,
            _ => parts::GIFT,
        };
        self.note(kind, (0..st.cfg.n() as u8).filter(|&i| candidates >> i & 1 == 1).collect(), t as u8, play_on as u8);
        t
    }
}

enum Seat<'a> {
    Me(Watched<'a>),
    Other(AnyStrategy),
}

impl Strategy for Seat<'_> {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        match self {
            Seat::Me(s) => s.hit(st, seat, rng),
            Seat::Other(s) => s.hit(st, seat, rng),
        }
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        match self {
            Seat::Me(s) => s.target(st, seat, card, candidates, rng),
            Seat::Other(s) => s.target(st, seat, card, candidates, rng),
        }
    }
}

/// One game: the play-on strategy's choices minus the level's, and the gain of the best
/// option by kind of decision (win shares added up over the game).
type Priced = (f64, [f64; 8]);

fn price(cfg: Config, level: &AnyStrategy, play_on: &AnyStrategy, field: &AnyStrategy, seed: u32, game: u64, rollouts: u32) -> Priced {
    let n = cfg.n();
    let me = (game % n as u64) as usize;
    let (log, notes) = (RefCell::new(Vec::new()), RefCell::new(Vec::new()));
    let mut seats: Vec<Logged<Seat>> = (0..n)
        .map(|i| Logged {
            inner: if i == me {
                Seat::Me(Watched { inner: level.clone(), play_on: play_on.clone(), log: &log, notes: &notes })
            } else {
                Seat::Other(field.clone())
            },
            log: &log,
        })
        .collect();
    play_game(cfg, seed, game, &mut seats, &mut ());
    drop(seats);
    let log = log.into_inner();
    let stop = AtomicBool::new(false);
    let mut players = vec![field.clone(); n];
    players[me] = play_on.clone();
    let mut versus = 0.0;
    let mut gains = [0.0; 8];
    for d in notes.into_inner() {
        let p = Position { cfg, seed, game, made: log[..d.at].to_vec(), seat: me, options: d.options, players: players.clone() };
        let (pick, test) = (p.rollouts(0, rollouts / 2, &stop), p.rollouts(rollouts / 2, rollouts / 2, &stop));
        let mut all = pick.clone();
        all.merge(&test);
        if d.play_on != d.chosen {
            versus += all.chance(d.play_on).unwrap_or(0.0) - all.chance(d.chosen).unwrap_or(0.0);
        }
        if pick.cost(d.chosen).is_some_and(|c| c > 0.0) {
            let k = KINDS.iter().position(|k| k.0 == d.kind).expect("a kind of decision");
            gains[k] += test.chance(pick.best()).unwrap_or(0.0) - test.chance(d.chosen).unwrap_or(0.0);
        }
    }
    (versus, gains)
}

pub fn whatif(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 1000u64);
    let rollouts = opt(o, "rollouts", 2000u32);
    let seed = opt(o, "seed", 101u32);
    let share_games = opt(o, "share-games", 1_000_000u64);
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    let field = lib.baseline();
    let play_on: AnyStrategy = advanced_plus(n).with_end(END_CHART).into();
    let levels: [(&str, AnyStrategy); 4] = [
        ("simple", StrategySpec::Param(simple(n)).into()),
        ("intermediate", StrategySpec::Param(intermediate(n)).into()),
        ("advanced", advanced(n).into()),
        ("advanced, 8-12, chart", play_on.clone()),
    ];
    let threads = std::thread::available_parallelism().map_or(1, |t| t.get());
    let top = rotated_share(Runner::Cpu, cfg, &play_on, &field, seed, share_games);
    println!("\n{n} players, one seat against {} x the optimal table: {games} games, every decision priced with {rollouts} rollouts an option,", n - 1);
    println!("playing on as the advanced level with the 8-12 count and the endgame chart ({:.2}%). All numbers in points of win share per game.", top * 100.0);
    for (name, level) in &levels {
        let t = Instant::now();
        let next = AtomicU64::new(0);
        let rows: Vec<Priced> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..threads)
                .map(|_| {
                    s.spawn(|| {
                        let mut out = Vec::new();
                        loop {
                            let g = next.fetch_add(1, Ordering::Relaxed);
                            if g >= games {
                                return out;
                            }
                            out.push(price(cfg, level, &play_on, &field, seed, g, rollouts));
                        }
                    })
                })
                .collect();
            handles.into_iter().flat_map(|h| h.join().expect("pricing thread panicked")).collect()
        });
        let stat = |f: &dyn Fn(&Priced) -> f64| {
            let m = rows.iter().map(f).sum::<f64>() / rows.len() as f64;
            let v = rows.iter().map(|r| (f(r) - m).powi(2)).sum::<f64>() / (rows.len() as f64 - 1.0).max(1.0);
            (m * 100.0, 196.0 * (v / rows.len() as f64).sqrt())
        };
        let share = rotated_share(Runner::Cpu, cfg, level, &field, seed, share_games);
        let (v, ve) = stat(&|r| r.0);
        let (g, ge) = stat(&|r| r.1.iter().sum());
        println!("\n  {name}: wins {:.2}%, {:+.2} short of the play-on strategy; by the prices {v:+.2} +/-{ve:.2}  ({:.0?})", share * 100.0, (top - share) * 100.0, t.elapsed());
        println!("    the best option at every decision gains {g:.2} +/-{ge:.2}:");
        for (k, (_, kind)) in KINDS.iter().enumerate() {
            let (m, e) = stat(&|r| r.1[k]);
            println!("      {kind:<44}{m:>7.2} +/-{e:.2}");
        }
    }
}
