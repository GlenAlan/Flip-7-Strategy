//! A trial upper bound on any strategy's win share against fixed opponents: the win
//! rate of a player who knows every future card.
//!
//! sim bound [--players 4] [--games 2000] [--budget 20000] [--seed 51] [--field card|optimal]
//! sim bound --part penalty [--players 4] [--games 200] [--cap 2000000] [--free 1] [--fixed 1] [--near 1] [--keep 1] [--mine 1]
//!     the same relaxation with a penalty for using the future (see [`penalty`])
//!
//! A game is a fixed function of the players' choices and the game's stream of random
//! numbers (the opponents' rules are deterministic, and every draw takes the next
//! random number). A player who sees the whole stream in advance can pick the best line
//! of choices for that stream, so for any strategy that does not see the future,
//! win share <= E[best line wins], game by game ("information relaxation"). For each
//! game, a depth-first search over the clairvoyant's choices (every Hit/Stay and every
//! choice of target) looks for a line that wins or ties, replaying the game from the
//! start for each line it tries, latest choices first. A game counts as won if such a
//! line is found, as lost only if every line was tried, and as won if the search runs
//! out of budget, which keeps the bound valid.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use sim_engine::cards::{MAX_NUMBER, NUM_TYPES, PLUS_FIRST, PLUS_LAST, SEVEN_BONUS, X2, plus_value};
use sim_engine::{Card, Config, Event, Observer, Player, Rng, State, Status, Strategy, StrategySpec, play_game};
use sim_strategies::{AnyStrategy, WinModel, seat_share};

use crate::solved::four_player_card;
use crate::{library, open_gpu, opt, runner};

/// The clairvoyant's seat: follows `choices`, then a default rule, logging every
/// decision (number of options, option taken).
#[derive(Clone)]
struct Script {
    choices: Vec<u8>,
    pos: usize,
    log: Vec<(u8, u8)>,
    default: StrategySpec,
    /// Hit while holding no numbers (no choice logged as open).
    free: bool,
    /// Take the default rule's targets (no choice logged as open).
    fixed: bool,
    /// Follow the default rule except near the end of the game (see [`near_end`]).
    near: bool,
}

/// Near the end of the game: someone's projected total (yours included) is within 50
/// of the target, as in `sim gap`.
fn near_end(st: &State) -> bool {
    (0..st.cfg.n()).any(|i| st.projected(i) + 50 >= st.cfg.target)
}

impl Script {
    fn next(&mut self, options: u8, default: u8) -> u8 {
        let c = if self.pos < self.choices.len() { self.choices[self.pos] } else { default };
        self.pos += 1;
        self.log.push((options, c));
        c
    }
}

impl Strategy for Script {
    fn hit(&mut self, st: &State, seat: usize, _rng: &mut Rng) -> bool {
        // The default rule gets its own random numbers, so the game's stream is the same
        // whichever way a choice was made.
        if self.free && st.players[seat].number_count() == 0 {
            self.next(1, 0);
            return true;
        }
        let d = self.default.hit(st, seat, &mut Rng::for_game(0, 0)) as u8;
        if self.near && !near_end(st) {
            self.next(1, 0);
            return d == 1;
        }
        self.next(2, d) == 1
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, _rng: &mut Rng) -> usize {
        let opts: Vec<usize> = (0..64).filter(|&i| candidates >> i & 1 == 1).collect();
        let d = self.default.target(st, seat, card, candidates, &mut Rng::for_game(0, 0));
        let di = opts.iter().position(|&o| o == d).unwrap_or(0) as u8;
        if self.fixed {
            self.next(1, 0);
            return opts[di as usize];
        }
        opts[self.next(opts.len() as u8, di) as usize]
    }
}

#[derive(Clone)]
enum Seat {
    Me(Script),
    Other(AnyStrategy),
}

impl Strategy for Seat {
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    Won,
    Lost,
    Unknown,
}

struct Search<'a> {
    cfg: Config,
    seed: u32,
    game: u64,
    me: usize,
    seats: Vec<Seat>,
    default: &'a StrategySpec,
    nodes: u64,
    budget: u64,
}

impl Search<'_> {
    /// Replay with `choices`; returns (my share > 0, the decision log).
    fn replay(&mut self, choices: &[u8]) -> (bool, Vec<(u8, u8)>) {
        self.nodes += 1;
        self.seats[self.me] = Seat::Me(Script { choices: choices.to_vec(), pos: 0, log: Vec::new(), default: self.default.clone(), free: false, fixed: false, near: false });
        let out = play_game(self.cfg, self.seed, self.game, &mut self.seats, &mut ());
        let Seat::Me(s) = &self.seats[self.me] else { unreachable!() };
        (seat_share(out.winners, self.me) > 0.0, s.log.clone())
    }

    fn dfs(&mut self, prefix: &[u8]) -> Verdict {
        if self.nodes >= self.budget {
            return Verdict::Unknown;
        }
        let (won, log) = self.replay(prefix);
        if won {
            return Verdict::Won;
        }
        let mut unknown = false;
        for i in (prefix.len()..log.len()).rev() {
            let (options, taken) = log[i];
            for alt in (0..options).filter(|&a| a != taken) {
                let mut next: Vec<u8> = log[..i].iter().map(|&(_, c)| c).collect();
                next.push(alt);
                match self.dfs(&next) {
                    Verdict::Won => return Verdict::Won,
                    Verdict::Unknown => unknown = true,
                    Verdict::Lost => {}
                }
                if self.nodes >= self.budget {
                    return Verdict::Unknown;
                }
            }
        }
        if unknown { Verdict::Unknown } else { Verdict::Lost }
    }
}

pub fn bound(o: &HashMap<String, String>) {
    if o.get("part").map(String::as_str) == Some("penalty") {
        return penalty(o);
    }
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 2000u64);
    let budget = opt(o, "budget", 20_000u64);
    let seed = opt(o, "seed", 51u32);
    let field_name = o.get("field").map_or("card", String::as_str);
    let cfg = Config::new(n);
    let field: AnyStrategy = match field_name {
        "optimal" => {
            let gpu = open_gpu(o);
            library(o, n, runner(&gpu)).baseline()
        }
        _ => StrategySpec::Param(four_player_card()).into(),
    };
    let default = StrategySpec::Param(four_player_card());
    println!("\nClairvoyant upper bound, {n} players, against {} x {field_name}: {games} games, search budget {budget} replays per game.", n - 1);
    let t = Instant::now();
    let counts: [AtomicU64; 4] = Default::default(); // won, lost, unknown, default line won
    let nodes = AtomicU64::new(0);
    let next = AtomicU64::new(0);
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                loop {
                    let g = next.fetch_add(1, Ordering::Relaxed);
                    if g >= games {
                        break;
                    }
                    let me = (g % n as u64) as usize;
                    let seats = vec![Seat::Other(field.clone()); n];
                    let mut search = Search { cfg, seed, game: g, me, seats, default: &default, nodes: 0, budget };
                    let (card_won, _) = search.replay(&[]);
                    search.nodes = 0;
                    let v = search.dfs(&[]);
                    let k = match v {
                        Verdict::Won => 0,
                        Verdict::Lost => 1,
                        Verdict::Unknown => 2,
                    };
                    counts[k].fetch_add(1, Ordering::Relaxed);
                    if card_won {
                        counts[3].fetch_add(1, Ordering::Relaxed);
                    }
                    nodes.fetch_add(search.nodes, Ordering::Relaxed);
                }
            });
        }
    });
    let c: Vec<f64> = counts.iter().map(|x| x.load(Ordering::Relaxed) as f64 / games as f64).collect();
    let se = |p: f64| 1.96 * (p * (1.0 - p) / games as f64).sqrt();
    println!("  done in {:.0?}, {:.0} replays per game on average", t.elapsed(), nodes.load(Ordering::Relaxed) as f64 / games as f64);
    println!("  the card's own line wins or ties   {:>6.2}% +/- {:.2}", c[3] * 100.0, se(c[3]) * 100.0);
    println!("  a winning or tying line found      {:>6.2}% +/- {:.2}", c[0] * 100.0, se(c[0]) * 100.0);
    println!("  proved lost (every line tried)     {:>6.2}%", c[1] * 100.0);
    println!("  undecided within the budget        {:>6.2}%", c[2] * 100.0);
    let ub = c[0] + c[2];
    println!(
        "  upper bound on any strategy's win share (ties as wins): {:.2}% (95% confidence: below {:.2}%)",
        ub * 100.0,
        (ub + se(ub)) * 100.0
    );
}

// ---- with a penalty for using the future ------------------------------------------------

/// Your points this round after `card` lands in front of `p` (its immediate effect only:
/// a number, a modifier or a bust; other cards change nothing yet).
fn round_after(p: &Player, card: Card) -> u32 {
    if p.status == Status::Busted {
        return 0;
    }
    if card <= MAX_NUMBER {
        let bit = 1u16 << card;
        if p.numbers & bit != 0 {
            return if p.second_chance { p.round_score() } else { 0 };
        }
        let numbers = p.numbers | bit;
        let sum: u32 = (0..=MAX_NUMBER as u32).filter(|&i| numbers >> i & 1 == 1).sum();
        let seven = if numbers.count_ones() == 7 { SEVEN_BONUS } else { 0 };
        return (sum << p.doubles) + p.bonus as u32 + seven;
    }
    if (PLUS_FIRST..=PLUS_LAST).contains(&card) {
        return p.round_score() + plus_value(card) as u32;
    }
    if card == X2 {
        let seven = if p.number_count() == 7 { SEVEN_BONUS } else { 0 };
        return (p.number_sum() << (p.doubles + 1)) + p.bonus as u32 + seven;
    }
    p.round_score()
}

/// The penalty of one line: the sum over every draw (anyone's) of
/// f(state, card drawn) - E[f(state, card)], the expectation over the pile the card came
/// from. f is the win model's chance for `me` from the projected totals after the card's
/// immediate effect. Each term has mean zero for any strategy that does not see the
/// future, so subtracting their sum keeps the relaxation an upper bound.
struct Penalty<'a> {
    me: usize,
    model: &'a WinModel,
    sum: f64,
    /// Only draws made near the end of the game (a rule known before each draw, so
    /// the terms still have mean zero).
    near: bool,
    /// f counts the points in front of a player still in the round at this fraction.
    keep: f64,
    /// Only your own draws.
    mine: bool,
}

impl Observer for Penalty<'_> {
    fn on(&mut self, st: &State, ev: Event) {
        let Event::Draw { seat, card } = ev else { return };
        if self.near && !near_end(st) {
            return;
        }
        let seat = seat as usize;
        if self.mine && seat != self.me {
            return;
        }
        let n = st.cfg.n();
        // The pile before the draw: the card goes back.
        let mut pile = st.deck;
        pile[card as usize] += 1;
        let len = st.deck_len as f64 + 1.0;
        let keep = self.keep;
        let worth = |p: &Player, round: u32| p.total as f64 + if p.is_active() { keep * round as f64 } else { round as f64 };
        let f = |c: Card| -> f64 {
            let at = |i: usize| {
                let p = &st.players[i];
                if i == seat {
                    // A bust ends the round for the drawer; otherwise it is still in.
                    let r = round_after(p, c);
                    if r == 0 && p.round_score() > 0 { p.total as f64 } else { worth(p, r) }
                } else {
                    worth(p, p.round_score())
                }
            };
            let best = (0..n).filter(|&i| i != self.me).map(at).fold(0.0, f64::max);
            self.model.value(at(self.me), best)
        };
        let mut e = 0.0;
        for (t, &k) in pile.iter().enumerate().take(NUM_TYPES) {
            if k > 0 {
                e += k as f64 / len * f(t as Card);
            }
        }
        self.sum += f(card) - e;
    }
}

/// (game, lines tried, the card's share, the card's penalty, the best (share, share - penalty)).
type GameResult = (u64, u64, f64, f64, Option<(f64, f64)>);

struct Exhaustive<'a> {
    cfg: Config,
    seed: u32,
    game: u64,
    me: usize,
    seats: Vec<Seat>,
    default: &'a StrategySpec,
    model: &'a WinModel,
    free: bool,
    fixed: bool,
    near: bool,
    keep: f64,
    mine: bool,
    replays: u64,
    cap: u64,
}

impl Exhaustive<'_> {
    /// Replay with `choices`: (my share, the penalty, the decision log).
    fn replay(&mut self, choices: &[u8]) -> (f64, f64, Vec<(u8, u8)>) {
        self.replays += 1;
        self.seats[self.me] = Seat::Me(Script { choices: choices.to_vec(), pos: 0, log: Vec::new(), default: self.default.clone(), free: self.free, fixed: self.fixed, near: self.near });
        let mut pen = Penalty { me: self.me, model: self.model, sum: 0.0, near: self.near, keep: self.keep, mine: self.mine };
        let out = play_game(self.cfg, self.seed, self.game, &mut self.seats, &mut pen);
        let Seat::Me(s) = &self.seats[self.me] else { unreachable!() };
        (seat_share(out.winners, self.me), pen.sum, s.log.clone())
    }

    /// The best (share, share - penalty) over every line that starts with `prefix`
    /// (each maximised separately), or None past the cap.
    fn best(&mut self, prefix: &[u8]) -> Option<(f64, f64)> {
        if self.replays >= self.cap {
            return None;
        }
        let (w, z, log) = self.replay(prefix);
        let mut best = (w, w - z);
        for i in (prefix.len()..log.len()).rev() {
            let (options, taken) = log[i];
            for alt in (0..options).filter(|&a| a != taken) {
                let mut next: Vec<u8> = log[..i].iter().map(|&(_, c)| c).collect();
                next.push(alt);
                let (a, b) = self.best(&next)?;
                best = (best.0.max(a), best.1.max(b));
            }
        }
        Some(best)
    }
}

/// The clairvoyant bound with a penalty, against the round-optimal field: for each game,
/// every line of choices is tried (all of them, so the maximum is exact) and the game
/// scores max over lines of (share - penalty). With --free 1 the clairvoyant always hits
/// while holding no numbers, and with --fixed 1 it takes the card's targets; the bound
/// then holds for strategies that do the same. Games past the cap are reported, and the
/// bound is only stated if there are none.
fn penalty(o: &HashMap<String, String>) {
    let n = opt(o, "players", 4usize);
    let games = opt(o, "games", 200u64);
    let cap = opt(o, "cap", 2_000_000u64);
    let seed = opt(o, "seed", 53u32);
    let free = opt(o, "free", 1u8) == 1;
    let fixed = opt(o, "fixed", 1u8) == 1;
    let near = opt(o, "near", 0u8) == 1;
    let keep = opt(o, "keep", 1.0f64);
    let mine = opt(o, "mine", 0u8) == 1;
    let cfg = Config::new(n);
    let gpu = open_gpu(o);
    let lib = library(o, n, runner(&gpu));
    let field = lib.baseline();
    let model = lib.win_model.clone();
    let default = StrategySpec::Param(four_player_card());
    println!(
        "\nClairvoyant bound with a penalty, {n} players, against {} x the optimal table: {games} games, at most {cap} lines each{}{}.",
        n - 1,
        if free { "; always hits with no numbers" } else { "" },
        if fixed { "; the card's targets" } else { "" },
    );
    if near {
        println!("Away from the end the clairvoyant plays the card (without E3); it chooses only near the end (someone within 50 of the target).");
    }
    println!("Penalty: the win model at banked totals plus {keep} x the points in front of players still in the round{}.", if mine { "; only your own draws" } else { "" });
    let t = Instant::now();
    let results: std::sync::Mutex<Vec<GameResult>> = std::sync::Mutex::new(Vec::new());
    let next = AtomicU64::new(0);
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let g = next.fetch_add(1, Ordering::Relaxed);
                if g >= games {
                    break;
                }
                let me = (g % n as u64) as usize;
                let seats = vec![Seat::Other(field.clone()); n];
                let mut x = Exhaustive { cfg, seed, game: g, me, seats, default: &default, model: &model, free, fixed, near, keep, mine, replays: 0, cap };
                let (card_w, card_z, _) = x.replay(&[]);
                x.replays = 0;
                let r = x.best(&[]);
                results.lock().unwrap().push((g, x.replays, card_w, card_z, r));
            });
        }
    });
    let mut res = results.into_inner().unwrap();
    res.sort_by_key(|r| r.0);
    let done: Vec<_> = res.iter().filter(|r| r.4.is_some()).collect();
    let capped = res.len() - done.len();
    let mut lines: Vec<u64> = res.iter().map(|r| r.1).collect();
    lines.sort_unstable();
    let q = |f: f64| lines[((lines.len() - 1) as f64 * f) as usize];
    println!("  done in {:.0?}; lines per game: median {}, 90% {}, max {}; past the cap: {capped}", t.elapsed(), q(0.5), q(0.9), q(1.0));
    let k = done.len() as f64;
    let mean = |v: &dyn Fn(&&GameResult) -> f64| done.iter().map(v).sum::<f64>() / k;
    let sd = |v: &dyn Fn(&&GameResult) -> f64| {
        let m = mean(v);
        (done.iter().map(|r| (v(r) - m).powi(2)).sum::<f64>() / (k - 1.0)).sqrt() / k.sqrt()
    };
    let card = |r: &&GameResult| r.2;
    let card_pen = |r: &&GameResult| r.2 - r.3;
    let clair = |r: &&GameResult| r.4.unwrap().0;
    let pen = |r: &&GameResult| r.4.unwrap().1;
    println!("  over the {} games searched in full:", done.len());
    println!("    the card's own line                {:>7.2}% +/- {:.2}", 100.0 * mean(&card), 196.0 * sd(&card));
    println!("    the card's line, minus its penalty {:>7.2}% +/- {:.2}   (mean zero penalty: should match)", 100.0 * mean(&card_pen), 196.0 * sd(&card_pen));
    println!("    best line, no penalty              {:>7.2}% +/- {:.2}", 100.0 * mean(&clair), 196.0 * sd(&clair));
    println!("    best line with the penalty         {:>7.2}% +/- {:.2}   <- upper bound{}", 100.0 * mean(&pen), 196.0 * sd(&pen), if capped > 0 { " (not valid: some games past the cap)" } else { "" });
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Replaying a recorded line reproduces the game, and the default line is the card.
    #[test]
    fn replays_are_deterministic() {
        let cfg = Config::new(3);
        let field: AnyStrategy = StrategySpec::Param(four_player_card()).into();
        let default = StrategySpec::Param(four_player_card());
        for g in 0..20 {
            let mut s = Search { cfg, seed: 3, game: g, me: 1, seats: vec![Seat::Other(field.clone()); 3], default: &default, nodes: 0, budget: 10 };
            let (w1, log) = s.replay(&[]);
            let line: Vec<u8> = log.iter().map(|&(_, c)| c).collect();
            let (w2, log2) = s.replay(&line);
            assert_eq!((w1, &log), (w2, &log2));
            // The card's own game gives the same result.
            let mut card = vec![field.clone(); 3];
            let out = play_game(cfg, 3, g, &mut card, &mut ());
            assert_eq!(w1, seat_share(out.winners, 1) > 0.0);
        }
    }
}
