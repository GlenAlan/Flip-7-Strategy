//! Trainer: a person plays one seat against the computer. Each of their decisions is
//! compared with the three levels of the strategy card (`docs/strategy-card.pdf`; the
//! levels are in `sim_strategies::levels`), and priced by simulation: how often they win
//! from there after each option ([`Pricing`], on top of `sim_strategies::whatif`).
//!
//! The game runs on a worker thread with [`play_game`]. The person's seat is a strategy
//! that sends a [`Request`] (a snapshot of the table and the decision) to the window and
//! blocks until the [`Answer`] comes back; an observer streams every event with a
//! snapshot. Dropping the [`Live`] handle ends the game: the person's seat stops
//! waiting and every seat stays from then on, so the worker plays the game out at once
//! and exits.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use sim_engine::cards::{CARDS_PER_DECK, FLIP_THREE, FREEZE, full_deck};
use sim_engine::strategy::{behind_near_target, next_pile, rule_target};
use sim_engine::{Card, Config, Event, Observer, Outcome, ParamStrategy, Rng, State, Strategy, TargetRule, Targeting, play_game};
use sim_strategies::counting::{CountCard, EndChart, ScoreRule};
use sim_strategies::whatif::{Made, Position, Values};
use sim_strategies::{AnyStrategy, levels};

/// The three levels of the strategy card.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    Simple,
    Intermediate,
    Advanced,
}

impl Level {
    pub const ALL: [Level; 3] = [Level::Simple, Level::Intermediate, Level::Advanced];

    pub fn name(self) -> &'static str {
        match self {
            Level::Simple => "Simple",
            Level::Intermediate => "Intermediate",
            Level::Advanced => "Advanced",
        }
    }

    pub fn index(self) -> usize {
        self as usize
    }
}

/// A decision the person is asked to make.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    HitOrStay,
    /// Who receives `card` (Freeze, Flip Three or a spare Second Chance); bit `i` of
    /// `candidates` set = seat `i` can be chosen.
    Target { card: Card, candidates: u64 },
}

impl Decision {
    pub fn heading(&self) -> &'static str {
        match self {
            Decision::HitOrStay => "Your turn",
            Decision::Target { card: FREEZE, .. } => "Your turn. You play a Freeze: whom do you freeze?",
            Decision::Target { card: FLIP_THREE, .. } => "Your turn. You play a Flip Three: who flips three?",
            Decision::Target { .. } => "Your turn. You have a spare Second Chance: whom do you give it to?",
        }
    }

    /// Every answer that can be given, in the order shown.
    pub fn options(&self) -> Vec<Answer> {
        match *self {
            Decision::HitOrStay => vec![Answer::Hit, Answer::Stay],
            Decision::Target { candidates, .. } => (0..64).filter(|i| candidates >> i & 1 == 1).map(Answer::Target).collect(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Hit,
    Stay,
    Target(usize),
}

impl Answer {
    /// The answer in words, for the person in seat `you`.
    pub fn text(self, you: usize) -> String {
        match self {
            Answer::Hit => "hit".into(),
            Answer::Stay => "stay".into(),
            Answer::Target(i) if i == you => "yourself".into(),
            Answer::Target(i) => format!("seat {i}"),
        }
    }

    /// The answer as `sim_strategies::whatif` writes it.
    pub fn code(self) -> u8 {
        match self {
            Answer::Hit => 1,
            Answer::Stay => 0,
            Answer::Target(i) => i as u8,
        }
    }
}

/// The person in `seat` must make `decision`; `state` is the table at that moment.
#[derive(Clone, Debug)]
pub struct Request {
    pub state: State,
    pub seat: usize,
    pub decision: Decision,
}

/// What one level would do, and why (empty if no reason could be given).
#[derive(Clone, Debug, PartialEq)]
pub struct Advice {
    pub level: Level,
    pub answer: Answer,
    pub reason: String,
    /// The stay point, if the choice was made by one.
    pub stay: Option<Stay>,
}

/// Stay once your numbers add up to `at`.
#[derive(Clone, Debug, PartialEq)]
pub struct Stay {
    pub at: i32,
    /// "27 on the card, count +2", or empty if nothing moved it.
    pub change: String,
}

/// A hit or stay worked out rule by rule.
pub struct Why {
    pub hit: bool,
    pub reason: String,
    pub stay: Option<Stay>,
}

impl Why {
    /// A rule other than the stay point.
    fn rule(hit: bool, reason: impl Into<String>) -> Why {
        Why { hit, reason: reason.into(), stay: None }
    }
}

/// One decision of the person, with what each level would have done and what each option
/// was worth.
#[derive(Clone, Debug)]
pub struct Record {
    pub req: Request,
    pub chosen: Answer,
    pub advice: [Advice; 3],
    /// Win shares of the options; still growing until `priced`.
    pub values: Values,
    pub priced: bool,
}

impl Record {
    pub fn agrees(&self, level: Level) -> bool {
        self.advice[level.index()].answer == self.chosen
    }

    /// The option that wins most in the simulations.
    pub fn best(&self) -> Answer {
        let all = self.req.decision.options();
        all.iter().copied().find(|a| a.code() == self.values.best()).unwrap_or(all[0])
    }

    /// A free hit (no numbers, one number or a Second Chance, and every level hits) that
    /// was taken. Every player takes these, so they say nothing about how well you play.
    pub fn free_hit_taken(&self) -> bool {
        let p = &self.req.state.players[self.req.seat];
        self.req.decision == Decision::HitOrStay
            && self.chosen == Answer::Hit
            && (p.number_count() <= 1 || p.second_chance)
            && self.advice.iter().all(|a| a.answer == Answer::Hit)
    }
}

/// How an option compares with the one that wins most in the simulations.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Verdict {
    Best,
    /// The simulations can't tell the best option from this one (or from the next one, if
    /// this is the best).
    Close,
    /// This much less win chance than the best option.
    GivesUp(f64),
}

/// Differences in win chance below this count as none (they would show as 0.0%).
const SMALLEST: f64 = 0.0005;

/// The win chance given up by `a`: 0 unless it is clearly worse than the best option.
pub fn given_up(v: &Values, a: Answer) -> f64 {
    v.cost(a.code()).filter(|&c| c >= SMALLEST).unwrap_or(0.0)
}

/// `None` before the first simulations are in.
pub fn verdict(v: &Values, a: Answer) -> Option<Verdict> {
    v.chance(a.code())?;
    let cost = given_up(v, a);
    if cost > 0.0 {
        return Some(Verdict::GivesUp(cost));
    }
    let rival = v.options.iter().any(|&o| o != a.code() && v.cost(o).is_some_and(|c| c < SMALLEST));
    Some(if rival { Verdict::Close } else { Verdict::Best })
}

/// Decisions made in a game, not counting the free hits taken: how many agreed with each
/// level, and the win chance given up.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Tally {
    pub decisions: u32,
    pub free_hits: u32,
    pub agree: [u32; 3],
    /// Given up by the person, and what each level would have given up at the same
    /// decisions.
    pub yours: f64,
    pub levels: [f64; 3],
    /// Decisions still being simulated.
    pub pending: u32,
}

impl Tally {
    pub fn of(history: &[Record]) -> Tally {
        let mut t = Tally::default();
        for r in history {
            if r.free_hit_taken() {
                t.free_hits += 1;
                continue;
            }
            t.decisions += 1;
            t.pending += !r.priced as u32;
            t.yours += given_up(&r.values, r.chosen);
            for l in Level::ALL {
                t.agree[l.index()] += r.agrees(l) as u32;
                t.levels[l.index()] += given_up(&r.values, r.advice[l.index()].answer);
            }
        }
        t
    }

    pub fn percent(&self, level: Level) -> f64 {
        100.0 * self.agree[level.index()] as f64 / self.decisions.max(1) as f64
    }
}

/// The three levels for one player count, each with or without the endgame chart.
#[derive(Clone, Debug)]
pub struct Levels {
    levels: [CountCard; 3],
}

impl Levels {
    pub fn new(players: usize, chart: bool) -> Self {
        let end = if chart { levels::END_CHART } else { EndChart::default() };
        let plain = |p: ParamStrategy| CountCard::late_only(p, ScoreRule::default());
        let all = [plain(levels::simple(players)), plain(levels::intermediate(players)), levels::advanced(players)];
        Levels { levels: all.map(|c| c.with_end(end)) }
    }

    /// The level's rules.
    pub fn card(&self, level: Level) -> &CountCard {
        &self.levels[level.index()]
    }

    /// The level as a player.
    pub fn strategy(&self, level: Level) -> AnyStrategy {
        self.card(level).clone().into()
    }

    pub fn targeting(&self, level: Level) -> Targeting {
        self.card(level).base.targeting
    }

    /// What `level` would do. The answer comes from the level's strategy itself; the
    /// reason is worked out separately, rule by rule, and dropped if it disagrees.
    pub fn advise(&self, level: Level, req: &Request) -> Advice {
        let (st, seat) = (&req.state, req.seat);
        let mut s = self.strategy(level);
        // The levels are deterministic; the generator is only there to satisfy the trait.
        let mut rng = Rng::for_game(0, 0);
        match req.decision {
            Decision::HitOrStay => {
                let hit = s.hit(st, seat, &mut rng);
                let answer = if hit { Answer::Hit } else { Answer::Stay };
                let why = Some(self.explain_hit(level, st, seat)).filter(|w| w.hit == hit);
                let (reason, stay) = why.map_or_else(Default::default, |w| (w.reason, w.stay));
                Advice { level, answer, reason, stay }
            }
            Decision::Target { card, candidates } => {
                let t = s.target(st, seat, card, candidates, &mut rng);
                // As the engine does with an illegal pick.
                let to = if t < 64 && candidates >> t & 1 == 1 { t } else { candidates.trailing_zeros() as usize };
                let (why_to, reason) = explain_target(self.targeting(level), st, seat, card, candidates);
                Advice { level, answer: Answer::Target(to), reason: if why_to == to { reason } else { String::new() }, stay: None }
            }
        }
    }

    pub fn advise_all(&self, req: &Request) -> [Advice; 3] {
        Level::ALL.map(|l| self.advise(l, req))
    }

    /// Hit (`true`) or stay at `level`, worked out rule by rule as on the card, and why.
    pub fn explain_hit(&self, level: Level, st: &State, seat: usize) -> Why {
        let c = self.card(level);
        let (count, scores) = shifts(c, st, seat);
        let source = if c.end.cell(st, seat).is_some() { "chart" } else { "scores" };
        explain_param(&c.base, st, seat, &[("count", count), (source, scores)])
    }
}

/// A level's changes to the stay point: (the count, the scores or the endgame chart), as
/// in `CountCard::hit`.
pub fn shifts(c: &CountCard, st: &State, seat: usize) -> (i32, i32) {
    let p = &st.players[seat];
    let count = if p.number_count() == 0 || c.per_point == 0.0 {
        0
    } else {
        let (full, est) = c.bust_chances(st, p);
        (c.per_point as f64 * (full - est)).round() as i32
    };
    (count, c.score_shift(st, seat))
}

/// `ParamStrategy::hit_shifted` step by step, with the stay point moved by the sum of
/// `shifts` (named changes, shown when not zero).
fn explain_param(p: &ParamStrategy, st: &State, seat: usize, shifts: &[(&str, i32)]) -> Why {
    let target = st.cfg.target;
    let mine = st.projected(seat);
    // (Best projected total, seat) among the others still in the round, those out of
    // it, and all of them.
    let mut active: Option<(u32, usize)> = None;
    let (mut done, mut any) = (None, None);
    for i in (0..st.cfg.n()).filter(|&i| i != seat) {
        let v = st.projected(i);
        let slot = if st.players[i].is_active() { &mut active } else { &mut done };
        for best in [slot, &mut any] {
            if best.is_none_or(|(b, _)| v > b) {
                *best = Some((v, i));
            }
        }
    }
    let best_active = active.map_or(0, |a| a.0);
    let best_done = done.map_or(0, |d| d.0);
    if p.endgame && mine >= target && mine > best_done && mine > best_active + p.lead as u32 {
        let margin = if p.lead > 0 { format!(" and more than {} clear of everyone still in", p.lead) } else { String::new() };
        return Why::rule(false, format!("stay to win: banking now gives you {mine}, {target} or more, ahead of everyone{margin}"));
    }
    if p.chase
        && let Some((v, i)) = done
        && v >= target
        && v >= mine
    {
        return Why::rule(true, format!("don't stop behind: seat {i} has finished on {v}, past {target} and not behind your {mine}"));
    }
    if p.push > 0 && behind_near_target(st, seat, p.push as u32) {
        let (v, i) = any.unwrap_or((0, seat));
        let from = target.saturating_sub(p.push as u32);
        return Why::rule(true, format!("don't stop behind: you have {mine} with this round, {from} or more, and seat {i} has {v}"));
    }
    let pl = &st.players[seat];
    if p.sc_hit && pl.second_chance {
        return Why::rule(true, "free hit: you hold a Second Chance");
    }
    let k = pl.number_count() as usize;
    if k == 0 {
        return Why::rule(true, "free hit: you hold no numbers");
    }
    if k >= 7 {
        return Why::rule(false, "seven numbers");
    }
    let sum = pl.number_sum() as i32;
    let extra: i32 = shifts.iter().map(|s| s.1).sum();
    let hit = sum < p.stay_at[k - 1] as i32 + p.shift(st, seat) + extra;
    let mut card = p.stay_at[k - 1];
    if card == u8::MAX {
        // One number: the simple level's single stay point still applies on paper (one
        // number can't reach it); the other levels say "always hit with one number".
        if p.stay_at[1..].iter().all(|&s| s == p.stay_at[1]) {
            card = p.stay_at[1];
        } else {
            return Why::rule(hit, format!("always hit with {}", if k == 1 { "one number" } else { "two numbers" }));
        }
    }
    let card = card as i32 + p.shift(st, seat);
    let at = card + extra;
    let parts: Vec<String> = shifts.iter().filter(|s| s.1 != 0).map(|(name, v)| format!("{name} {v:+}")).collect();
    let change = if parts.is_empty() { String::new() } else { format!("{card} on the card, {}", parts.join(", ")) };
    // Two different numbers add up to at most 12 + 11.
    let reason = if k == 2 && at > 23 {
        format!("always hit with two numbers: they can't add up to {at}")
    } else {
        let detail = if change.is_empty() { String::new() } else { format!(" ({change})") };
        let numbers = if k == 1 { "1 number".to_string() } else { format!("{k} numbers") };
        format!("stay at {at}{detail} with {numbers}, you have {sum}")
    };
    Why { hit, reason, stay: Some(Stay { at, change }) }
}

/// The seat `t` picks to receive `card`, worked out as on the card, and why.
fn explain_target(t: Targeting, st: &State, seat: usize, card: Card, candidates: u64) -> (usize, String) {
    if card == FLIP_THREE && candidates >> seat & 1 == 1 && t.flips_self(&st.players[seat]) {
        let why = if t.self_flip == 1 { "while you hold no numbers" } else { "it costs you little with this hand" };
        return (seat, format!("Flip Three on yourself {why}"));
    }
    let rule = t.rule_for(card);
    if rule == TargetRule::Random {
        return (usize::MAX, String::new());
    }
    let to = rule_target(st, seat, rule, candidates);
    let verb = match card {
        FREEZE => "Freeze",
        FLIP_THREE => "Flip Three on",
        _ => "spare Second Chance to",
    };
    let who = if to == seat { "you".to_string() } else { format!("seat {to}") };
    let reason = match rule {
        TargetRule::Leader => format!("{verb} the leader: {who} has {} with this round's points", st.projected(to)),
        TargetRule::MostAtRisk => format!("{verb} whoever has most at risk: {who} has {} in front", st.players[to].round_score()),
        TargetRule::LeastProgress => format!("{verb} whoever has least in front: {who} has {}", st.players[to].round_score()),
        TargetRule::Trailing => format!("{verb} whoever is furthest behind: {who} has {} with this round's points", st.projected(to)),
        TargetRule::Banked => format!("{verb} whoever has the most banked: {who} has {}", st.players[to].total),
        TargetRule::BankedLessFront => {
            let (banked, front) = (st.players[to].total, st.players[to].round_score());
            let less = banked as i32 - front as i32;
            format!("{verb} whoever has the most banked less the points in front of them: {who} has {banked} - {front} = {less}")
        }
        TargetRule::Random => unreachable!(),
    };
    (to, reason)
}

/// What the advanced count sees: (number, copies seen since the last shuffle, the normal
/// count for the share of the deck used) for the 12s, 11s and 10s, and the cards left
/// in the pile drawn from next. Cards in front of players count as seen.
pub fn count_view(st: &State) -> ([(usize, u32, f64); 3], u32) {
    let full = full_deck(st.cfg.decks);
    let pile = next_pile(st);
    let left = if std::ptr::eq(pile, &st.deck) { st.deck_len } else { st.discard_len };
    let used = 1.0 - left as f64 / (st.cfg.decks as u32 * CARDS_PER_DECK) as f64;
    let row = |n: usize| (n, full[n].saturating_sub(pile[n]) as u32, full[n] as f64 * used);
    ([row(12), row(11), row(10)], left)
}

/// The card's change to the stay point per copy above or below normal, by cards left.
pub fn change_per_copy(left: u32) -> f32 {
    match left {
        70.. => 0.5,
        45..=69 => 1.0,
        30..=44 => 1.5,
        20..=29 => 2.0,
        12..=19 => 3.0,
        _ => 5.0,
    }
}

// ---- the person's seat ----------------------------------------------------------------

/// Called after each message to the window (to wake it up).
pub type Notify = Arc<dyn Fn() + Send + Sync>;

/// From the game to the window.
pub enum Msg {
    /// An event, with the table just after it.
    Event(Event, Box<State>),
    /// The person must decide; the game waits for an [`Answer`]. With every answer given
    /// so far in the game, from which it can be replayed up to this point.
    Ask(Box<Request>, Vec<Made>),
    Over(Outcome),
}

enum Role {
    Human { ask: Sender<Msg>, reply: Receiver<Answer>, notify: Notify },
    Bot(AnyStrategy),
}

struct Seat {
    role: Role,
    stop: Arc<AtomicBool>,
    /// Every answer given in the game, shared by the seats.
    made: Arc<Mutex<Vec<Made>>>,
}

impl Seat {
    fn stopped(&self) -> bool {
        self.stop.load(Ordering::Relaxed)
    }

    /// Ask the person; `None` (and stop the game) if the window has gone.
    fn ask(&mut self, st: &State, seat: usize, decision: Decision) -> Option<Answer> {
        let Role::Human { ask, reply, notify } = &self.role else { return None };
        let made = self.made.lock().expect("answers lock").clone();
        if ask.send(Msg::Ask(Box::new(Request { state: st.clone(), seat, decision }), made)).is_err() {
            self.stop.store(true, Ordering::Relaxed);
            return None;
        }
        notify();
        let answer = reply.recv().ok();
        if answer.is_none() {
            self.stop.store(true, Ordering::Relaxed);
        }
        answer
    }

    fn note(&self, answer: u8, rng: &Rng) {
        self.made.lock().expect("answers lock").push(Made { answer, rng: *rng });
    }
}

/// Once the game is stopped every seat stays and takes the first legal target, so the
/// rest of the game takes no time.
impl Strategy for Seat {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        if self.stopped() {
            return false;
        }
        let hit = match &mut self.role {
            Role::Bot(s) => s.hit(st, seat, rng),
            Role::Human { .. } => self.ask(st, seat, Decision::HitOrStay) == Some(Answer::Hit),
        };
        self.note(hit as u8, rng);
        hit
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let first = candidates.trailing_zeros() as usize;
        if self.stopped() {
            return first;
        }
        let to = match &mut self.role {
            Role::Bot(s) => s.target(st, seat, card, candidates, rng),
            Role::Human { .. } => match self.ask(st, seat, Decision::Target { card, candidates }) {
                Some(Answer::Target(t)) => t,
                _ => first,
            },
        };
        self.note(to as u8, rng);
        to
    }
}

struct Stream {
    tx: Sender<Msg>,
    notify: Notify,
    stop: Arc<AtomicBool>,
}

impl Observer for Stream {
    fn on(&mut self, st: &State, e: Event) {
        if self.stop.load(Ordering::Relaxed) {
            return;
        }
        if self.tx.send(Msg::Event(e, Box::new(st.clone()))).is_err() {
            self.stop.store(true, Ordering::Relaxed);
        }
        (self.notify)();
    }
}

/// A game in progress on a worker thread. Dropping it ends the game.
pub struct Live {
    pub rx: Receiver<Msg>,
    reply: Option<Sender<Answer>>,
    stop: Arc<AtomicBool>,
}

impl Live {
    /// Start game `game` of run `seed`, the person (if any) in seat `human`, the other seats
    /// played by `players` (one per seat; the entry for the person's seat is not used).
    pub fn start(cfg: Config, seed: u32, game: u64, human: Option<usize>, players: Vec<AnyStrategy>, notify: Notify) -> Live {
        assert!(human.is_none_or(|h| h < cfg.n()) && players.len() >= cfg.n(), "one strategy per seat, and the person's seat among them");
        let (tx, rx) = channel();
        let (reply, answers) = channel();
        let stop = Arc::new(AtomicBool::new(false));
        let made = Arc::new(Mutex::new(Vec::new()));
        let mut answers = Some(answers);
        let mut seats: Vec<Seat> = players
            .into_iter()
            .take(cfg.n())
            .enumerate()
            .map(|(i, s)| {
                let role = match answers.take_if(|_| human == Some(i)) {
                    Some(reply) => Role::Human { ask: tx.clone(), reply, notify: notify.clone() },
                    None => Role::Bot(s),
                };
                Seat { role, stop: stop.clone(), made: made.clone() }
            })
            .collect();
        let mut obs = Stream { tx: tx.clone(), notify: notify.clone(), stop: stop.clone() };
        std::thread::spawn(move || {
            let out = play_game(cfg, seed, game, &mut seats, &mut obs);
            let _ = tx.send(Msg::Over(out));
            notify();
        });
        Live { rx, reply: Some(reply), stop }
    }

    /// Send the person's answer; `false` if the game is no longer there to take it.
    pub fn answer(&self, a: Answer) -> bool {
        self.reply.as_ref().is_some_and(|r| r.send(a).is_ok())
    }

    /// End the game: the person's seat stops waiting, and every seat stays from now on.
    pub fn stop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        self.reply = None;
    }
}

impl Drop for Live {
    fn drop(&mut self) {
        self.stop();
    }
}

// ---- what each option is worth ---------------------------------------------------------

/// The win chance after each option of one decision, simulated in the background: more
/// and more games until the options are told apart. Dropping it stops the work.
pub struct Pricing {
    values: Arc<Mutex<Values>>,
    done: Arc<AtomicBool>,
    stop: Arc<AtomicBool>,
}

impl Pricing {
    /// Simulated games for each option: the first batch, and the most in all.
    const FIRST: u32 = 2_000;
    const MOST: u32 = 400_000;
    /// Stop once the win chances are known to about this much (see [`Values::settled`]).
    const CLOSE: f64 = 0.0005;
    const TIME: Duration = Duration::from_secs(10);

    pub fn start(p: Position, notify: Notify) -> Pricing {
        let job = Pricing {
            values: Arc::new(Mutex::new(Values::new(&p.options))),
            done: Arc::new(AtomicBool::new(false)),
            stop: Arc::new(AtomicBool::new(false)),
        };
        let (values, done, stop) = (job.values.clone(), job.done.clone(), job.stop.clone());
        std::thread::spawn(move || {
            // Leave half the machine for the window, the game and whatever else is running.
            let threads = std::thread::available_parallelism().map_or(1, |t| t.get().div_ceil(2));
            let start = Instant::now();
            let mut all = Values::new(&p.options);
            while all.rollouts < Self::MOST && start.elapsed() < Self::TIME && !all.settled(Self::CLOSE) {
                // Double the number each time.
                let batch = all.rollouts.max(Self::FIRST).min(Self::MOST - all.rollouts);
                all.merge(&p.parallel(all.rollouts, batch, threads, &stop));
                if stop.load(Ordering::Relaxed) {
                    return;
                }
                *values.lock().expect("values lock") = all.clone();
                notify();
            }
            done.store(true, Ordering::Release);
            notify();
        });
        job
    }

    /// The results so far, and whether they are final.
    pub fn values(&self) -> (Values, bool) {
        let done = self.done.load(Ordering::Acquire);
        (self.values.lock().expect("values lock").clone(), done)
    }
}

impl Drop for Pricing {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::cards::SECOND_CHANCE;
    use crate::players::{Player, play_on};
    use sim_engine::{Status, StrategySpec};
    use std::cell::{Cell, RefCell};

    /// Plays like `inner`, and checks at every decision that the reasons of all three
    /// levels lead to the same choice as the levels' strategies.
    struct Probe {
        inner: AnyStrategy,
        levels: Levels,
        checked: usize,
        count_moved: usize,
        chart_moved: usize,
    }

    impl Strategy for Probe {
        fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
            let req = Request { state: st.clone(), seat, decision: Decision::HitOrStay };
            for l in Level::ALL {
                let a = self.levels.advise(l, &req);
                let why = self.levels.explain_hit(l, st, seat);
                assert_eq!(a.answer == Answer::Hit, why.hit, "{l:?}: {}\n{st:?}", why.reason);
                assert!(!a.reason.is_empty());
                // Where a stay point decides, it alone gives the answer.
                if let Some(s) = a.stay {
                    assert_eq!((st.players[seat].number_sum() as i32) < s.at, why.hit, "{l:?}: {}", a.reason);
                }
            }
            let card = self.levels.card(Level::Advanced);
            let (count, scores) = shifts(card, st, seat);
            self.count_moved += (count != 0) as usize;
            self.chart_moved += (scores != 0 && card.end.cell(st, seat).is_some()) as usize;
            self.checked += 1;
            self.inner.hit(st, seat, rng)
        }

        fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
            let req = Request { state: st.clone(), seat, decision: Decision::Target { card, candidates } };
            for a in self.levels.advise_all(&req) {
                let Answer::Target(t) = a.answer else { panic!("{a:?}") };
                assert!(candidates >> t & 1 == 1);
                assert!(!a.reason.is_empty(), "{a:?}");
            }
            self.checked += 1;
            self.inner.target(st, seat, card, candidates, rng)
        }
    }

    #[test]
    fn reasons_lead_to_the_levels_choices() {
        let mut moved = 0;
        for (n, chart) in (2..=8).flat_map(|n| [(n, false), (n, true)]) {
            let levels = Levels::new(n, chart);
            let mut seats: Vec<Probe> = (0..n)
                .map(|i| Probe { inner: levels.strategy(Level::ALL[i % 3]), levels: levels.clone(), checked: 0, count_moved: 0, chart_moved: 0 })
                .collect();
            for g in 0..150 {
                play_game(Config::new(n), 7, g, &mut seats, &mut ());
            }
            assert!(seats.iter().all(|s| s.checked > 100), "{n} players");
            moved += seats.iter().map(|s| s.count_moved).sum::<usize>();
            let by_chart: usize = seats.iter().map(|s| s.chart_moved).sum();
            assert_eq!(by_chart > 100, chart, "{n} players: the chart moved the stay point {by_chart} times");
        }
        assert!(moved > 100, "the count should move the stay point sometimes: {moved}");
    }

    /// Without the chart, the levels play exactly as the card's three levels.
    #[test]
    fn the_levels_are_the_cards() {
        for n in 2..=8 {
            let levels = Levels::new(n, false);
            let cards: [AnyStrategy; 3] = [
                StrategySpec::Param(levels::simple(n)).into(),
                StrategySpec::Param(levels::intermediate(n)).into(),
                levels::advanced(n).into(),
            ];
            for (l, card) in Level::ALL.into_iter().zip(cards) {
                for g in 0..50 {
                    let (mut a, mut b) = (vec![levels.strategy(l); n], vec![card.clone(); n]);
                    assert_eq!(play_game(Config::new(n), 9, g, &mut a, &mut ()), play_game(Config::new(n), 9, g, &mut b, &mut ()));
                }
            }
        }
    }

    /// Four players, fresh round, everyone active with nothing in front.
    fn table() -> State {
        let mut st = State::new(Config::new(4));
        st.start_round();
        st
    }

    fn give(st: &mut State, seat: usize, numbers: &[u8]) {
        for &n in numbers {
            st.players[seat].numbers |= 1 << n;
            st.players[seat].front += 1;
            st.table[n as usize] += 1;
            st.deck[n as usize] -= 1;
            st.deck_len -= 1;
        }
    }

    fn ask(st: &State, decision: Decision) -> [Advice; 3] {
        ask_with(st, decision, false)
    }

    fn ask_with(st: &State, decision: Decision, chart: bool) -> [Advice; 3] {
        Levels::new(st.cfg.n(), chart).advise_all(&Request { state: st.clone(), seat: 0, decision })
    }

    #[test]
    fn the_chart_moves_every_level() {
        // The card's example: 120 banked, the leader on 185 with this round's points: +4.
        let mut st = table();
        give(&mut st, 0, &[9, 8, 7]);
        st.players[0].total = 120;
        st.players[2].total = 185;
        for a in &ask_with(&st, Decision::HitOrStay, true)[..2] {
            assert_eq!(a.answer, Answer::Hit);
            assert_eq!(a.reason, "stay at 31 (27 on the card, chart +4) with 3 numbers, you have 24");
        }
        // With 28 the chart changes the answer.
        let mut st = table();
        give(&mut st, 0, &[12, 9, 7]);
        st.players[0].total = 120;
        st.players[2].total = 185;
        assert_eq!(ask(&st, Decision::HitOrStay)[1].answer, Answer::Stay);
        assert_eq!(ask_with(&st, Decision::HitOrStay, true)[1].answer, Answer::Hit);
        // At the advanced level it takes the place of the score rule (3 later here).
        let [_, _, plain] = ask(&st, Decision::HitOrStay);
        let [_, _, chart] = ask_with(&st, Decision::HitOrStay, true);
        assert!(plain.reason.contains("scores +3") && !plain.reason.contains("chart"), "{}", plain.reason);
        assert!(chart.reason.contains("chart +4") && !chart.reason.contains("scores"), "{}", chart.reason);
    }

    #[test]
    fn stay_points_follow_the_card() {
        let mut st = table();
        give(&mut st, 0, &[12, 10, 6]); // 28 with three numbers
        let [s, i, a] = ask(&st, Decision::HitOrStay);
        // Simple: stay at 27. Intermediate: 27 with three numbers. Fresh deck: no count.
        assert_eq!((s.answer, i.answer, a.answer), (Answer::Stay, Answer::Stay, Answer::Stay));
        assert_eq!(s.reason, "stay at 27 with 3 numbers, you have 28");
        assert_eq!(i.reason, "stay at 27 with 3 numbers, you have 28");
        give(&mut st, 0, &[1]); // 29 with four: intermediate stays at 29, simple at 27
        let [s, i, _] = ask(&st, Decision::HitOrStay);
        assert_eq!((s.answer, i.answer), (Answer::Stay, Answer::Stay));
        assert_eq!(i.reason, "stay at 29 with 4 numbers, you have 29");
        let mut st = table();
        give(&mut st, 0, &[9]);
        let [s, i, _] = ask(&st, Decision::HitOrStay);
        assert_eq!((s.answer, i.answer), (Answer::Hit, Answer::Hit));
        assert_eq!(s.reason, "stay at 27 with 1 number, you have 9");
        assert_eq!(i.reason, "always hit with one number");
        st.players[0].second_chance = true;
        assert_eq!(ask(&st, Decision::HitOrStay)[1].reason, "free hit: you hold a Second Chance");
    }

    #[test]
    fn the_count_moves_the_advanced_stay_point() {
        // The card's example: you hold 12, 10 and 6 (28; the table says 27), and many
        // 12s have gone, so the pile is short of your 12 and the stay point rises.
        let mut st = table();
        give(&mut st, 0, &[12, 10, 6]);
        let gone: [(usize, u8); 6] = [(12, 7), (10, 4), (3, 2), (5, 3), (7, 4), (8, 4)];
        for (n, k) in gone {
            st.deck[n] -= k;
            st.discard[n] += k;
            st.deck_len -= k as u32;
            st.discard_len += k as u32;
        }
        let [_, i, a] = ask(&st, Decision::HitOrStay);
        assert_eq!(i.answer, Answer::Stay);
        assert_eq!(a.answer, Answer::Hit, "{}", a.reason);
        assert!(a.reason.contains("(27 on the card, count +"), "{}", a.reason);
        // Scores: 20 or more ahead of everyone, stay 3 sooner.
        let mut st = table();
        give(&mut st, 0, &[12, 10, 3]); // 25 with three
        st.players[0].total = 60;
        let [_, i, a] = ask(&st, Decision::HitOrStay);
        assert_eq!((i.answer, a.answer), (Answer::Hit, Answer::Stay));
        assert_eq!(a.reason, "stay at 24 (27 on the card, scores -3) with 3 numbers, you have 25");
    }

    #[test]
    fn endgame_rules_have_reasons() {
        let mut st = table();
        give(&mut st, 0, &[12, 2]);
        st.players[0].total = 190;
        let [s, ..] = ask(&st, Decision::HitOrStay);
        assert_eq!(s.answer, Answer::Stay);
        assert!(s.reason.starts_with("stay to win: banking now gives you 204"), "{}", s.reason);
        // Someone already out passed 200 ahead of you: keep hitting.
        let mut st = table();
        give(&mut st, 0, &[12, 11, 10]);
        st.players[2].total = 210;
        st.players[2].status = Status::Stayed;
        st.active -= 1;
        let [_, i, _] = ask(&st, Decision::HitOrStay);
        assert_eq!(i.answer, Answer::Hit);
        assert!(i.reason.starts_with("don't stop behind: seat 2 has finished on 210"), "{}", i.reason);
        // E3: 180 or more and someone at least as high.
        let mut st = table();
        give(&mut st, 0, &[12, 11, 10]);
        st.players[0].total = 160;
        st.players[1].total = 195;
        let [_, i, _] = ask(&st, Decision::HitOrStay);
        assert_eq!(i.answer, Answer::Hit);
        assert_eq!(i.reason, "don't stop behind: you have 193 with this round, 180 or more, and seat 1 has 195");
    }

    #[test]
    fn targets_follow_the_card() {
        let mut st = table();
        st.players[1].total = 100;
        st.players[2].total = 150;
        st.players[3].total = 50;
        give(&mut st, 3, &[12, 11]); // seat 3 has the most in front
        let all = st.active_mask();
        let [s, i, a] = ask(&st, Decision::Target { card: FREEZE, candidates: all });
        assert_eq!((s.answer, i.answer, a.answer), (Answer::Target(2), Answer::Target(2), Answer::Target(2)));
        assert_eq!(s.reason, "Freeze whoever has the most banked: seat 2 has 150");
        assert_eq!(i.reason, "Freeze whoever has the most banked less the points in front of them: seat 2 has 150 - 0 = 150");
        // With 30 in front of seat 2 and 135 banked by seat 1, a Freeze hurts seat 1 more.
        let mut close = st.clone();
        close.players[1].total = 135;
        give(&mut close, 2, &[12, 10, 8]);
        let [s, i, a] = ask(&close, Decision::Target { card: FREEZE, candidates: all });
        assert_eq!((s.answer, i.answer, a.answer), (Answer::Target(2), Answer::Target(1), Answer::Target(1)));
        // Flip Three: simple on the leader; the others on yourself while you hold no numbers.
        let [s, i, a] = ask(&st, Decision::Target { card: FLIP_THREE, candidates: all });
        assert_eq!((s.answer, i.answer, a.answer), (Answer::Target(2), Answer::Target(0), Answer::Target(0)));
        assert_eq!(i.reason, "Flip Three on yourself while you hold no numbers");
        // With a number, on whoever has most in front.
        give(&mut st, 0, &[4]);
        let [_, i, _] = ask(&st, Decision::Target { card: FLIP_THREE, candidates: all });
        assert_eq!(i.answer, Answer::Target(3));
        assert_eq!(i.reason, "Flip Three on whoever has most at risk: seat 3 has 23 in front");
        // A spare Second Chance to whoever is furthest behind, counting the points in
        // front (seat 0 can't take it).
        let gift = st.gift_mask(0);
        let [s, i, _] = ask(&st, Decision::Target { card: SECOND_CHANCE, candidates: gift });
        assert_eq!((s.answer, i.answer), (Answer::Target(3), Answer::Target(3)));
        assert_eq!(s.reason, "spare Second Chance to whoever is furthest behind: seat 3 has 73 with this round's points");
    }

    /// Win shares over 1000 simulated games: option `i` wins the first `wins[i]`.
    fn won(options: &[u8], wins: &[u32]) -> Values {
        let mut v = Values::new(options);
        for g in 0..1000 {
            v.add(&wins.iter().map(|&w| (g < w) as u8 as f64).collect::<Vec<_>>());
        }
        v
    }

    #[test]
    fn verdicts_need_a_clear_difference() {
        use Answer::Target;
        let v = won(&[1, 2, 3], &[300, 200, 299]);
        assert_eq!(verdict(&v, Target(1)), Some(Verdict::Close));
        assert_eq!(verdict(&v, Target(2)), Some(Verdict::GivesUp(0.1)));
        assert_eq!(verdict(&v, Target(3)), Some(Verdict::Close));
        let v = won(&[1, 0], &[300, 200]);
        assert_eq!((verdict(&v, Answer::Hit), verdict(&v, Answer::Stay)), (Some(Verdict::Best), Some(Verdict::GivesUp(0.1))));
        assert_eq!(verdict(&Values::new(&[1, 0]), Answer::Hit), None);
    }

    #[test]
    fn the_tally_adds_up_what_choices_give_up() {
        let mut st = table();
        give(&mut st, 0, &[12, 10, 6]); // every level stays
        let rec = |st: &State, chosen, stay_wins| {
            let req = Request { state: st.clone(), seat: 0, decision: Decision::HitOrStay };
            let advice = ask(st, Decision::HitOrStay);
            Record { req, chosen, advice, values: won(&[1, 0], &[300, stay_wins]), priced: true }
        };
        let mut all = vec![rec(&st, Answer::Stay, 400), rec(&st, Answer::Hit, 400)];
        let t = Tally::of(&all);
        assert_eq!((t.decisions, t.free_hits, t.agree, t.pending), (2, 0, [1, 1, 1], 0));
        assert!((t.yours - 0.1).abs() < 1e-12 && t.levels == [0.0; 3], "{t:?}");
        assert_eq!(t.percent(Level::Simple), 50.0);
        // A free hit counts only when it is missed.
        let mut free = table();
        give(&mut free, 0, &[9]);
        all.push(rec(&free, Answer::Hit, 100));
        assert_eq!(Tally::of(&all), Tally { free_hits: 1, ..t });
        all.push(rec(&free, Answer::Stay, 100));
        let t = Tally::of(&all);
        assert_eq!((t.decisions, t.free_hits, t.agree), (3, 1, [1, 1, 1]));
        assert!((t.yours - 0.3).abs() < 1e-12, "{t:?}");
    }

    #[test]
    fn the_count_view_matches_the_card() {
        let mut st = table();
        give(&mut st, 0, &[12]);
        let (rows, left) = count_view(&st);
        assert_eq!(left, CARDS_PER_DECK - 1);
        assert_eq!(rows[0].0, 12);
        assert_eq!(rows[0].1, 1);
        // Half the deck gone: the normal count of 12s is 6.
        st.deck_len = CARDS_PER_DECK / 2;
        let (rows, _) = count_view(&st);
        assert!((rows[0].2 - 6.0).abs() < 1e-9);
        assert_eq!(change_per_copy(47), 1.0);
        assert_eq!(change_per_copy(11), 5.0);
    }

    fn quiet() -> Notify {
        Arc::new(|| {})
    }

    /// Wait for the next message, failing the test after a few seconds.
    fn next(rx: &Receiver<Msg>) -> Option<Msg> {
        match rx.recv_timeout(Duration::from_secs(10)) {
            Ok(m) => Some(m),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => None,
            Err(e) => panic!("the game stalled: {e:?}"),
        }
    }

    #[test]
    fn a_person_plays_a_whole_game_through_the_channel() {
        let n = 3;
        let levels = Levels::new(n, false);
        let players = vec![levels.strategy(Level::Intermediate); n];
        let live = Live::start(Config::new(n), 5, 1, Some(1), players, quiet());
        let (mut asks, mut events, mut over) = (0, 0, None);
        while let Some(m) = next(&live.rx) {
            match m {
                Msg::Event(..) => events += 1,
                Msg::Ask(req, _) => {
                    assert_eq!(req.seat, 1);
                    asks += 1;
                    // Answer as the intermediate level would.
                    assert!(live.answer(levels.advise(Level::Intermediate, &req).answer));
                }
                Msg::Over(o) => over = Some(o),
            }
        }
        let o = over.expect("the game finished");
        assert!(o.best >= 200 && asks > 5 && events > 50, "{o:?} {asks} {events}");
        // Same seed and game with the card in every seat: the same game.
        let mut card = vec![levels.strategy(Level::Intermediate); n];
        assert_eq!(play_game(Config::new(n), 5, 1, &mut card, &mut ()), o);
    }

    /// Gives the answers in `made`, then keeps the table at the next decision and stays.
    struct Replay<'a> {
        made: &'a [Made],
        next: &'a Cell<usize>,
        seen: &'a RefCell<Option<(usize, State)>>,
    }

    impl Replay<'_> {
        fn next(&self, st: &State, seat: usize, rng: &mut Rng) -> Option<u8> {
            let k = self.next.replace(self.next.get() + 1);
            if k == self.made.len() {
                *self.seen.borrow_mut() = Some((seat, st.clone()));
            }
            self.made.get(k).map(|m| {
                *rng = m.rng;
                m.answer
            })
        }
    }

    impl Strategy for Replay<'_> {
        fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
            self.next(st, seat, rng) == Some(1)
        }

        fn target(&mut self, st: &State, seat: usize, _: Card, candidates: u64, rng: &mut Rng) -> usize {
            self.next(st, seat, rng).map_or(candidates.trailing_zeros() as usize, usize::from)
        }
    }

    /// The answers sent with each question lead back to the same table, also with
    /// opponents that draw random numbers to decide, so the simulations start from the
    /// decision the person is looking at.
    #[test]
    fn the_answers_so_far_lead_to_the_decision() {
        let (n, you) = (4, 2);
        let levels = Levels::new(n, false);
        let players = vec![AnyStrategy::from(StrategySpec::Random { hit_chance: 0.5 }); n];
        let live = Live::start(Config::new(n), 8, 3, Some(you), players, quiet());
        let mut asks = 0;
        while let Some(m) = next(&live.rx) {
            let Msg::Ask(req, made) = m else { continue };
            asks += 1;
            let (at, seen) = (Cell::new(0), RefCell::new(None));
            let mut seats: Vec<Replay> = (0..n).map(|_| Replay { made: &made, next: &at, seen: &seen }).collect();
            play_game(Config::new(n), 8, 3, &mut seats, &mut ());
            let (seat, state) = seen.borrow_mut().take().expect("the decision is reached");
            assert_eq!(seat, you);
            assert_eq!(format!("{state:?}"), format!("{:?}", req.state));
            live.answer(levels.advise(Level::Advanced, &req).answer);
        }
        assert!(asks > 5, "{asks}");
    }

    #[test]
    fn staying_on_nothing_is_priced_as_a_mistake() {
        let (n, you) = (3, 0);
        let players = vec![Levels::new(n, false).strategy(Level::Intermediate); n];
        let (seed, game, cfg) = (5, 1, Config::new(n));
        let live = Live::start(cfg, seed, game, Some(you), players, quiet());
        let (req, made) = loop {
            match next(&live.rx) {
                Some(Msg::Ask(req, made)) if req.decision == Decision::HitOrStay && req.state.players[you].round_score() == 0 => break (req, made),
                // Play on until there is nothing in front.
                Some(Msg::Ask(..)) => assert!(live.answer(Answer::Stay)),
                Some(_) => {}
                None => panic!("the game ended first"),
            }
        };
        let options = req.decision.options().into_iter().map(Answer::code).collect();
        let players = play_on(&[Player::You, Player::Card(Level::Intermediate), Player::Card(Level::Intermediate)], None).unwrap();
        let (tx, rx) = channel();
        let job = Pricing::start(
            Position { cfg, seed, game, made, seat: you, options, players },
            Arc::new(move || {
                let _ = tx.send(());
            }),
        );
        while !job.values().1 {
            rx.recv_timeout(Duration::from_secs(60)).expect("the simulations finish");
        }
        let (v, _) = job.values();
        assert_eq!(verdict(&v, Answer::Hit), Some(Verdict::Best));
        assert!(given_up(&v, Answer::Stay) > 0.01, "{v:?}");
    }

    #[test]
    fn stopping_ends_the_worker() {
        let n = 4;
        let levels = Levels::new(n, false);
        let mut live = Live::start(Config::new(n), 3, 2, Some(0), vec![levels.strategy(Level::Simple); n], quiet());
        // Wait for the first question, then walk away.
        while !matches!(next(&live.rx), Some(Msg::Ask(..))) {}
        live.stop();
        let start = Instant::now();
        while next(&live.rx).is_some() {}
        assert!(start.elapsed() < Duration::from_secs(5));
        assert!(!live.answer(Answer::Hit));
    }

    #[test]
    fn dropping_the_window_side_ends_the_worker() {
        let n = 2;
        let levels = Levels::new(n, false);
        let (tx, rx) = channel();
        let notify: Notify = Arc::new(move || {
            let _ = tx.send(());
        });
        let live = Live::start(Config::new(n), 1, 1, Some(0), vec![levels.strategy(Level::Advanced); n], notify);
        while !matches!(next(&live.rx), Some(Msg::Ask(..))) {}
        drop(live);
        // The worker holds the only other end of the notify channel: once it exits, the
        // channel disconnects.
        let start = Instant::now();
        loop {
            match rx.recv_timeout(Duration::from_secs(10)) {
                Ok(()) => continue,
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
                Err(e) => panic!("worker still running: {e:?}"),
            }
        }
        assert!(start.elapsed() < Duration::from_secs(5));
    }
}
