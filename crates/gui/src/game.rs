//! The game on show: everything that has happened in it, how far the window has shown it,
//! and your decisions.

use std::sync::Arc;

use eframe::egui;
use sim_engine::cards::SECOND_CHANCE;
use sim_engine::{Card, Config, Event, Outcome, State};
use sim_strategies::whatif::Position;
use sim_strategies::{AnyStrategy, Library};

use crate::players::{self, Player, Setup};
use crate::trainer::{Advice, Answer, Decision, Level, Levels, Live, Msg, Notify, Pricing, Record, Request};

/// What you want to see and train. Changes apply at once.
pub struct Training {
    pub level: Level,
    /// Show the advice before you choose.
    pub hints: bool,
    /// Of all three levels, not only yours.
    pub all_levels: bool,
    /// Your level answers for you.
    pub auto: bool,
    /// Add the endgame chart to the levels.
    pub chart: bool,
    pub show_count: bool,
    pub speed: f32,
}

impl Training {
    pub fn new() -> Self {
        Training { level: Level::Intermediate, hints: true, all_levels: false, auto: false, chart: false, show_count: false, speed: 1.0 }
    }

    /// The levels whose advice is shown.
    pub fn shown(&self) -> impl Iterator<Item = Level> {
        let (all, level) = (self.all_levels, self.level);
        Level::ALL.into_iter().filter(move |&l| all || l == level)
    }
}

/// A card in front of a player. The id stays with the card, so that it can move.
#[derive(Clone, Copy, Debug)]
pub struct Held {
    pub id: u64,
    pub card: Card,
    /// The card that busted the player.
    pub dup: bool,
}

/// The table just after an event.
#[derive(Clone)]
pub struct Frame {
    pub event: Event,
    pub st: State,
    /// The cards in front of each player, in the order drawn.
    pub hands: Vec<Vec<Held>>,
}

impl Frame {
    /// (banked before this round, points this round) of seat `i`. At the end of a round the
    /// points have just been banked, but the cards are still there.
    pub fn split(&self, i: usize) -> (u32, u32) {
        let p = &self.st.players[i];
        let front = p.round_score();
        match self.event {
            Event::RoundEnd | Event::GameEnd => (p.total - front, front),
            _ => (p.total, front),
        }
    }
}

/// A decision you have not made yet.
pub struct Pending {
    pub req: Request,
    pub advice: [Advice; 3],
    pub pricing: Pricing,
}

pub struct Game {
    pub cfg: Config,
    pub seed: u32,
    pub number: u64,
    /// Who plays this game.
    pub seats: Vec<Player>,
    /// Your seat, if you play.
    pub you: Option<usize>,
    pub levels: Levels,
    /// The levels have the endgame chart.
    chart: bool,
    /// How each seat plays on in the simulations of your decisions.
    play_on: Vec<AnyStrategy>,
    notify: Notify,
    live: Live,
    pub frames: Vec<Frame>,
    next_id: u64,
    /// The frame on show.
    pub at: usize,
    /// Moving on by itself; otherwise it waits for a step.
    pub playing: bool,
    /// Seconds the frame has been on show.
    timer: f32,
    /// The view jumped, so the cards go to their places at once.
    pub jump: bool,
    pending: Option<Pending>,
    auto_wait: f32,
    pub history: Vec<Record>,
    /// The frame each decision was made at.
    pub marks: Vec<usize>,
    /// Simulations still running for decisions already made (indices into the history).
    running: Vec<(usize, Pricing)>,
    over: Option<Outcome>,
}

impl Game {
    /// Start game `number` of `setup`, or `None` while the library it needs is not loaded.
    pub fn start(setup: &Setup, number: u64, t: &Training, lib: Option<&Library>, ctx: &egui::Context) -> Option<Game> {
        let seats = setup.table().to_vec();
        let n = seats.len();
        let you = seats.iter().position(|&p| p == Player::You);
        let levels = Levels::new(n, t.chart);
        let all = players::strategies(&seats, t.level, &levels, lib)?;
        let play_on = players::play_on(&seats, lib)?;
        let ctx = ctx.clone();
        let notify: Notify = Arc::new(move || ctx.request_repaint());
        let cfg = Config::new(n);
        Some(Game {
            cfg,
            seed: setup.seed,
            number,
            you,
            levels,
            chart: t.chart,
            play_on,
            live: Live::start(cfg, setup.seed, number, you, all, notify.clone()),
            notify,
            seats,
            frames: Vec::new(),
            next_id: 0,
            at: 0,
            playing: true,
            timer: 0.0,
            jump: true,
            pending: None,
            auto_wait: 0.0,
            history: Vec::new(),
            marks: Vec::new(),
            running: Vec::new(),
            over: None,
        })
    }

    /// The seat in the large box: yours, or the first one if you only watch.
    pub fn main_seat(&self) -> usize {
        self.you.unwrap_or(0)
    }

    /// Take the endgame chart into the levels or out of them; past advice stays as it was.
    pub fn set_chart(&mut self, chart: bool) {
        if self.chart == chart {
            return;
        }
        self.chart = chart;
        self.levels = Levels::new(self.cfg.n(), chart);
        if let Some(p) = &mut self.pending {
            p.advice = self.levels.advise_all(&p.req);
        }
    }

    fn push(&mut self, event: Event, st: State) {
        let mut hands = self.frames.last().map_or_else(|| vec![Vec::new(); st.cfg.n()], |f| f.hands.clone());
        deal(&mut hands, &event, &mut self.next_id);
        self.frames.push(Frame { event, st, hands });
    }

    /// Take in what the game has sent and move on by `dt` seconds. True while there is more
    /// to show.
    pub fn update(&mut self, dt: f32, t: &Training) -> bool {
        while let Ok(m) = self.live.rx.try_recv() {
            match m {
                Msg::Event(e, st) => self.push(e, *st),
                Msg::Ask(req, made) => {
                    let position = Position {
                        cfg: self.cfg,
                        seed: self.seed,
                        game: self.number,
                        made,
                        seat: req.seat,
                        options: req.decision.options().into_iter().map(Answer::code).collect(),
                        players: self.play_on.clone(),
                    };
                    let pricing = Pricing::start(position, self.notify.clone());
                    self.pending = Some(Pending { advice: self.levels.advise_all(&req), req: *req, pricing });
                    self.auto_wait = 0.0;
                }
                Msg::Over(o) => self.over = Some(o),
            }
        }
        let history = &mut self.history;
        self.running.retain(|(i, p)| {
            (history[*i].values, history[*i].priced) = p.values();
            !history[*i].priced
        });
        if self.frames.is_empty() || !self.playing {
            return self.playing;
        }
        let dt = dt.min(0.1) * t.speed;
        self.timer += dt;
        while self.at + 1 < self.frames.len() && self.timer >= seconds(&self.frames[self.at].event) {
            self.timer -= seconds(&self.frames[self.at].event);
            self.at += 1;
        }
        if t.auto && self.ready() {
            self.auto_wait += dt;
            // Enough simulations to judge the choice; the rest are left out to spare the machine.
            let known = self.pending.as_ref().is_some_and(|p| {
                let (values, done) = p.pricing.values();
                done || values.rollouts >= 4000
            });
            if known && self.auto_wait > 0.4 {
                let a = self.pending.as_ref().expect("a decision").advice[t.level.index()].answer;
                self.answer(a);
                for (i, _) in self.running.drain(..) {
                    self.history[i].priced = true;
                }
            }
        }
        !self.ready() || (t.auto && self.over.is_none())
    }

    /// Everything sent so far has been shown.
    fn ready(&self) -> bool {
        self.latest() && (!self.playing || self.frames.last().is_some_and(|f| self.timer >= seconds(&f.event)))
    }

    /// The last frame there is so far is on show.
    pub fn latest(&self) -> bool {
        self.at + 1 >= self.frames.len()
    }

    pub fn view(&self) -> Option<&Frame> {
        self.frames.get(self.at)
    }

    /// Show frame `i` and wait there.
    pub fn go(&mut self, i: usize) {
        self.at = i.min(self.frames.len().saturating_sub(1));
        self.playing = false;
        self.jump = true;
        self.timer = 0.0;
    }

    /// Show everything there is, and go on from there.
    pub fn go_latest(&mut self) {
        self.go(usize::MAX);
        self.playing = true;
    }

    /// Show the end of this round, or of the next one if it is on show already.
    pub fn go_round_end(&mut self) {
        let ends = |f: &Frame| f.event == Event::RoundEnd;
        match self.frames.iter().skip(self.at + 1).position(ends) {
            Some(k) => self.go(self.at + 1 + k),
            None => self.go_latest(),
        }
    }

    /// The decision you made at the frame on show, if you are looking back at it.
    pub fn looking_at(&self) -> Option<usize> {
        self.marks.iter().position(|&m| m == self.at).filter(|_| !self.playing)
    }

    /// The decision waiting for you, once the table has caught up.
    pub fn ask(&self) -> Option<&Pending> {
        self.pending.as_ref().filter(|_| self.ready())
    }

    /// Seat `i` can be chosen for the action card now.
    pub fn can_target(&self, i: usize) -> bool {
        matches!(self.ask().map(|p| p.req.decision), Some(Decision::Target { candidates, .. }) if candidates >> i & 1 == 1)
    }

    /// The result, once it has been shown.
    pub fn over(&self) -> Option<Outcome> {
        self.over.filter(|_| self.ready())
    }

    pub fn answer(&mut self, a: Answer) {
        let Some(Pending { req, advice, pricing }) = self.pending.take() else { return };
        let (values, priced) = pricing.values();
        let i = self.history.len();
        self.history.push(Record { req, chosen: a, advice, values, priced });
        self.marks.push(self.at);
        if !priced {
            self.running.push((i, pricing));
        }
        self.playing = true;
        self.live.answer(a);
    }
}

/// Change the cards in front of the players as `event` does. A busted or frozen player's
/// cards stay until the next round.
fn deal(hands: &mut [Vec<Held>], event: &Event, next_id: &mut u64) {
    let take = |h: &mut Vec<Held>, card: Card| h.iter().rposition(|c| c.card == card).map(|i| h.remove(i));
    match *event {
        Event::RoundStart => hands.iter_mut().for_each(Vec::clear),
        Event::Draw { seat, card } => {
            hands[seat as usize].push(Held { id: *next_id, card, dup: false });
            *next_id += 1;
        }
        Event::Bust { seat, .. } => {
            if let Some(c) = hands[seat as usize].last_mut() {
                c.dup = true;
            }
        }
        Event::SecondChanceUsed { seat, card } => {
            take(&mut hands[seat as usize], card);
            take(&mut hands[seat as usize], SECOND_CHANCE);
        }
        Event::SecondChanceGiven { from, to } => {
            if let Some(c) = take(&mut hands[from as usize], SECOND_CHANCE) {
                hands[to as usize].push(c);
            }
        }
        Event::SecondChanceDiscarded { seat } => drop(take(&mut hands[seat as usize], SECOND_CHANCE)),
        Event::Action { from, to, card } => {
            if let Some(c) = take(&mut hands[from as usize], card) {
                hands[to as usize].push(c);
            }
        }
        Event::ActionDiscarded { seat, card } => drop(take(&mut hands[seat as usize], card)),
        _ => {}
    }
}

/// How long an event stays on show at normal speed.
fn seconds(e: &Event) -> f32 {
    match e {
        Event::RoundStart | Event::Stay { .. } | Event::Deferred { .. } => 0.5,
        Event::Hit { .. } => 0.15,
        Event::Draw { .. } => 0.6,
        Event::Placed { .. } => 0.1,
        Event::Bust { .. } | Event::Action { .. } | Event::SecondChanceUsed { .. } => 1.1,
        Event::SevenCards { .. } => 1.6,
        Event::RoundEnd => 2.2,
        Event::GameEnd => 0.0,
        _ => 0.9,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::cards::{MAX_NUMBER, X2, plus_value};
    use sim_engine::{Observer, Status, play_game};

    /// Follows the cards in front of the players and compares them with the table.
    #[derive(Default)]
    struct Check {
        hands: Vec<Vec<Held>>,
        next_id: u64,
        seen: usize,
    }

    impl Observer for Check {
        fn on(&mut self, st: &State, e: Event) {
            self.hands.resize(st.cfg.n(), Vec::new());
            deal(&mut self.hands, &e, &mut self.next_id);
            // Between a draw and what becomes of the card, the table lags behind.
            if !matches!(e, Event::Hit { .. } | Event::Stay { .. } | Event::RoundEnd) {
                return;
            }
            self.seen += 1;
            for (h, p) in self.hands.iter().zip(st.seats()) {
                let kept = || h.iter().filter(|c| !c.dup).map(|c| c.card);
                let numbers = kept().filter(|&c| c <= MAX_NUMBER).fold(0, |m, c| m | 1u16 << c);
                let bonus: u32 = kept().filter(|&c| c > MAX_NUMBER && c < X2).map(|c| plus_value(c) as u32).sum();
                assert_eq!(numbers, p.numbers, "{e:?}");
                assert_eq!(bonus, p.bonus as u32, "{e:?}");
                assert_eq!(h.iter().any(|c| c.dup), p.status == Status::Busted, "{e:?}");
                if p.is_active() {
                    assert_eq!(kept().any(|c| c == SECOND_CHANCE), p.second_chance, "{e:?}");
                }
            }
        }
    }

    #[test]
    fn the_cards_on_show_are_the_cards_on_the_table() {
        for n in [2, 4, 8] {
            let mut setup = Setup::new();
            setup.set_players(n);
            setup.set_others(Player::StayAt { at: 30, ends: true });
            let mut all = players::strategies(setup.table(), Level::Advanced, &Levels::new(n, false), None).unwrap();
            let mut check = Check::default();
            for g in 0..100 {
                play_game(Config::new(n), 11, g, &mut all, &mut check);
            }
            assert!(check.seen > 1000, "{}", check.seen);
        }
    }

    /// Run until `stop`, as the window does, failing after a while.
    fn run(g: &mut Game, t: &Training, stop: impl Fn(&Game) -> bool) {
        let start = std::time::Instant::now();
        while !stop(g) {
            assert!(start.elapsed().as_secs() < 60, "the game stalled");
            g.update(0.1, t);
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
    }

    #[test]
    fn you_can_look_back_and_go_on() {
        let ctx = egui::Context::default();
        let t = Training { speed: 50.0, ..Training::new() };
        let mut g = Game::start(&Setup::new(), 1, &t, None, &ctx).expect("needs no library");
        assert_eq!(g.you, Some(0));
        run(&mut g, &t, |g| g.ask().is_some());
        let at = g.at;
        g.go(0);
        assert!(g.ask().is_none() && !g.latest());
        g.update(0.1, &t);
        assert_eq!(g.at, 0, "it waits");
        // Stepping to the end brings the decision back.
        (1..=at).for_each(|i| g.go(i));
        assert!(g.ask().is_some());
        g.answer(Answer::Stay);
        assert_eq!((g.history.len(), g.marks[0], g.looking_at()), (1, at, None));
        run(&mut g, &t, |g| g.ask().is_some() || g.over().is_some());
        assert!(g.at > at);
        g.go(at);
        assert_eq!(g.looking_at(), Some(0));
    }

    #[test]
    fn your_level_can_play_for_you() {
        let ctx = egui::Context::default();
        let t = Training { speed: 200.0, auto: true, ..Training::new() };
        let mut g = Game::start(&Setup::new(), 2, &t, None, &ctx).expect("needs no library");
        run(&mut g, &t, |g| g.over().is_some());
        assert!(g.history.len() > 3 && g.history.iter().all(|r| r.agrees(t.level)));
    }

    #[test]
    fn a_table_without_you_plays_by_itself() {
        let ctx = egui::Context::default();
        let t = Training { speed: 200.0, ..Training::new() };
        let mut s = Setup::new();
        s.seat(0, Player::LookAhead);
        let mut g = Game::start(&s, 3, &t, None, &ctx).expect("needs no library");
        assert_eq!(g.you, None);
        run(&mut g, &t, |g| g.over().is_some());
        g.go(0);
        g.go_round_end();
        assert!(g.view().is_some_and(|f| f.event == Event::RoundEnd && f.st.round == 1) && !g.playing);
        // A game that needs the library waits for it.
        s.seat(1, players::SMART);
        assert!(Game::start(&s, 4, &t, None, &ctx).is_none());
    }
}
