//! The rules engine.
//!
//! Written in a GPU-friendly style (fixed-size arrays, no allocation, no recursion:
//! Flip Three chains use an explicit stack) so that `crates/gpu/src/sim.wgsl` can
//! mirror it line for line. Any change to the order of RNG calls here must be made
//! in the kernel too; the GPU parity test catches mismatches.

use crate::cards::*;
use crate::rng::Rng;
use crate::strategy::Strategy;

/// Most seats a game can have. One deck serves up to [`PLAYERS_PER_DECK`] players.
pub const MAX_PLAYERS: usize = 36;
pub const PLAYERS_PER_DECK: usize = 18;
/// Flip Three chains nest at most once per Flip Three card (3 per deck).
pub const MAX_STACK: usize = 8;
/// Safety cap on the cards one round may take from the draw pile, per deck. The rules
/// allow an endless round: when the draw pile and discard pile are down to a Second Chance
/// and a duplicate, a player who always hits while holding a Second Chance draws them
/// alternately for ever (using the Second Chance sends both back to the discard pile).
/// A real round takes at most about one deck, so the cap never matters in normal play;
/// when reached, the round ends at once as if the cards had run out.
pub const ROUND_DRAW_CAP_PER_DECK: u32 = 4 * CARDS_PER_DECK;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum Status {
    #[default]
    Active = 0,
    Stayed = 1,
    Frozen = 2,
    Busted = 3,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Player {
    /// Bit `n` set = holds number card `n`.
    pub numbers: u16,
    /// Modifier types held: bit i = card `PLUS_FIRST + i` (+2 .. +10, then x2 as bit 5).
    pub mods: u8,
    /// Sum of "+N" modifiers held.
    pub bonus: u8,
    /// x2 cards held (only more than one with several decks; each one doubles).
    pub doubles: u8,
    pub second_chance: bool,
    pub status: Status,
    /// Cards in front of the player (Stay is only legal with at least one).
    pub front: u8,
    /// Game score banked so far.
    pub total: u32,
}

impl Player {
    #[inline]
    pub fn is_active(&self) -> bool {
        self.status == Status::Active
    }

    #[inline]
    pub fn number_count(&self) -> u32 {
        self.numbers.count_ones()
    }

    #[inline]
    pub fn number_sum(&self) -> u32 {
        let mut m = self.numbers as u32;
        let mut s = 0;
        while m != 0 {
            s += m.trailing_zeros();
            m &= m - 1;
        }
        s
    }

    /// Points this round: numbers (doubled per x2), then +N modifiers, then the
    /// seven-card bonus. Busted players score nothing.
    #[inline]
    pub fn round_score(&self) -> u32 {
        if self.status == Status::Busted {
            return 0;
        }
        let mut s = (self.number_sum() << self.doubles) + self.bonus as u32;
        if self.number_count() == 7 {
            s += SEVEN_BONUS;
        }
        s
    }

    fn reset_round(&mut self) {
        *self = Player { total: self.total, ..Player::default() };
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    pub players: u8,
    pub decks: u8,
    /// Score that ends the game (200 in the standard rules).
    pub target: u32,
    /// Safety cap so pathological strategies (e.g. always stay at 0) still finish.
    pub max_rounds: u32,
    /// Other readings of ambiguous rules, for measuring how much each reading matters
    /// (bits from [`variant`]; 0 = the standard reading). CPU only.
    pub rules: u8,
}

/// Alternative readings of rules the rulebook leaves open (see `tools/reference/`). Each
/// bit replaces this engine's reading with another that a careful reader might choose.
pub mod variant {
    /// A tie for the most points at the end is broken by playing more rounds (instead of
    /// all tied players winning).
    pub const TIE_REPLAY: u8 = 1;
    /// The deal skips a player who already has cards (from a Flip Three earlier in the
    /// deal) instead of dealing them a card too.
    pub const DEAL_SKIPS_PLAYERS_WITH_CARDS: u8 = 2;
    /// Cards discarded during a round (a used Second Chance and its duplicate, a Second
    /// Chance nobody can take) wait until the end of the round, so a reshuffle in the same
    /// round cannot bring them back.
    pub const DISCARDS_WAIT_FOR_ROUND_END: u8 = 4;
    /// A bust during a nested Flip Three does not cancel the remaining deferred action
    /// cards of the outer one (only a bust during the outer one's own three cards does).
    pub const NESTED_BUST_KEEPS_DEFERRED: u8 = 8;
    /// Each player takes their whole turn (hitting until they stay or are out) before
    /// the next player starts, instead of one card per turn around the table.
    pub const WHOLE_TURNS: u8 = 16;
    /// A duplicate cancelled by a Second Chance during a Flip Three does not count as one
    /// of the three cards.
    pub const CANCELLED_DUPLICATE_NOT_COUNTED: u8 = 32;
    /// Not a reading: the three Freeze cards are left out of the deck, as in some studies
    /// by others (`sim others --part claims`).
    pub const NO_FREEZE: u8 = 64;
    pub const ALL: [(u8, &str); 6] = [
        (TIE_REPLAY, "ties broken by playing on"),
        (DEAL_SKIPS_PLAYERS_WITH_CARDS, "deal skips players who already have cards"),
        (DISCARDS_WAIT_FOR_ROUND_END, "mid-round discards wait for the end of the round"),
        (NESTED_BUST_KEEPS_DEFERRED, "a bust in a nested Flip Three keeps deferred cards"),
        (WHOLE_TURNS, "whole turns, one player at a time"),
        (CANCELLED_DUPLICATE_NOT_COUNTED, "a cancelled duplicate is not one of the three"),
    ];
}

impl Config {
    /// Standard game: target 200, one deck per 18 players.
    pub fn new(players: usize) -> Self {
        assert!((1..=MAX_PLAYERS).contains(&players), "players must be 1..={MAX_PLAYERS}");
        Config {
            players: players as u8,
            decks: players.div_ceil(PLAYERS_PER_DECK) as u8,
            target: 200,
            max_rounds: 1000,
            rules: 0,
        }
    }

    #[inline]
    pub fn n(&self) -> usize {
        self.players as usize
    }
}

/// Everything a strategy may look at. All cards are face up, so the deck and discard
/// compositions are public knowledge (only their order is hidden).
#[derive(Clone, Debug)]
pub struct State {
    pub cfg: Config,
    pub players: [Player; MAX_PLAYERS],
    /// Remaining draw pile, as counts per card type.
    pub deck: [u8; NUM_TYPES],
    pub deck_len: u32,
    /// Discard pile (reshuffled into the deck when it runs out).
    pub discard: [u8; NUM_TYPES],
    pub discard_len: u32,
    /// Cards in front of players this round (discarded at round end).
    pub table: [u8; NUM_TYPES],
    pub dealer: u8,
    pub round: u32,
    pub round_over: bool,
    pub active: u32,
    /// Cards taken from the draw pile this round (see [`ROUND_DRAW_CAP_PER_DECK`]).
    pub round_draws: u32,
}

impl State {
    pub fn new(cfg: Config) -> Self {
        let mut deck = full_deck(cfg.decks);
        if cfg.rules & variant::NO_FREEZE != 0 {
            deck[FREEZE as usize] = 0;
        }
        State {
            cfg,
            players: [Player::default(); MAX_PLAYERS],
            deck,
            deck_len: deck.iter().map(|&c| c as u32).sum(),
            discard: [0; NUM_TYPES],
            discard_len: 0,
            table: [0; NUM_TYPES],
            dealer: 0,
            round: 0,
            round_over: false,
            active: 0,
            round_draws: 0,
        }
    }

    pub fn seats(&self) -> &[Player] {
        &self.players[..self.cfg.n()]
    }

    /// Seats that are still in the round (targets for Freeze / Flip Three).
    #[inline]
    pub fn active_mask(&self) -> u64 {
        let mut m = 0u64;
        for (i, p) in self.seats().iter().enumerate() {
            if p.is_active() {
                m |= 1 << i;
            }
        }
        m
    }

    /// Seats that can receive a spare Second Chance from `seat`.
    #[inline]
    pub fn gift_mask(&self, seat: usize) -> u64 {
        let mut m = 0u64;
        for (i, p) in self.seats().iter().enumerate() {
            if i != seat && p.is_active() && !p.second_chance {
                m |= 1 << i;
            }
        }
        m
    }

    /// Banked total plus the points in front of `seat` this round (0 if busted).
    #[inline]
    pub fn projected(&self, seat: usize) -> u32 {
        let p = &self.players[seat];
        p.total + p.round_score()
    }

    /// Start a round: clear every hand (keeping totals); everyone is in.
    pub fn start_round(&mut self) {
        let n = self.cfg.n();
        self.round += 1;
        self.round_over = false;
        self.active = n as u32;
        self.round_draws = 0;
        for p in &mut self.players[..n] {
            p.reset_round();
        }
    }

    /// Total cards in deck + discard + table (equals all cards between draws).
    pub fn cards_accounted(&self) -> u32 {
        let table: u32 = self.table.iter().map(|&c| c as u32).sum();
        self.deck_len + self.discard_len + table
    }
}

/// Things that happen, for observers (GUI, stats). Each is emitted after its effect
/// on the state, so a snapshot taken in [`Observer::on`] shows the result.
/// A no-op observer costs nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    RoundStart,
    /// `seat` chose (or was forced) to take a card on their turn.
    Hit { seat: u8 },
    /// `seat` reveals `card` (from the deal, a Hit, or a Flip Three).
    Draw { seat: u8, card: Card },
    /// A number, modifier or Second Chance is now in front of `seat`.
    Placed { seat: u8, card: Card },
    Stay { seat: u8 },
    Bust { seat: u8, card: Card },
    SecondChanceUsed { seat: u8, card: Card },
    SecondChanceGiven { from: u8, to: u8 },
    SecondChanceDiscarded { seat: u8 },
    /// Freeze or Flip Three played by `from` on `to`.
    Action { from: u8, to: u8, card: Card },
    /// Action card with no legal target.
    ActionDiscarded { seat: u8, card: Card },
    /// Action card revealed during a Flip Three, resolved after the three cards.
    Deferred { seat: u8, card: Card },
    SevenCards { seat: u8 },
    Reshuffle,
    /// Deck and discard both empty: the round ends early (rare, many players).
    OutOfCards,
    RoundEnd,
    GameEnd,
}

pub trait Observer {
    #[inline(always)]
    fn on(&mut self, _state: &State, _event: Event) {}
}

/// The no-op observer.
impl Observer for () {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub rounds: u32,
    /// Stopped by `max_rounds` rather than by reaching the target.
    pub capped: bool,
    pub best: u32,
    /// Seats with the highest score (more than one bit = tie).
    pub winners: u64,
}

/// A Flip Three in progress: whose, how many cards are left to take, and the action
/// cards revealed meanwhile (played afterwards, from `next` on).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Frame {
    pub target: u8,
    pub left: u8,
    pub n_deferred: u8,
    pub next: u8,
    pub deferred: [Card; 3],
    /// The target busted while taking this Flip Three's own cards (used only with
    /// [`variant::NESTED_BUST_KEEPS_DEFERRED`]).
    pub bust: bool,
}

/// Where a step for exact search stopped (see [`Game::step`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// This seat chooses Hit or Stay next.
    Choice(usize),
    /// Paused inside a Flip Three, before its next draw (see [`DrawEnum::pause`]).
    Paused,
    /// The round is over (call [`Game::close_round`]).
    RoundOver,
}

/// Most draws one Hit/Stay step can take: the card itself plus three for every Flip
/// Three in two decks.
pub const MAX_STEP_DRAWS: usize = 32;

/// Draw enumeration for exact search (see [`crate::exact`]): draws take the `forced`
/// cards in order, then the first card type left in the pile; each draw is logged with
/// the pile it came from, so every possible sequence can be visited in turn.
#[derive(Clone)]
pub struct DrawEnum {
    pub forced: [Card; MAX_STEP_DRAWS],
    pub forced_len: usize,
    /// (card drawn, pile counts before the draw, pile size before the draw).
    pub log: [(Card, [u8; NUM_TYPES], u32); MAX_STEP_DRAWS],
    pub len: usize,
    /// Stop a Flip Three before any draw after the first, so that positions inside the
    /// chain can be merged.
    pub pause: bool,
}

impl Default for DrawEnum {
    fn default() -> Self {
        DrawEnum {
            forced: [0; MAX_STEP_DRAWS],
            forced_len: 0,
            log: [(0, [0; NUM_TYPES], 0); MAX_STEP_DRAWS],
            len: 0,
            pause: false,
        }
    }
}

pub struct Game<'a, S: Strategy, O: Observer> {
    pub st: State,
    pub rng: Rng,
    strats: &'a mut [S],
    obs: &'a mut O,
    stack: [Frame; MAX_STACK],
    sp: usize,
    /// Exact search only: enumerate draws instead of drawing at random.
    pub draws: Option<Box<DrawEnum>>,
    /// Tests only: cards to draw next (last element first), instead of random draws.
    #[cfg(test)]
    pub script: Vec<Card>,
}

impl<'a, S: Strategy, O: Observer> Game<'a, S, O> {
    pub fn new(cfg: Config, rng: Rng, strats: &'a mut [S], obs: &'a mut O) -> Self {
        assert!(strats.len() >= cfg.n(), "need one strategy per seat");
        Game {
            st: State::new(cfg),
            rng,
            strats,
            obs,
            stack: [Frame::default(); MAX_STACK],
            sp: 0,
            draws: None,
            #[cfg(test)]
            script: Vec::new(),
        }
    }

    #[inline(always)]
    fn emit(&mut self, e: Event) {
        self.obs.on(&self.st, e);
    }

    /// Play rounds until someone reaches the target. The first dealer is seat 0 and
    /// the deal passes left (to the next seat) each round.
    pub fn play(&mut self) -> Outcome {
        loop {
            self.play_round();
            if self.finish_round() {
                break;
            }
        }
        self.emit(Event::GameEnd);
        self.outcome()
    }

    /// A game resumed from `st`, a moment when `seat` is about to choose Hit or Stay
    /// (as passed to [`Strategy::hit`]), with `rng` for everything after.
    pub fn resume_from(st: State, rng: Rng, strats: &'a mut [S], obs: &'a mut O) -> Self {
        let mut g = Self::new(st.cfg, rng, strats, obs);
        g.st = st;
        g
    }

    /// Play on from the Hit/Stay choice of `seat` (taking `first` instead of asking its
    /// strategy, if given) to the end of the game. For rollouts from a live decision.
    pub fn play_from(&mut self, seat: usize, first: Option<bool>) -> Outcome {
        self.turns(seat, first);
        self.end_round();
        if !self.finish_round() {
            loop {
                self.play_round();
                if self.finish_round() {
                    break;
                }
            }
        }
        self.emit(Event::GameEnd);
        self.outcome()
    }

    /// One Hit/Stay choice for exact search: `seat` (active, stack empty) takes `hit`
    /// (forced when it has no cards), then play runs on to the next choice, the end of
    /// the round, or (with [`DrawEnum::pause`]) a pause inside a Flip Three.
    pub fn step(&mut self, seat: usize, hit: bool) -> Step {
        if hit || self.st.players[seat].front == 0 {
            self.emit(Event::Hit { seat: seat as u8 });
            self.give_card(seat);
        } else {
            self.st.players[seat].status = Status::Stayed;
            self.st.active -= 1;
            self.emit(Event::Stay { seat: seat as u8 });
        }
        self.after_step(seat)
    }

    /// Continue `seat`'s step from a pause (stack restored with [`Self::set_stack`]).
    pub fn resume_step(&mut self, seat: usize) -> Step {
        self.run_stack();
        self.after_step(seat)
    }

    fn after_step(&self, seat: usize) -> Step {
        if self.st.round_over || self.st.active == 0 {
            return Step::RoundOver;
        }
        if self.sp > 0 {
            return Step::Paused;
        }
        let n = self.st.cfg.n();
        if self.st.cfg.rules & variant::WHOLE_TURNS != 0 && self.st.players[seat].is_active() {
            return Step::Choice(seat);
        }
        (1..=n).map(|i| (seat + i) % n).find(|&s| self.st.players[s].is_active()).map_or(Step::RoundOver, Step::Choice)
    }

    /// Flip Threes in progress (innermost last).
    pub fn stack(&self) -> &[Frame] {
        &self.stack[..self.sp]
    }

    pub fn set_stack(&mut self, frames: &[Frame]) {
        self.stack[..frames.len()].copy_from_slice(frames);
        self.sp = frames.len();
    }

    /// Bank the round's scores and discard the cards (the end of [`Self::play_round`]).
    pub fn close_round(&mut self) {
        self.end_round();
    }

    /// After a round: `true` if the game is over, else pass the deal.
    fn finish_round(&mut self) -> bool {
        let best = self.st.seats().iter().map(|p| p.total).max().unwrap_or(0);
        let tied = self.st.seats().iter().filter(|p| p.total == best).count() > 1;
        let replay = tied && self.st.cfg.rules & variant::TIE_REPLAY != 0;
        if (best >= self.st.cfg.target && !replay) || self.st.round >= self.st.cfg.max_rounds {
            return true;
        }
        self.st.dealer = ((self.st.dealer as usize + 1) % self.st.cfg.n()) as u8;
        false
    }

    pub fn outcome(&self) -> Outcome {
        let best = self.st.seats().iter().map(|p| p.total).max().unwrap_or(0);
        let mut winners = 0u64;
        for (i, p) in self.st.seats().iter().enumerate() {
            if p.total == best {
                winners |= 1 << i;
            }
        }
        Outcome { rounds: self.st.round, capped: best < self.st.cfg.target, best, winners }
    }

    pub fn play_round(&mut self) {
        let n = self.st.cfg.n();
        self.st.start_round();
        self.emit(Event::RoundStart);

        let dealer = self.st.dealer as usize;
        // Deal one card to each player, starting left of the dealer.
        for i in 1..=n {
            if self.st.round_over {
                break;
            }
            let seat = (dealer + i) % n;
            let skip = self.st.cfg.rules & variant::DEAL_SKIPS_PLAYERS_WITH_CARDS != 0 && self.st.players[seat].front > 0;
            if self.st.players[seat].is_active() && !skip {
                self.give_card(seat);
            }
        }
        self.turns((dealer + 1) % n, None);
        self.end_round();
    }

    /// Hit or Stay, in turn from `seat`, until nobody is left or someone has seven
    /// numbers. `first`: the first active player's choice, if forced.
    fn turns(&mut self, mut seat: usize, mut first: Option<bool>) {
        let n = self.st.cfg.n();
        while !self.st.round_over && self.st.active > 0 {
            if self.st.players[seat].is_active() {
                let hit = match first.take() {
                    Some(h) => h || self.st.players[seat].front == 0,
                    None => self.st.players[seat].front == 0 || self.strats[seat].hit(&self.st, seat, &mut self.rng),
                };
                if hit {
                    self.emit(Event::Hit { seat: seat as u8 });
                    self.give_card(seat);
                } else {
                    self.st.players[seat].status = Status::Stayed;
                    self.st.active -= 1;
                    self.emit(Event::Stay { seat: seat as u8 });
                }
            }
            if self.st.cfg.rules & variant::WHOLE_TURNS == 0 || !self.st.players[seat].is_active() {
                seat = (seat + 1) % n;
            }
        }
    }

    fn end_round(&mut self) {
        let n = self.st.cfg.n();
        for p in &mut self.st.players[..n] {
            p.total += p.round_score();
        }
        // Cards still deferred in an aborted Flip Three were revealed: they sit on the table.
        while self.sp > 0 {
            let f = self.stack[self.sp - 1];
            for k in f.next..f.n_deferred {
                self.st.table[f.deferred[k as usize] as usize] += 1;
            }
            self.sp -= 1;
        }
        for t in 0..NUM_TYPES {
            self.st.discard[t] += self.st.table[t];
            self.st.discard_len += self.st.table[t] as u32;
            self.st.table[t] = 0;
        }
        debug_assert!(
            self.st.cfg.rules & variant::NO_FREEZE != 0 || self.st.cards_accounted() == self.st.cfg.decks as u32 * CARDS_PER_DECK
        );
        self.emit(Event::RoundEnd);
    }

    /// Draw one card: uniform over the remaining deck. Reshuffles the discard pile
    /// when the deck is empty. `None` if no cards exist anywhere, or the round has
    /// reached [`ROUND_DRAW_CAP_PER_DECK`].
    #[inline]
    fn draw(&mut self) -> Option<Card> {
        if self.st.round_draws >= ROUND_DRAW_CAP_PER_DECK * self.st.cfg.decks as u32 {
            return None;
        }
        self.st.round_draws += 1;
        if self.st.deck_len == 0 {
            if self.st.discard_len == 0 {
                return None;
            }
            self.st.deck = self.st.discard;
            self.st.deck_len = self.st.discard_len;
            self.st.discard = [0; NUM_TYPES];
            self.st.discard_len = 0;
            self.emit(Event::Reshuffle);
        }
        if let Some(e) = self.draws.as_deref_mut() {
            let i = e.len;
            let card = if i < e.forced_len {
                e.forced[i]
            } else {
                (0..NUM_TYPES).find(|&t| self.st.deck[t] > 0).expect("deck_len out of sync") as Card
            };
            e.log[i] = (card, self.st.deck, self.st.deck_len);
            e.len += 1;
            self.st.deck[card as usize] -= 1;
            self.st.deck_len -= 1;
            return Some(card);
        }
        #[cfg(test)]
        if let Some(card) = self.script.pop() {
            assert!(self.st.deck[card as usize] > 0, "scripted card not in deck");
            self.st.deck[card as usize] -= 1;
            self.st.deck_len -= 1;
            return Some(card);
        }
        let mut r = self.rng.below(self.st.deck_len);
        for t in 0..NUM_TYPES {
            let c = self.st.deck[t] as u32;
            if r < c {
                self.st.deck[t] -= 1;
                self.st.deck_len -= 1;
                return Some(t as Card);
            }
            r -= c;
        }
        unreachable!("deck_len out of sync with deck counts")
    }

    /// `seat` receives one card (deal or Hit) and everything it triggers is resolved.
    fn give_card(&mut self, seat: usize) {
        let Some(card) = self.draw() else {
            self.st.round_over = true;
            self.emit(Event::OutOfCards);
            return;
        };
        self.emit(Event::Draw { seat: seat as u8, card });
        if is_targeted_action(card) {
            self.play_action(seat, card);
            self.run_stack();
        } else {
            self.apply_card(seat, card);
        }
    }

    /// Ask a strategy for a target unless the choice is forced.
    #[inline]
    fn choose(&mut self, seat: usize, card: Card, candidates: u64) -> usize {
        if candidates.count_ones() == 1 {
            return candidates.trailing_zeros() as usize;
        }
        let t = self.strats[seat].target(&self.st, seat, card, candidates, &mut self.rng);
        if t < 64 && candidates >> t & 1 == 1 { t } else { candidates.trailing_zeros() as usize }
    }

    /// `from` plays Freeze or Flip Three on an active player (possibly themself).
    fn play_action(&mut self, from: usize, card: Card) {
        let candidates = self.st.active_mask();
        if candidates == 0 {
            self.st.discard[card as usize] += 1;
            self.st.discard_len += 1;
            self.emit(Event::ActionDiscarded { seat: from as u8, card });
            return;
        }
        let to = self.choose(from, card, candidates);
        self.st.table[card as usize] += 1;
        self.st.players[to].front += 1;
        if card == FREEZE {
            self.st.players[to].status = Status::Frozen;
            self.st.active -= 1;
        } else {
            self.stack[self.sp] = Frame { target: to as u8, left: 3, ..Frame::default() };
            self.sp += 1;
        }
        self.emit(Event::Action { from: from as u8, to: to as u8, card });
    }

    /// Resolve pending Flip Threes. A target takes up to three cards (stopping on a
    /// bust or seven numbers); Freeze / Flip Three revealed meanwhile are played after
    /// the three cards, by the target, unless the target busted.
    fn run_stack(&mut self) {
        while self.sp > 0 {
            if self.st.round_over {
                return; // end_round puts leftover deferred cards on the table
            }
            let top = self.sp - 1;
            let t = self.stack[top].target as usize;
            if self.stack[top].left > 0 && self.st.players[t].is_active() {
                if let Some(e) = &self.draws
                    && e.pause
                    && e.len > 0
                {
                    return;
                }
                self.stack[top].left -= 1;
                let Some(card) = self.draw() else {
                    self.st.round_over = true;
                    self.emit(Event::OutOfCards);
                    continue;
                };
                self.emit(Event::Draw { seat: t as u8, card });
                if is_targeted_action(card) {
                    let f = &mut self.stack[top];
                    f.deferred[f.n_deferred as usize] = card;
                    f.n_deferred += 1;
                    self.emit(Event::Deferred { seat: t as u8, card });
                } else {
                    let p = &self.st.players[t];
                    let cancelled = is_number(card) && p.numbers >> card & 1 == 1 && p.second_chance;
                    self.apply_card(t, card);
                    if cancelled && self.st.cfg.rules & variant::CANCELLED_DUPLICATE_NOT_COUNTED != 0 {
                        self.stack[top].left += 1;
                    }
                    if self.st.players[t].status == Status::Busted {
                        self.stack[top].bust = true;
                    }
                }
                continue;
            }
            let f = self.stack[top];
            let busted = if self.st.cfg.rules & variant::NESTED_BUST_KEEPS_DEFERRED != 0 {
                f.bust
            } else {
                self.st.players[t].status == Status::Busted
            };
            if busted || f.next == f.n_deferred {
                for k in f.next..f.n_deferred {
                    self.st.table[f.deferred[k as usize] as usize] += 1;
                }
                self.sp -= 1;
                continue;
            }
            let card = f.deferred[f.next as usize];
            self.stack[top].next += 1;
            self.play_action(t, card);
        }
    }

    /// A number, modifier or Second Chance lands in front of `seat`.
    #[inline]
    fn apply_card(&mut self, seat: usize, card: Card) {
        let c = card as usize;
        if is_number(card) {
            let bit = 1u16 << card;
            let p = &mut self.st.players[seat];
            if p.numbers & bit != 0 {
                if p.second_chance {
                    p.second_chance = false;
                    p.front -= 1;
                    if self.st.cfg.rules & variant::DISCARDS_WAIT_FOR_ROUND_END != 0 {
                        self.st.table[c] += 1;
                    } else {
                        self.st.table[SECOND_CHANCE as usize] -= 1;
                        self.st.discard[SECOND_CHANCE as usize] += 1;
                        self.st.discard[c] += 1;
                        self.st.discard_len += 2;
                    }
                    self.emit(Event::SecondChanceUsed { seat: seat as u8, card });
                } else {
                    p.status = Status::Busted;
                    self.st.active -= 1;
                    self.st.table[c] += 1;
                    self.emit(Event::Bust { seat: seat as u8, card });
                }
            } else {
                p.numbers |= bit;
                p.front += 1;
                self.st.table[c] += 1;
                let seven = p.numbers.count_ones() == 7;
                self.emit(Event::Placed { seat: seat as u8, card });
                if seven {
                    self.st.round_over = true;
                    self.emit(Event::SevenCards { seat: seat as u8 });
                }
            }
        } else if card == SECOND_CHANCE {
            if !self.st.players[seat].second_chance {
                let p = &mut self.st.players[seat];
                p.second_chance = true;
                p.front += 1;
                self.st.table[c] += 1;
                self.emit(Event::Placed { seat: seat as u8, card });
            } else {
                let candidates = self.st.gift_mask(seat);
                if candidates == 0 {
                    if self.st.cfg.rules & variant::DISCARDS_WAIT_FOR_ROUND_END != 0 {
                        self.st.table[c] += 1;
                    } else {
                        self.st.discard[c] += 1;
                        self.st.discard_len += 1;
                    }
                    self.emit(Event::SecondChanceDiscarded { seat: seat as u8 });
                } else {
                    let to = self.choose(seat, card, candidates);
                    let p = &mut self.st.players[to];
                    p.second_chance = true;
                    p.front += 1;
                    self.st.table[c] += 1;
                    self.emit(Event::SecondChanceGiven { from: seat as u8, to: to as u8 });
                }
            }
        } else {
            let p = &mut self.st.players[seat];
            p.mods |= 1 << (card - PLUS_FIRST);
            if card == X2 {
                p.doubles += 1;
            } else {
                p.bonus += plus_value(card);
            }
            p.front += 1;
            self.st.table[c] += 1;
            self.emit(Event::Placed { seat: seat as u8, card });
        }
    }
}

/// Play one complete game.
pub fn play_game<S: Strategy, O: Observer>(cfg: Config, seed: u32, game: u64, strats: &mut [S], obs: &mut O) -> Outcome {
    Game::new(cfg, Rng::for_game(seed, game), strats, obs).play()
}
