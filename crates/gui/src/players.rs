//! Who can sit in a seat: the person, or any of the strategies that the paper compares.

use std::mem::discriminant;
use std::sync::{Arc, LazyLock};

use sim_engine::{DecisionTable, ParamStrategy, StrategySpec, Targeting};
use sim_solver::{Hand, lookahead_hit};
use sim_strategies::counting::{CountCard, Memory, ScoreRule};
use sim_strategies::intuitive::Intuitive;
use sim_strategies::{AnyStrategy, Choice, Library, levels, published};

use crate::trainer::{Level, Levels};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Player {
    You,
    /// A level of the strategy card.
    Card(Level),
    /// The intermediate level with the endgame chart.
    Chart,
    /// The advanced level, counting the 8s and 9s too, with the endgame chart.
    Plus,
    /// The intermediate level with a count of every card.
    FullCount,
    /// Goes by feel: an index into [`FEEL`].
    Feel(usize),
    /// Hits with this chance.
    Random(f32),
    /// Stays once the numbers add up to this; with the rules for the end of the game or not.
    StayAt { at: u8, ends: bool },
    /// Stay points by number of cards, for the most points a round; with the rules for the
    /// end of the game or not.
    Points { ends: bool },
    LookAhead,
    /// From the strategy library, which is loaded or built first.
    Built(Choice),
    /// The smart solver without playing out the end of the game.
    Quick,
    /// A strategy of another author: an index into `published::all`.
    Published(usize),
}

const FEEL: [(&str, Intuitive, &str); 4] = [
    ("Cautious", Intuitive::CAUTIOUS, "Goes by feel. Losing a point feels twice as bad as winning one feels good."),
    ("By feel", Intuitive::TYPICAL, "Goes by feel. Losing a point feels one and a half times as bad as winning one feels good."),
    ("Even-handed", Intuitive::EVEN, "Goes by feel. Losses and gains feel the same."),
    ("Daring", Intuitive::DARING, "Goes by feel, and would rather score big now and then than little and often."),
];

/// The names don't depend on the number of players.
static PUBLISHED: LazyLock<Vec<String>> = LazyLock::new(|| published::all(4).into_iter().map(|e| e.name).collect());

static LOOK_AHEAD: LazyLock<Arc<DecisionTable>> = LazyLock::new(|| {
    Arc::new(DecisionTable::from_fn(|key| {
        lookahead_hit(&Hand { numbers: (key & 0x1fff) as u16, mods: (key >> 13 & 0x3f) as u8, second_chance: key >> 19 & 1 == 1 })
    }))
});

pub const SMART: Player = Player::Built(Choice::Smart);

/// Everything that can be chosen, under headings.
pub static MENU: LazyLock<Vec<(&str, Vec<Player>)>> = LazyLock::new(|| {
    use Player::*;
    vec![
        ("", vec![You]),
        ("Strategy card", vec![Card(Level::Simple), Card(Level::Intermediate), Card(Level::Advanced), Chart, Plus, FullCount]),
        ("By feel", (0..FEEL.len()).map(Feel).collect()),
        ("Adjustable", vec![StayAt { at: 25, ends: true }, StayAt { at: 25, ends: false }, Random(0.5)]),
        ("For the most points a round", vec![Built(Choice::Optimal), Points { ends: false }, Points { ends: true }, LookAhead]),
        ("Strongest", vec![Built(Choice::WinAware), Built(Choice::Counting), Built(Choice::Tuned), Quick, SMART]),
        ("Published by others", (0..PUBLISHED.len()).map(Published).collect()),
    ]
});

impl Player {
    /// The name in the menu, without the number to adjust.
    pub fn kind(self) -> String {
        match self {
            Player::You => "You".into(),
            Player::Card(l) => l.name().into(),
            Player::Chart => "Intermediate + endgame chart".into(),
            Player::Plus => "Advanced + 8s, 9s and chart".into(),
            Player::FullCount => "Intermediate + full count".into(),
            Player::Feel(i) => FEEL[i].0.into(),
            Player::Random(_) => "Random".into(),
            Player::StayAt { ends: true, .. } => "Stay at a number".into(),
            Player::StayAt { ends: false, .. } => "Stay at a number, no end rules".into(),
            Player::Points { ends: false } => "Points thresholds".into(),
            Player::Points { ends: true } => "Points thresholds + end rules".into(),
            Player::LookAhead => "One card ahead".into(),
            Player::Built(Choice::Smart) => "Smart solver".into(),
            Player::Built(c) => c.name().into(),
            Player::Quick => "Smart solver, quick".into(),
            Player::Published(i) => PUBLISHED[i].clone(),
        }
    }

    /// The name with the number.
    pub fn name(self) -> String {
        match self {
            Player::Random(p) => format!("Random {:.0}%", 100.0 * p),
            Player::StayAt { at, ends } => format!("Stay at {at}{}", if ends { "" } else { ", no end rules" }),
            p => p.kind(),
        }
    }

    pub fn about(self) -> &'static str {
        match self {
            Player::You => "You choose. In simulations, your level plays this seat.",
            Player::Card(Level::Simple) => "The simple level of the strategy card: one stay point.",
            Player::Card(Level::Intermediate) => "The intermediate level, the heuristic of the paper: a stay point for each number of cards.",
            Player::Card(Level::Advanced) => "The advanced level: also counts the 10s, 11s and 12s and looks at the scores.",
            Player::Chart => "The intermediate level with the chart for the end of the game.",
            Player::Plus => "The advanced level, counting from the 8s up, with the chart for the end of the game.",
            Player::FullCount => "The intermediate level with a perfect memory of every card.",
            Player::Feel(i) => FEEL[i].2,
            Player::Random(_) => "Hits this often, whatever the cards are.",
            Player::StayAt { ends: true, .. } => "Stays once the numbers add up to this, and knows when the game can be won or lost.",
            Player::StayAt { ends: false, .. } => "Stays once the numbers add up to this, whatever the scores are.",
            Player::Points { ends: false } => "Stays at 23, 24, 25, 27 or 35 with 2 to 6 numbers.",
            Player::Points { ends: true } => "Stays at 23, 24, 25, 27 or 35 with 2 to 6 numbers, and knows when the game can be won or lost.",
            Player::LookAhead => "Hits while one more card gains points on average.",
            Player::Built(Choice::Optimal) => "The most points a round on average, solved exactly. Takes no notice of the scores.",
            Player::Built(Choice::WinAware) => "Tables for the best chance of winning, for every pair of scores.",
            Player::Built(Choice::Counting) => "Stays by the chance of a duplicate among the cards that are left.",
            Player::Built(Choice::Tuned) => "The best rules that a search found for this number of players.",
            Player::Built(Choice::Smart) => "The strongest: solves each decision for the cards that are left, and plays out the end of the game. Slow.",
            Player::Built(_) => "",
            Player::Quick => "Solves each decision for the cards that are left, but does not play out the end of the game.",
            Player::Published(_) => "Programmed from its author's description or program.",
        }
    }

    /// The same entry of the menu, whatever the number is set to.
    pub fn same_kind(self, o: Player) -> bool {
        match (self, o) {
            (Player::Random(_), _) => discriminant(&self) == discriminant(&o),
            (Player::StayAt { ends: a, .. }, Player::StayAt { ends: b, .. }) => a == b,
            _ => self == o,
        }
    }

    pub fn needs_library(self) -> bool {
        matches!(self, Player::Built(_) | Player::Quick)
    }

    /// How the player plays at a table of `n`. `you`: the rules that play for the person.
    /// `None` while the library it needs is not loaded.
    pub fn strategy(self, n: usize, you: &CountCard, lib: Option<&Library>) -> Option<AnyStrategy> {
        let param = |p: ParamStrategy| StrategySpec::Param(p).into();
        Some(match self {
            Player::You => you.clone().into(),
            Player::Card(Level::Simple) => param(levels::simple(n)),
            Player::Card(Level::Intermediate) => param(levels::intermediate(n)),
            Player::Card(Level::Advanced) => levels::advanced(n).into(),
            Player::Chart => CountCard::late_only(levels::intermediate(n), ScoreRule::default()).with_end(levels::END_CHART).into(),
            Player::Plus => best_by_hand(n).into(),
            Player::FullCount => CountCard::new(levels::intermediate(n), Memory::Full, 0.5).into(),
            Player::Feel(i) => FEEL[i].1.into(),
            Player::Random(hit_chance) => StrategySpec::Random { hit_chance }.into(),
            Player::StayAt { at, ends } => {
                // One number is always a hit, unless the stay point is within its reach.
                let first = if at <= 12 { at } else { u8::MAX };
                param(ParamStrategy { stay_at: [first, at, at, at, at, at], endgame: ends, chase: ends, ..Default::default() })
            }
            Player::Points { ends } => param(ParamStrategy { stay_at: [u8::MAX, 23, 24, 25, 27, 35], endgame: ends, chase: ends, ..Default::default() }),
            Player::LookAhead => StrategySpec::Table { table: LOOK_AHEAD.clone(), targeting: Targeting::SENSIBLE }.into(),
            Player::Built(c) => lib?.strategy(c, 0.5),
            Player::Quick => lib?.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods().into(),
            Player::Published(i) => published::all(n).swap_remove(i).strategy,
        })
    }

    /// The player in the simulations of your decisions: itself, except that the solvers,
    /// which are too slow for this, are played by the tuned rules.
    pub fn stand_in(self) -> Player {
        match self {
            SMART | Player::Quick => Player::Built(Choice::Tuned),
            p => p,
        }
    }
}

/// The best rules that are simple enough to simulate fast: the advanced level with the 8s
/// and 9s counted too and the endgame chart.
fn best_by_hand(n: usize) -> CountCard {
    levels::advanced_plus(n).with_end(levels::END_CHART)
}

/// How each seat plays on in the simulations of your decisions, you by the best rules
/// above. `None` while the library that someone needs is not loaded.
pub fn play_on(seats: &[Player], lib: Option<&Library>) -> Option<Vec<AnyStrategy>> {
    let you = best_by_hand(seats.len());
    seats.iter().map(|p| p.stand_in().strategy(seats.len(), &you, lib)).collect()
}

/// How each seat plays, the person by `level`. Without the endgame chart that is the level
/// as in the menu, which the graphics card can play too if it is one of the first two.
pub fn strategies(seats: &[Player], level: Level, levels: &Levels, lib: Option<&Library>) -> Option<Vec<AnyStrategy>> {
    let you = levels.card(level);
    let plays = |p: Player| if p == Player::You && you.end.near == 0 { Player::Card(level) } else { p };
    seats.iter().map(|&p| plays(p).strategy(seats.len(), you, lib)).collect()
}

/// The players of the next game and of the simulations.
#[derive(Clone)]
pub struct Setup {
    /// How many of `seats` play.
    pub players: usize,
    pub seats: [Player; Setup::MOST],
    pub seed: u32,
}

impl Setup {
    pub const MOST: usize = 8;

    pub fn new() -> Self {
        use Player::*;
        let seats = [You, Feel(1), Card(Level::Intermediate), Card(Level::Advanced), Card(Level::Simple), Feel(3), StayAt { at: 25, ends: true }, Built(Choice::Optimal)];
        Setup { players: 4, seats, seed: 1 }
    }

    pub fn table(&self) -> &[Player] {
        &self.seats[..self.players]
    }

    pub fn needs_library(&self) -> bool {
        self.table().iter().any(|p| p.needs_library())
    }

    /// Put `p` in seat `i`. There is only one of you: if you move, the two seats swap.
    pub fn seat(&mut self, i: usize, p: Player) {
        if p == Player::You
            && let Some(k) = self.seats.iter().position(|&q| q == Player::You)
        {
            self.seats[k] = self.seats[i];
        }
        self.seats[i] = p;
    }

    /// With fewer players, you move to the last seat if yours has gone.
    pub fn set_players(&mut self, n: usize) {
        self.players = n.clamp(2, Self::MOST);
        if let Some(k) = self.seats.iter().position(|&q| q == Player::You).filter(|&k| k >= self.players) {
            self.seats.swap(k, self.players - 1);
        }
    }

    /// Give every seat but yours the same strategy.
    pub fn set_others(&mut self, p: Player) {
        self.seats.iter_mut().filter(|q| **q != Player::You).for_each(|q| *q = p);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::{Config, play_game};

    fn all() -> impl Iterator<Item = Player> {
        MENU.iter().flat_map(|g| g.1.iter().copied())
    }

    /// Every entry that needs no library plays whole games at the smallest and the largest
    /// table, and beats nobody by being stopped by the round cap.
    #[test]
    fn every_player_plays() {
        for n in [2, Setup::MOST] {
            let you = levels::advanced(n);
            for p in all() {
                let s = p.strategy(n, &you, None);
                assert_eq!(s.is_none(), p.needs_library(), "{p:?}");
                let Some(s) = s else { continue };
                for g in 0..5 {
                    let o = play_game(Config::new(n), 3, g, &mut vec![s.clone(); n], &mut ());
                    assert!(o.best >= 200 && !o.capped, "{}: {o:?}", p.name());
                }
            }
        }
    }

    #[test]
    fn the_menu_has_every_strategy_once() {
        let names: Vec<String> = all().map(Player::kind).collect();
        assert_eq!(names.len(), 23 + published::all(4).len());
        for (i, n) in names.iter().enumerate() {
            assert!(!names[..i].contains(n), "{n} twice");
        }
        for n in 2..=Setup::MOST {
            let there: Vec<String> = published::all(n).into_iter().map(|e| e.name).collect();
            assert_eq!(there, *PUBLISHED, "{n} players");
        }
        assert!(all().all(|p| !p.about().is_empty() && all().filter(|&q| p.same_kind(q)).count() == 1));
    }

    /// Your level as `strategies` plays it is the level that gives the advice.
    #[test]
    fn your_level_plays_for_you_in_simulations() {
        for n in [2, 5] {
            for (level, chart) in Level::ALL.into_iter().flat_map(|l| [(l, false), (l, true)]) {
                let levels = Levels::new(n, chart);
                let mut seats = vec![Player::Card(Level::Intermediate); n];
                seats[0] = Player::You;
                let mut a = strategies(&seats, level, &levels, None).unwrap();
                let mut b = a.clone();
                b[0] = levels.strategy(level);
                for g in 0..300 {
                    let cfg = Config::new(n);
                    assert_eq!(play_game(cfg, 9, g, &mut a, &mut ()), play_game(cfg, 9, g, &mut b, &mut ()), "{level:?} {chart}");
                }
            }
        }
    }

    #[test]
    fn there_is_one_of_you() {
        let mut s = Setup::new();
        let you = |s: &Setup| s.seats.iter().filter(|&&p| p == Player::You).count();
        s.seat(3, Player::You);
        assert_eq!((s.seats[3], s.seats[0], you(&s)), (Player::You, Player::Card(Level::Advanced), 1));
        // Seat 3 goes: you move to seat 1, the last of two.
        s.set_players(2);
        assert_eq!((s.table()[1], you(&s)), (Player::You, 1));
        s.set_others(Player::LookAhead);
        assert_eq!(s.table(), [Player::LookAhead, Player::You]);
        // A table without you, and back.
        s.seat(1, Player::LookAhead);
        assert_eq!(you(&s), 0);
        s.seat(0, Player::You);
        assert_eq!(s.table(), [Player::You, Player::LookAhead]);
    }
}
