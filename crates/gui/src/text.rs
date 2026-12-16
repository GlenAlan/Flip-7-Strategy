//! Colors, and things in words.

use eframe::egui::Color32;
use sim_engine::cards::{FLIP_THREE, FREEZE, MAX_NUMBER, PLUS_FIRST, PLUS_LAST, X2, card_name, plus_value};
use sim_engine::{Event, Status};
use sim_strategies::whatif::Values;

use crate::trainer::{Decision, Request};

pub const YOU: Color32 = Color32::from_rgb(130, 190, 255);
pub const GOOD: Color32 = Color32::from_rgb(120, 220, 120);
pub const BAD: Color32 = Color32::from_rgb(255, 140, 120);

/// A share as a percentage, to a tenth.
pub fn percent(x: f64) -> String {
    format!("{:.1}%", 100.0 * x)
}

/// 12000 as "12,000".
pub fn thousands(n: u64) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

pub fn seat_name(i: usize, you: Option<usize>) -> String {
    if you == Some(i) { format!("seat {i} (you)") } else { format!("seat {i}") }
}

pub fn status(s: Status) -> (&'static str, Color32) {
    match s {
        Status::Active => ("active", Color32::GRAY),
        Status::Stayed => ("stayed", Color32::LIGHT_GREEN),
        Status::Frozen => ("frozen", Color32::LIGHT_BLUE),
        Status::Busted => ("busted", Color32::LIGHT_RED),
    }
}

/// The seats an event is about.
pub fn event_seats(e: &Event) -> Vec<usize> {
    match *e {
        Event::Draw { seat, .. }
        | Event::Hit { seat }
        | Event::Placed { seat, .. }
        | Event::Stay { seat }
        | Event::Bust { seat, .. }
        | Event::SecondChanceUsed { seat, .. }
        | Event::SecondChanceDiscarded { seat }
        | Event::ActionDiscarded { seat, .. }
        | Event::Deferred { seat, .. }
        | Event::SevenCards { seat } => vec![seat as usize],
        Event::SecondChanceGiven { from, to } | Event::Action { from, to, .. } => vec![from as usize, to as usize],
        _ => vec![],
    }
}

/// The event in words, with your seat named "seat N (you)".
pub fn describe(e: &Event, you: Option<usize>) -> String {
    let name = |s: u8| seat_name(s as usize, you);
    let up = |s: u8| format!("S{}", &name(s)[1..]);
    match *e {
        Event::RoundStart => "New round: dealing".into(),
        Event::Hit { seat } => format!("{} hits", up(seat)),
        Event::Draw { seat, card } => format!("{} flips {}", up(seat), card_name(card)),
        Event::Placed { seat, card } => match card {
            0..=MAX_NUMBER => format!("{} adds {card}", up(seat)),
            PLUS_FIRST..=PLUS_LAST => format!("{} adds +{} bonus", up(seat), plus_value(card)),
            X2 => format!("{} adds x2", up(seat)),
            _ => format!("{} keeps a Second Chance", up(seat)),
        },
        Event::Stay { seat } => format!("{} stays", up(seat)),
        Event::Bust { seat, card } => format!("{} busts on a second {card}", up(seat)),
        Event::SecondChanceUsed { seat, card } => format!("{} uses Second Chance on a second {card}", up(seat)),
        Event::SecondChanceGiven { from, to } => format!("{} gives a spare Second Chance to {}", up(from), name(to)),
        Event::SecondChanceDiscarded { seat } => format!("{} discards a spare Second Chance", up(seat)),
        Event::Action { from, to, card } => match card {
            FREEZE if from == to => format!("{} freezes themself and banks", up(from)),
            FREEZE => format!("{} freezes {}", up(from), name(to)),
            FLIP_THREE if from == to => format!("{} must flip three", up(from)),
            _ => format!("{} makes {} flip three", up(from), name(to)),
        },
        Event::ActionDiscarded { seat, card } => format!("{}'s {} has no target", up(seat), card_name(card)),
        Event::Deferred { seat, card } => format!("{} holds {} until the three are flipped", up(seat), card_name(card)),
        Event::SevenCards { seat } => format!("{} has seven numbers: +15, round over", up(seat)),
        Event::Reshuffle => "Deck empty: discard pile reshuffled".into(),
        Event::OutOfCards => "No cards left anywhere: round over".into(),
        Event::RoundEnd => "Round over: points banked".into(),
        Event::GameEnd => "Game over".into(),
    }
}

/// "hit 31.2%, stay 29.1%", with how many games that is from.
pub fn chances(v: &Values, decision: &Decision, you: usize, done: bool) -> String {
    if v.rollouts == 0 {
        return "simulating".into();
    }
    let each: Vec<String> = decision
        .options()
        .into_iter()
        .map(|a| format!("{} {}", a.text(you), percent(v.chance(a.code()).unwrap_or(0.0))))
        .collect();
    format!("{}  ({} simulated games each{})", each.join(", "), thousands(v.rollouts as u64), if done { "" } else { ", still running" })
}

/// The decision in a few words: what you held, and the scores.
pub fn situation(req: &Request) -> String {
    let (st, p) = (&req.state, &req.state.players[req.seat]);
    let held: Vec<String> = (0..=MAX_NUMBER).rev().filter(|n| p.numbers >> n & 1 == 1).map(|n| n.to_string()).collect();
    let what = match req.decision {
        Decision::HitOrStay => "",
        Decision::Target { card: FREEZE, .. } => "a Freeze to play, ",
        Decision::Target { card: FLIP_THREE, .. } => "a Flip Three to play, ",
        Decision::Target { .. } => "a spare Second Chance, ",
    };
    let hand = match held.len() {
        0 => "no numbers".to_string(),
        1 => format!("holding {}", held[0]),
        _ => format!("holding {} ({})", held.join(", "), p.number_sum()),
    };
    let best = (0..st.cfg.n()).filter(|&i| i != req.seat).map(|i| st.projected(i)).max().unwrap_or(0);
    format!("{what}{hand}, {} banked, best opponent on {best} with the round's points", p.total)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_are_grouped() {
        let all = [0, 999, 1000, 123_456, 10_000_000].map(thousands);
        assert_eq!(all, ["0", "999", "1,000", "123,456", "10,000,000"]);
    }

    #[test]
    fn your_seat_is_marked() {
        let e = Event::Action { from: 1, to: 2, card: FREEZE };
        assert_eq!(describe(&e, Some(1)), "Seat 1 (you) freezes seat 2");
        assert_eq!(describe(&e, None), "Seat 1 freezes seat 2");
    }
}
