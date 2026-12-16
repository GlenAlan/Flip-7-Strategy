//! What the levels of the strategy card say: for each level shown, a bar up to its stay
//! point, with your numbers as a line across.

use eframe::egui::{self, Align2, Color32, FontId, Rect, RichText, Sense, Stroke, Ui, pos2, vec2};
use sim_engine::{State, Status};

use crate::game::{Frame, Game, Training};
use crate::text::{YOU, percent};
use crate::trainer::{Advice, Answer, Decision, Level, Record, Request, Verdict, verdict};

const LANE: f32 = 21.0;

/// Room needed under your cards. It only changes with the settings, so that the cards stay
/// where they are.
pub fn height(g: &Game, t: &Training) -> f32 {
    match (g.you, t.hints) {
        (None, _) => 0.0,
        (_, false) => LANE,
        _ => LANE * (t.shown().count() + 1) as f32,
    }
}

pub fn ui(ui: &mut Ui, g: &Game, t: &Training, f: &Frame) {
    let Some(you) = g.you else { return };
    if !t.hints {
        ui.label(RichText::new("Hints are off: choose, then see what your level would do.").weak());
        return;
    }
    match g.ask() {
        Some(q) if q.req.decision != Decision::HitOrStay => {
            for l in t.shown() {
                let a = &q.advice[l.index()];
                let text = RichText::new(format!("{}: {}{}", l.name(), a.answer.text(you), bracket(&a.reason)));
                ui.add(egui::Label::new(if l == t.level { text.strong().color(YOU) } else { text.weak() }).truncate());
            }
        }
        _ => stay_line(ui, g, t, &f.st, you),
    }
}

fn bracket(s: &str) -> String {
    if s.is_empty() { String::new() } else { format!("  ({s})") }
}

fn stay_line(ui: &mut Ui, g: &Game, t: &Training, st: &State, you: usize) {
    let (r, _) = ui.allocate_exact_size(vec2(ui.available_width(), height(g, t)), Sense::hover());
    let p = ui.painter().with_clip_rect(r.intersect(ui.clip_rect()));
    let me = &st.players[you];
    let on = me.is_active();
    let font = FontId::proportional(14.0);
    let small = FontId::proportional(12.0);
    let left = r.left() + 96.0;
    let right = left + (r.width() * 0.42).min(420.0);
    let far = 45.0;
    let x = |v: f32| left + v.clamp(0.0, far) / far * (right - left);
    let mut y = r.top() + LANE / 2.0;
    for l in t.shown() {
        let color = if l == t.level { YOU } else { ui.visuals().text_color() };
        let bar = |v: f32| Rect::from_min_max(pos2(left, y - 7.0), pos2(x(v), y + 7.0));
        p.text(pos2(r.left() + 4.0, y), Align2::LEFT_CENTER, l.name(), font.clone(), color);
        p.rect_filled(bar(far), 2.0, ui.visuals().extreme_bg_color);
        let place = Rect::from_min_max(pos2(right + 12.0, y - LANE / 2.0), pos2(r.right(), y + LANE / 2.0));
        if on {
            let a = g.levels.advise(l, &Request { state: st.clone(), seat: you, decision: Decision::HitOrStay });
            if let Some(s) = &a.stay {
                let b = bar(s.at as f32);
                p.rect_filled(b, 2.0, ui.visuals().selection.bg_fill);
                if b.width() > 24.0 {
                    p.text(b.right_center() - vec2(4.0, 0.0), Align2::RIGHT_CENTER, s.at, small.clone(), Color32::WHITE);
                }
            } else if a.answer == Answer::Hit {
                p.rect_filled(bar(far), 2.0, ui.visuals().selection.bg_fill);
            }
            p.text(place.left_center(), Align2::LEFT_CENTER, in_short(&a, you), font.clone(), color);
            ui.interact(place, ui.scope_id().with(("stay", l.index())), Sense::hover()).on_hover_text(&a.reason);
        } else {
            let text = if me.status == Status::Frozen { "you are frozen" } else if me.status == Status::Busted { "you have busted" } else { "you have stayed" };
            p.text(place.left_center(), Align2::LEFT_CENTER, text, font.clone(), ui.visuals().weak_text_color());
        }
        y += LANE;
    }
    let base = y - LANE / 2.0;
    for v in (0..=40).step_by(10) {
        p.text(pos2(x(v as f32), base + 2.0), Align2::CENTER_TOP, v, small.clone(), ui.visuals().weak_text_color());
    }
    if on {
        let sum = me.number_sum();
        let at = x(sum as f32);
        p.vline(at, r.top()..=base + 2.0, Stroke::new(2.5, Color32::YELLOW));
        let g = p.layout_no_wrap(format!("your {sum}"), font, Color32::YELLOW);
        let place = Rect::from_center_size(pos2(at.max(left + g.size().x / 2.0), base + 10.0), g.size());
        p.rect_filled(place.expand2(vec2(3.0, 0.0)), 0.0, ui.visuals().panel_fill);
        p.galley(place.min, g, Color32::YELLOW);
    }
}

/// "hit until 29  (27 on the card, count +2)", "stay from 27", or the rule that decides.
fn in_short(a: &Advice, you: usize) -> String {
    let answer = a.answer.text(you);
    match &a.stay {
        Some(s) => format!("{answer} {} {}{}", if a.answer == Answer::Hit { "until" } else { "from" }, s.at, bracket(&s.change)),
        None => format!("{answer}{}", bracket(&a.reason)),
    }
}

/// What a level would have done at a decision you have made.
pub fn afterwards(ui: &mut Ui, r: &Record, l: Level, yours: bool) {
    let a = &r.advice[l.index()];
    let mark = if r.chosen == a.answer {
        ", agrees".to_string()
    } else {
        match verdict(&r.values, a.answer) {
            Some(Verdict::GivesUp(c)) => format!(", differs, gives up {}", percent(c)),
            _ => ", differs".into(),
        }
    };
    let text = RichText::new(format!("{}: {}{mark}{}", l.name(), a.answer.text(r.req.seat), bracket(&a.reason)));
    ui.label(if yours { text.strong().color(YOU) } else { text.weak() });
}
