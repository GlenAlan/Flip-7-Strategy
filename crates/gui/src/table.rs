//! The middle of the window: everyone's cards, yours large with the buttons beside them,
//! and the hints below.

use eframe::egui::{self, Align, Align2, Color32, FontId, Rect, RichText, Sense, Stroke, StrokeKind, Ui, pos2, text::LayoutJob, vec2};
use sim_engine::strategy::bust_odds;
use sim_engine::{Event, Status};

use crate::cards::{Anim, Placed, row};
use crate::game::{Frame, Game, Training};
use crate::hints;
use crate::text::{BAD, YOU, describe, percent, seat_name, status};
use crate::trainer::{Answer, Decision, change_per_copy, count_view};

const GAP: f32 = 6.0;
/// The line of text at the top of a player's box.
const LINE: f32 = 24.0;

/// Returns your answer, if you gave one. `dt`: seconds for the cards to move on.
pub fn ui(ui: &mut Ui, g: &Game, t: &Training, f: &Frame, anim: &mut Anim, dt: f32) -> Option<Answer> {
    heading(ui, g, f);
    status_line(ui, g, t, f);
    if t.show_count && g.you.is_some() {
        count_line(ui, f);
    }
    ui.add_space(4.0);
    let others = g.cfg.n() - 1;
    let cols = if others == 4 { 2 } else { others.min(3) };
    let rows = others.div_ceil(cols);
    let free = ui.available_height() - hints::height(g, t) - 10.0;
    let h = ((free * 0.55).min(free - 110.0) / rows as f32 - GAP).clamp(56.0, 215.0);
    // Your box takes what the others leave.
    let mine = (free - (h + GAP) * rows as f32).clamp(110.0, 320.0);
    let (r, _) = ui.allocate_exact_size(vec2(ui.available_width(), (h + GAP) * rows as f32 + mine), Sense::hover());
    let w = (r.width() - GAP * (cols - 1) as f32) / cols as f32;
    let mut cards = Vec::new();
    let mut chosen = None;
    for k in 0..others {
        let i = (g.main_seat() + 1 + k) % g.cfg.n();
        let at = r.min + vec2((k % cols) as f32 * (w + GAP), (k / cols) as f32 * (h + GAP));
        chosen = place(ui, g, f, i, Rect::from_min_size(at, vec2(w, h)), &mut cards).or(chosen);
    }
    let mut own = r.with_min_y(r.bottom() - mine);
    if g.you.is_some() {
        let (cards, beside) = own.split_left_right_at_x(own.right() - 198.0);
        own = cards;
        chosen = buttons(ui, g, t, beside.with_min_x(beside.left() + 8.0)).or(chosen);
    }
    chosen = place(ui, g, f, g.main_seat(), own, &mut cards).or(chosen);
    ui.add_space(2.0);
    hints::ui(ui, g, t, f);
    anim.paint(ui.painter(), &cards, r.right_top(), dt, g.jump);
    chosen
}

/// The question, the result or the last event.
fn heading(ui: &mut Ui, g: &Game, f: &Frame) {
    if let Some(o) = g.over() {
        let who: Vec<String> = (0..g.cfg.n()).filter(|&i| o.winners >> i & 1 == 1).map(|i| seat_name(i, g.you)).collect();
        let yours = g.you.map_or(String::new(), |y| format!(" You finished on {}.", f.st.players[y].total));
        ui.heading(format!("Game over: {} with {}.{yours}", who.join(", "), o.best));
    } else if let Some(q) = g.ask() {
        ui.heading(RichText::new(q.req.decision.heading()).color(YOU));
    } else {
        ui.heading(describe(&f.event, g.you));
    }
}

/// Your hand in a sentence.
fn status_line(ui: &mut Ui, g: &Game, t: &Training, f: &Frame) {
    let Some(you) = g.you else {
        ui.label("Every seat is played by a strategy. You are watching.");
        return;
    };
    let me = &f.st.players[you];
    let numbers = match me.number_count() {
        0 => "no numbers".to_string(),
        1 => format!("1 number ({})", me.number_sum()),
        k => format!("{k} numbers adding up to {}", me.number_sum()),
    };
    let (banked, front) = f.split(you);
    let risk = if t.hints && me.is_active() {
        let (bad, all) = if me.second_chance { (0, 1) } else { bust_odds(&f.st, me) };
        format!(" The next card busts you {:.0}% of the time.", 100.0 * bad as f32 / all.max(1) as f32)
    } else {
        String::new()
    };
    ui.label(format!("You: {numbers}, {front} points in front, {banked} banked.{risk}"));
}

fn count_line(ui: &mut Ui, f: &Frame) {
    let (rows, left) = count_view(&f.st);
    let counts: Vec<String> = rows.iter().map(|&(n, seen, normal)| format!("{n}s {seen} (normal {normal:.1})")).collect();
    let text = format!("Seen since the shuffle: {}. {left} cards left: change per copy {}.", counts.join(", "), change_per_copy(left));
    ui.add(egui::Label::new(text).truncate());
}

/// Hit and Stay, or the seats to choose from, with the win chances if hints are on.
fn buttons(ui: &mut Ui, g: &Game, t: &Training, r: Rect) -> Option<Answer> {
    // A separate area, so that the layout around it stays where it is.
    let ui = &mut ui.new_child(egui::UiBuilder::new().id_salt("buttons").max_rect(r));
    let ask = g.ask();
    let options = ask.map_or(vec![Answer::Hit, Answer::Stay], |q| q.req.decision.options());
    let values = ask.filter(|_| t.hints).map(|q| q.pricing.values().0);
    let cols = if options.len() > 4 { 2 } else { 1 };
    let rows = options.len().div_ceil(cols);
    let height = ((r.height() - GAP * (rows - 1) as f32) / rows as f32).min(72.0);
    // The win chance goes below the name, or beside it if the button is low.
    let high = height > 44.0;
    let narrow = !high && cols > 1;
    let size = vec2((r.width() - GAP * (cols - 1) as f32) / cols as f32, height);
    let mut chosen = None;
    for (k, &a) in options.iter().enumerate() {
        let at = r.min + vec2((k % cols) as f32 * (size.x + GAP), (k / cols) as f32 * (size.y + GAP));
        let name = match a {
            Answer::Hit => "Hit  (H)".to_string(),
            Answer::Stay => "Stay  (S)".into(),
            Answer::Target(i) if g.you == Some(i) => if narrow { "You" } else { "Yourself" }.into(),
            Answer::Target(i) => format!("Seat {i}"),
        };
        let color = ui.visuals().widgets.inactive.text_color();
        let mut job = LayoutJob { halign: Align::Center, ..Default::default() };
        let mut add = |text: &str, size: f32| job.append(text, 0.0, egui::TextFormat::simple(FontId::proportional(size), color));
        add(&name, if high { 17.0 } else if narrow { 12.5 } else { 14.0 });
        if let Some(c) = values.as_ref().and_then(|v| v.chance(a.code())).map(percent) {
            let (before, after) = if high { ("\n", " to win") } else if narrow { ("  ", "") } else { ("  ", " to win") };
            add(&format!("{before}{c}{after}"), if narrow { 12.5 } else { 13.0 });
        }
        let rect = Rect::from_min_size(at, size);
        if ui.add_enabled_ui(ask.is_some(), |ui| ui.put(rect, egui::Button::new(job).wrap_mode(egui::TextWrapMode::Extend))).inner.clicked() {
            chosen = Some(a);
        }
    }
    if ask.is_some_and(|q| q.req.decision == Decision::HitOrStay) && !ui.ctx().egui_wants_keyboard_input() {
        for (key, a) in [(egui::Key::H, Answer::Hit), (egui::Key::S, Answer::Stay)] {
            if ui.input(|i| i.key_pressed(key)) {
                chosen = Some(a);
            }
        }
    }
    chosen
}

/// One player in the box `r`: a line of text and the cards. Returns the player as the
/// target, if they can be chosen and were clicked.
fn place(ui: &mut Ui, g: &Game, f: &Frame, i: usize, r: Rect, cards: &mut Vec<Placed>) -> Option<Answer> {
    let p = ui.painter().clone();
    p.rect(r, 3.0, ui.visuals().faint_bg_color, ui.visuals().widgets.noninteractive.bg_stroke, StrokeKind::Inside);
    let mut chosen = None;
    if g.can_target(i) {
        let resp = ui.interact(r, ui.scope_id().with(("place", i)), Sense::click());
        p.rect_stroke(r, 3.0, Stroke::new(if resp.hovered() { 2.5 } else { 1.0 }, YOU), StrokeKind::Inside);
        chosen = resp.clicked().then_some(Answer::Target(i));
    }
    let turn = match f.event {
        Event::Hit { seat } | Event::Draw { seat, .. } | Event::Placed { seat, .. } | Event::Stay { seat } | Event::Bust { seat, .. } => seat as usize == i,
        _ => false,
    };
    let st = f.st.players[i].status;
    let font = FontId::proportional(14.0);
    let y = r.top() + LINE / 2.0;
    // From the right the points and the status, from the left the name and who plays.
    let (banked, front) = f.split(i);
    let points = format!("{banked} + {front}");
    let mut end = p.text(pos2(r.right() - 8.0, y), Align2::RIGHT_CENTER, points, font.clone(), ui.visuals().text_color()).left() - 10.0;
    if st != Status::Active {
        let (text, color) = status(st);
        end = p.text(pos2(end, y), Align2::RIGHT_CENTER, text, font.clone(), color).left() - 10.0;
    }
    let mine = g.you == Some(i);
    let color = if mine {
        YOU
    } else if turn && g.ask().is_none() {
        Color32::YELLOW
    } else {
        ui.visuals().strong_text_color()
    };
    let name = if mine { "you".to_string() } else { format!("seat {i}") };
    let dealer = if f.st.dealer as usize == i { " (D)" } else { "" };
    let name = p.text(pos2(r.left() + 8.0, y), Align2::LEFT_CENTER, name + dealer, font, color);
    let who = Rect::from_min_max(pos2(name.right() + 8.0, r.top() + 2.0), pos2(end, r.top() + LINE));
    if !mine && who.width() > 30.0 {
        let left = egui::Layout::left_to_right(Align::Center);
        let ui = &mut ui.new_child(egui::UiBuilder::new().id_salt(("who", i)).max_rect(who).layout(left));
        ui.add(egui::Label::new(RichText::new(g.seats[i].name()).weak()).truncate()).on_hover_text(g.seats[i].about());
    }
    let h = r.height() - LINE - 7.0;
    let held = &f.hands[i];
    let opacity = if st == Status::Busted { 0.45 } else { 1.0 };
    let left = pos2(r.left() + 8.0, r.top() + LINE + h / 2.0);
    cards.extend(held.iter().zip(row(left, held.len(), h, r.width() - 16.0)).map(|(c, pose)| Placed {
        id: c.id,
        card: c.card,
        pose,
        opacity,
        glow: c.dup.then_some(BAD),
    }));
    chosen
}
