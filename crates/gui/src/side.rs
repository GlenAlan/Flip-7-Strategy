//! The Game tab of the side panel: your level and the hints, the last decision, and the
//! log, your decisions and the rules.

use eframe::egui::{self, Color32, RichText, ScrollArea, Ui};
use sim_engine::cards::card_name;

use crate::game::{Game, Training};
use crate::hints;
use crate::rules;
use crate::text::{BAD, GOOD, YOU, chances, describe, event_seats, percent, situation};
use crate::trainer::{Decision, Level, Record, Tally, Verdict, given_up, verdict};

#[derive(Clone, Copy, PartialEq)]
pub enum Page {
    Log,
    Decisions,
    Rules,
}

pub fn ui(ui: &mut Ui, g: &mut Game, t: &mut Training, page: &mut Page) {
    if g.you.is_none() {
        ui.label("To play yourself, choose You for a seat in the Players tab.");
        ui.separator();
        log(ui, g);
        return;
    }
    options(ui, t);
    ui.separator();
    if let Some(i) = g.looking_at() {
        decision(ui, "This decision", &g.history[i], t);
    } else if g.over().is_some() {
        review(ui, g);
    } else if let Some(r) = g.history.last() {
        decision(ui, "Last decision", r, t);
    }
    ui.add_space(4.0);
    ui.horizontal(|ui| {
        ui.selectable_value(page, Page::Log, "Log");
        ui.selectable_value(page, Page::Decisions, "Decisions");
        ui.selectable_value(page, Page::Rules, "Rules");
    });
    ui.separator();
    match page {
        Page::Log => log(ui, g),
        Page::Decisions => decisions(ui, g, t),
        Page::Rules => rules::ui(ui, g, t),
    }
}

/// The three levels to choose yours from.
pub fn level(ui: &mut Ui, t: &mut Training) {
    ui.horizontal(|ui| {
        ui.label("Your level");
        for l in Level::ALL {
            ui.selectable_value(&mut t.level, l, l.name());
        }
    });
}

fn options(ui: &mut Ui, t: &mut Training) {
    level(ui, t);
    ui.horizontal(|ui| {
        ui.checkbox(&mut t.hints, "Show hints").on_hover_text("Off: choose first, then see what your level would do.");
        ui.checkbox(&mut t.all_levels, "Show all hints").on_hover_text("What all three levels say, not only yours.");
    });
    ui.checkbox(&mut t.auto, "Let my level play for me");
    ui.checkbox(&mut t.show_count, "Show the count of 10s, 11s and 12s");
}

fn decision(ui: &mut Ui, which: &str, r: &Record, t: &Training) {
    let you = r.req.seat;
    egui::Frame::group(ui.style()).show(ui, |ui| {
        ui.set_min_width(ui.available_width());
        ui.label(RichText::new(format!("{which}, round {}: you chose {}.", r.req.state.round, r.chosen.text(you))).strong());
        ui.label(match verdict(&r.values, r.chosen) {
            Some(Verdict::Best) => RichText::new("The best choice.").color(GOOD),
            Some(Verdict::Close) => RichText::new("Too close to call: no option is clearly better.").strong(),
            Some(Verdict::GivesUp(c)) => RichText::new(format!("That gives up {} of win chance.", percent(c))).color(BAD),
            None => RichText::new("Simulating."),
        });
        ui.label(format!("Chance of winning: {}", chances(&r.values, &r.req.decision, you, r.priced)));
        for l in t.shown() {
            hints::afterwards(ui, r, l, l == t.level);
        }
    });
}

/// After the game: the choices that gave up the most win chance.
fn review(ui: &mut Ui, g: &Game) {
    let mut worst: Vec<(f64, &Record)> = g.history.iter().map(|r| (given_up(&r.values, r.chosen), r)).filter(|w| w.0 > 0.0).collect();
    worst.sort_by(|a, b| b.0.total_cmp(&a.0));
    egui::Frame::group(ui.style()).show(ui, |ui| {
        ui.set_min_width(ui.available_width());
        let t = Tally::of(&g.history);
        if t.pending > 0 {
            ui.label("Still simulating the last decisions.");
        }
        if worst.is_empty() {
            ui.label(RichText::new("None of your choices clearly gave up win chance.").strong());
            return;
        }
        ui.label(RichText::new(format!("Your choices gave up {} of win chance in all. The most expensive:", percent(t.yours))).strong());
        for (cost, r) in worst.iter().take(5) {
            let (you, best) = (r.req.seat, r.best());
            let what = format!("round {}, {}: you chose {}, {} was best", r.req.state.round, situation(&r.req), r.chosen.text(you), best.text(you));
            ui.horizontal_wrapped(|ui| {
                ui.label(RichText::new(format!("-{}", percent(*cost))).color(BAD));
                ui.label(what);
            });
        }
    });
}

fn log(ui: &mut Ui, g: &Game) {
    let h = ui.text_style_height(&egui::TextStyle::Monospace);
    let rows = (g.at + 1).min(g.frames.len());
    let mut area = ScrollArea::vertical().stick_to_bottom(true).auto_shrink([false, false]);
    if g.playing && g.ask().is_none() && g.over().is_none() {
        // Sticking to the bottom is a frame late, which shows when the game runs fast.
        let gap = ui.spacing().item_spacing.y;
        area = area.vertical_scroll_offset((rows as f32 * (h + gap) - gap - ui.available_height()).max(0.0));
    }
    area.show_rows(ui, h, rows, |ui, range| {
        for i in range {
            let e = &g.frames[i].event;
            let mine = g.you.is_some_and(|y| event_seats(e).contains(&y));
            let color = if i == g.at { Color32::YELLOW } else if mine { YOU } else { Color32::GRAY };
            ui.add(egui::Label::new(RichText::new(describe(e, g.you)).monospace().color(color)).truncate());
        }
    });
}

/// How you did in this game, and every decision; a click on one goes back to it.
fn decisions(ui: &mut Ui, g: &mut Game, t: &Training) {
    tally(ui, &Tally::of(&g.history), t);
    ui.separator();
    ui.label(RichText::new("Click a decision to look at it again.").weak());
    let mut to = None;
    ScrollArea::vertical().auto_shrink([false, false]).stick_to_bottom(true).show(ui, |ui| {
        egui::Grid::new("decisions").striped(true).spacing([14.0, 3.0]).show(ui, |ui| {
            for h in ["round", "choice", "win chance", ""] {
                ui.label(RichText::new(h).strong());
            }
            ui.end_row();
            let here = g.looking_at();
            for (i, r) in g.history.iter().enumerate() {
                let you = r.req.seat;
                ui.label(r.req.state.round.to_string());
                let what = match r.req.decision {
                    Decision::HitOrStay => format!("{} on {}", r.chosen.text(you), r.req.state.players[you].number_sum()),
                    Decision::Target { card, .. } => format!("{}: {}", card_name(card), r.chosen.text(you)),
                };
                if ui.selectable_label(here == Some(i), what).clicked() {
                    to = Some(g.marks[i]);
                }
                ui.label(r.values.chance(r.chosen.code()).map_or(String::new(), percent));
                ui.label(match verdict(&r.values, r.chosen) {
                    Some(Verdict::GivesUp(c)) => RichText::new(format!("-{}", percent(c))).color(BAD),
                    Some(Verdict::Best) => RichText::new("best").color(GOOD),
                    Some(Verdict::Close) => RichText::new("close"),
                    None => RichText::new("..."),
                });
                ui.end_row();
            }
        });
    });
    if let Some(m) = to {
        g.go(m);
    }
}

fn tally(ui: &mut Ui, t: &Tally, training: &Training) {
    let free = match t.free_hits {
        0 => String::new(),
        1 => " (and 1 free hit)".into(),
        k => format!(" (and {k} free hits)"),
    };
    let plural = if t.decisions == 1 { "" } else { "s" };
    ui.label(RichText::new(format!("This game: {} decision{plural}{free}", t.decisions)).strong());
    egui::Grid::new("tally").striped(true).spacing([14.0, 4.0]).show(ui, |ui| {
        for h in ["", "you agreed", "win chance lost"] {
            ui.label(RichText::new(h).strong());
        }
        ui.end_row();
        ui.label(RichText::new("You").strong());
        ui.label("");
        ui.label(RichText::new(percent(t.yours)).strong());
        ui.end_row();
        for l in training.shown() {
            let name = RichText::new(l.name());
            ui.label(if l == training.level { name.strong().color(YOU) } else { name });
            let share = if t.decisions > 0 { format!(" ({:.0}%)", t.percent(l)) } else { String::new() };
            ui.label(format!("{} of {}{share}", t.agree[l.index()], t.decisions));
            ui.label(percent(t.levels[l.index()]));
            ui.end_row();
        }
    });
    let note = match t.pending {
        0 => "Win chance lost: added up over your decisions, for your choices and for what the level would have chosen.",
        _ => "Still simulating the last decisions.",
    };
    ui.label(RichText::new(note).small());
}
