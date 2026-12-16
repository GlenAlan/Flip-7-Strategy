//! The Players tab of the side panel: who sits where in the next game and in the
//! simulations.

use eframe::egui::{self, DragValue, RichText, ScrollArea, Ui};

use crate::libraries::Libraries;
use crate::players::{MENU, Player, Setup};
use crate::text::YOU;

/// Returns the game to play, if one was asked for. `changed`: the players are not those of
/// the game in progress. `number`: that of the last game.
pub fn ui(ui: &mut Ui, s: &mut Setup, changed: bool, number: &mut u64, libraries: &mut Libraries) -> Option<u64> {
    let mut play = None;
    ScrollArea::vertical().auto_shrink([false, false]).show(ui, |ui| {
        ui.label("For the next game and the simulations.");
        let mut n = s.players;
        if ui.add(egui::Slider::new(&mut n, 2..=Setup::MOST).text("players")).changed() {
            s.set_players(n);
        }
        ui.add_space(4.0);
        seats(ui, s);
        ui.add_space(4.0);
        if let Some(p) = menu(ui, "all", "Set all the others to".into(), None) {
            s.set_others(p);
        }
        ui.add_space(8.0);
        ui.horizontal(|ui| {
            if ui.button("New game with these players").clicked() {
                play = Some(*number + 1);
            }
            if changed {
                ui.label(RichText::new("players changed").weak());
            }
        });
        if s.needs_library() {
            libraries.status(ui, s.players);
        }
        ui.add_space(12.0);
        ui.label(RichText::new("A certain game").strong());
        ui.label("The same seed and game number give the same cards every time.");
        ui.horizontal(|ui| {
            ui.label("seed");
            ui.add(DragValue::new(&mut s.seed));
            ui.label("game");
            ui.add(DragValue::new(number));
            if ui.button("Play this game").clicked() {
                play = Some(*number);
            }
        });
    });
    play
}

fn seats(ui: &mut Ui, s: &mut Setup) {
    egui::Grid::new("seats").striped(true).spacing([8.0, 6.0]).show(ui, |ui| {
        for i in 0..s.players {
            let now = s.seats[i];
            ui.label(format!("seat {i}"));
            let name = RichText::new(now.kind());
            let name = if now == Player::You { name.color(YOU) } else { name };
            if let Some(p) = menu(ui, &format!("seat {i}"), name, Some(now)) {
                s.seat(i, p);
            }
            adjust(ui, &mut s.seats[i]);
            ui.end_row();
        }
    });
}

/// The list of strategies; returns one that was picked, other than `now`. `None`: the list
/// for all the others, so without you.
fn menu(ui: &mut Ui, id: &str, text: RichText, now: Option<Player>) -> Option<Player> {
    let mut picked = None;
    let height = ui.ctx().content_rect().height() * 0.6;
    let list = egui::ComboBox::from_id_salt(id).selected_text(text).width(190.0).height(height).truncate().show_ui(ui, |ui| {
        for (heading, players) in MENU.iter() {
            if !heading.is_empty() {
                ui.add_space(4.0);
                ui.label(RichText::new(*heading).weak());
            }
            for &p in players.iter().filter(|&&p| now.is_some() || p != Player::You) {
                let here = now.is_some_and(|q| p.same_kind(q));
                if ui.selectable_label(here, p.kind()).on_hover_text(p.about()).clicked() && !here {
                    picked = Some(p);
                }
            }
        }
    });
    if let Some(p) = now {
        list.response.on_hover_text(p.about());
    }
    picked
}

/// The number that goes with the strategy, if it has one.
fn adjust(ui: &mut Ui, p: &mut Player) {
    match p {
        Player::StayAt { at, .. } => {
            ui.add(DragValue::new(at).range(5..=60).speed(0.1).prefix("stay at "));
        }
        Player::Random(chance) => {
            let mut whole = *chance * 100.0;
            ui.add(DragValue::new(&mut whole).range(0.0..=100.0).speed(0.5).fixed_decimals(0).prefix("hit ").suffix("%"));
            *chance = whole / 100.0;
        }
        _ => drop(ui.label("")),
    }
}
