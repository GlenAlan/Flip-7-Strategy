//! The window: the game, the side panel with its three tabs, and what is loaded for them.

use eframe::egui::{self, Button, Key, Ui};

use crate::cards::Anim;
use crate::game::{Game, Training};
use crate::libraries::Libraries;
use crate::players::Setup;
use crate::simulate::Simulations;
use crate::{cards, scores, setup, side, table};

#[derive(Clone, Copy, PartialEq)]
pub enum Tab {
    Game,
    Players,
    Simulate,
}

pub struct App {
    pub tab: Tab,
    pub setup: Setup,
    pub training: Training,
    pub game: Option<Game>,
    /// The number of the last game.
    number: u64,
    /// A game asked for, which may have to wait for the library it needs.
    wanted: Option<u64>,
    libraries: Libraries,
    simulations: Simulations,
    side: side::Page,
    anim: Anim,
    /// Seconds since anything last moved.
    still: f32,
}

/// Stock egui, but dark, with a bold font for the cards and scroll bars that can be seen.
pub fn style(ctx: &egui::Context) {
    cards::fonts(ctx);
    ctx.set_theme(egui::Theme::Dark);
    ctx.all_styles_mut(|s| {
        s.spacing.scroll = egui::style::ScrollStyle::thin();
        // Else the lists of strategies are never higher than 400.
        s.spacing.default_area_size.y = 1000.0;
    });
}

impl App {
    pub fn new() -> Self {
        App {
            tab: Tab::Game,
            setup: Setup::new(),
            training: Training::new(),
            game: None,
            number: 1,
            wanted: Some(1),
            libraries: Libraries::default(),
            simulations: Simulations::new(),
            side: side::Page::Log,
            anim: Anim::default(),
            still: 0.0,
        }
    }

    /// Play game `number` with the players of the setup, once their library is there.
    pub fn play(&mut self, number: u64) {
        self.wanted = Some(number);
        self.tab = Tab::Game;
        self.libraries.retry(self.setup.players);
    }

    fn start_wanted(&mut self, ctx: &egui::Context) {
        let Some(number) = self.wanted else { return };
        if let Some(g) = Game::start(&self.setup, number, &self.training, self.libraries.get(self.setup.players), ctx) {
            self.game = Some(g);
            self.anim = Anim::default();
            self.number = number;
            self.wanted = None;
        }
    }

    pub fn show(&mut self, ui: &mut Ui) {
        let ctx = ui.ctx().clone();
        egui::Panel::top("controls").show(ui, |ui| ui.horizontal_wrapped(|ui| self.controls(ui)));
        self.libraries.update();
        if self.setup.needs_library() {
            self.libraries.want(self.setup.players, &ctx);
        }
        self.start_wanted(&ctx);
        self.simulations.update(&self.setup, &self.training, &self.libraries, &ctx);
        if self.wanted.is_some() {
            egui::Panel::top("library").show(ui, |ui| self.libraries.status(ui, self.setup.players));
        }
        let dt = ui.input(|i| i.stable_dt).min(0.1);
        let moving = self.game.as_mut().is_some_and(|g| {
            g.set_chart(self.training.chart);
            g.update(dt, &self.training)
        });
        egui::Panel::right("side").default_size(340.0).show(ui, |ui| self.side(ui));
        let answered = self.table(ui, dt);
        // Keep drawing until the last cards have settled.
        let input = ui.input(|i| !i.events.is_empty());
        self.still = if moving || input || answered { 0.0 } else { self.still + dt };
        if self.still < 1.0 {
            ctx.request_repaint();
        }
    }

    fn side(&mut self, ui: &mut Ui) {
        ui.add_space(4.0);
        ui.horizontal(|ui| {
            ui.selectable_value(&mut self.tab, Tab::Game, "Game");
            ui.selectable_value(&mut self.tab, Tab::Players, "Players");
            ui.selectable_value(&mut self.tab, Tab::Simulate, "Simulate");
        });
        ui.separator();
        match self.tab {
            Tab::Game => {
                if let Some(g) = &mut self.game {
                    side::ui(ui, g, &mut self.training, &mut self.side);
                }
            }
            Tab::Players => {
                let changed = self.game.as_ref().is_some_and(|g| g.seats != self.setup.table());
                if let Some(number) = setup::ui(ui, &mut self.setup, changed, &mut self.number, &mut self.libraries) {
                    self.play(number);
                    ui.ctx().request_repaint();
                }
            }
            Tab::Simulate => self.simulations.ui(ui, &self.setup, &mut self.training, &mut self.libraries),
        }
    }

    /// The game, in the rest of the window. True if you made a choice.
    fn table(&mut self, ui: &mut Ui, dt: f32) -> bool {
        let t = &self.training;
        let Some((g, f)) = self.game.as_mut().and_then(|g| g.view().cloned().map(|f| (g, f))) else {
            egui::CentralPanel::default().show(ui, |_| {});
            return false;
        };
        egui::Panel::bottom("scores").exact_size(scores::height(g.cfg.n())).show(ui, |ui| scores::ui(ui, g, &f));
        let anim = &mut self.anim;
        let answer = egui::CentralPanel::default().show(ui, |ui| table::ui(ui, g, t, &f, anim, dt * t.speed.max(1.0))).inner;
        g.jump = false;
        if let Some(a) = answer {
            g.answer(a);
        }
        answer.is_some()
    }

    fn controls(&mut self, ui: &mut Ui) {
        if ui.button("New game").clicked() {
            self.play(self.number + 1);
        }
        let Some(g) = &mut self.game else { return };
        let free = !ui.ctx().egui_wants_keyboard_input();
        let key = |ui: &Ui, k: Key| free && ui.input(|i| i.key_pressed(k));
        let more = !g.latest();
        let back = g.at > 0;
        if ui.add_enabled(back, Button::new("Step back")).clicked() || (back && key(ui, Key::ArrowLeft)) {
            g.go(g.at - 1);
        }
        if ui.add_enabled(more, Button::new("Step")).clicked() || (more && key(ui, Key::ArrowRight)) {
            g.go(g.at + 1);
        }
        if ui.add_enabled(more, Button::new(if g.playing { "Pause" } else { "Play" })).clicked() {
            g.playing = !g.playing;
        }
        if ui.add_enabled(more, Button::new("Next round")).on_hover_text("Go to the end of the round.").clicked() {
            g.go_round_end();
        }
        if ui.add_enabled(more, Button::new("Latest")).on_hover_text("Go to your next decision, or the end.").clicked() {
            g.go_latest();
        }
        ui.add(egui::Slider::new(&mut self.training.speed, 0.5..=50.0).logarithmic(true).max_decimals(1).text("speed"));
        ui.separator();
        if let Some(f) = g.view() {
            let st = &f.st;
            ui.label(format!(
                "Game {}  |  round {}  |  dealer seat {}  |  draw pile {}  discard {}",
                g.number, st.round, st.dealer, st.deck_len, st.discard_len
            ));
        }
    }
}

impl eframe::App for App {
    fn ui(&mut self, ui: &mut Ui, _: &mut eframe::Frame) {
        self.show(ui);
    }
}
