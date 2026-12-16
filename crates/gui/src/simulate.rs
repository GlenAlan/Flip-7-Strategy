//! The Simulate tab of the side panel: many games in the background, and how often each
//! player won.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use eframe::egui::{self, DragValue, ProgressBar, RichText, ScrollArea, Ui};
use sim_engine::{Config, SeatStats, Stats, StrategySpec, run_parallel};
use sim_strategies::{AnyStrategy, win_share};

use crate::game::Training;
use crate::libraries::{Gpu, Libraries};
use crate::players::{self, Player, Setup};
use crate::side;
use crate::text::{percent, thousands};
use crate::trainer::Levels;

/// One simulation, running or finished. Dropping it ends it.
struct Run {
    /// The players, as they were when it started.
    who: Vec<String>,
    games: u64,
    seed: u32,
    progress: Arc<Mutex<Progress>>,
    stop: Arc<AtomicBool>,
}

#[derive(Clone)]
struct Progress {
    stats: Stats,
    secs: f64,
    /// What it runs on.
    device: String,
    done: bool,
}

pub struct Simulations {
    games: u64,
    /// Separate from the seed of the game on show.
    seed: u32,
    gpu: bool,
    runs: Vec<Run>,
    /// Asked for, but the library is not there yet.
    wanted: bool,
}

/// Marks the simulation as done however its thread ends.
struct Finish<'a>(&'a Mutex<Progress>, &'a egui::Context);

impl Drop for Finish<'_> {
    fn drop(&mut self) {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).done = true;
        self.1.request_repaint();
    }
}

impl Run {
    fn start(who: Vec<String>, players: Vec<AnyStrategy>, seed: u32, games: u64, gpu: Option<Gpu>, ctx: &egui::Context) -> Run {
        let cfg = Config::new(players.len());
        let progress = Arc::new(Mutex::new(Progress { stats: Stats::new(cfg.n()), secs: 0.0, device: String::new(), done: false }));
        let stop = Arc::new(AtomicBool::new(false));
        let run = Run { who, games, seed, progress: progress.clone(), stop: stop.clone() };
        let ctx = ctx.clone();
        std::thread::spawn(move || {
            let _finish = Finish(&progress, &ctx);
            // One thread is left for the window.
            let threads = std::thread::available_parallelism().map_or(1, |n| n.get().saturating_sub(1).max(1));
            let specs: Option<Vec<StrategySpec>> = players.iter().map(|s| s.gpu_spec().cloned()).collect();
            let slot = gpu.as_ref().filter(|_| specs.is_some()).map(Gpu::open);
            let (card, device) = match slot.as_ref().and_then(|s| s.as_ref()) {
                Some(Ok(g)) => (Some(g), g.adapter_name()),
                Some(Err(e)) => (None, format!("the processor (the graphics card can't be used: {e})")),
                None if gpu.is_some() => (None, "the processor (the graphics card can't play all of these strategies)".into()),
                None => (None, "the processor".into()),
            };
            progress.lock().expect("progress lock").device = device;
            let start = Instant::now();
            let mut played = 0;
            // A few at first, then as many at a time as take about a third of a second.
            let mut batch = if card.is_some() { 100_000 } else { threads as u64 };
            while played < games && !stop.load(Ordering::Relaxed) {
                let (t, count) = (Instant::now(), batch.min(games - played));
                let part = match (card, &specs) {
                    (Some(g), Some(specs)) => g.run(cfg, specs, seed, played, count),
                    _ => run_parallel(cfg, &players, seed, played, count, threads),
                };
                played += count;
                let growth = (0.33 / t.elapsed().as_secs_f64().max(0.001)).clamp(0.25, 4.0);
                batch = ((batch as f64 * growth) as u64).max(threads as u64);
                let mut p = progress.lock().expect("progress lock");
                p.stats.merge(&part);
                p.secs = start.elapsed().as_secs_f64();
                drop(p);
                ctx.request_repaint();
            }
        });
        run
    }

    fn now(&self) -> Progress {
        self.progress.lock().unwrap_or_else(|e| e.into_inner()).clone()
    }

    fn stop(&self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

impl Drop for Run {
    fn drop(&mut self) {
        self.stop();
    }
}

impl Simulations {
    pub fn new() -> Self {
        Simulations { games: 1_000_000, seed: 1, gpu: true, runs: Vec::new(), wanted: false }
    }

    fn running(&self) -> bool {
        self.runs.last().is_some_and(|r| !r.now().done)
    }

    /// Start the simulation asked for, once the library it needs is there.
    pub fn update(&mut self, s: &Setup, t: &Training, libraries: &Libraries, ctx: &egui::Context) {
        if !self.wanted {
            return;
        }
        if s.needs_library() && libraries.failed(s.players) {
            self.wanted = false;
            return;
        }
        let levels = Levels::new(s.players, t.chart);
        let Some(players) = players::strategies(s.table(), t.level, &levels, libraries.get(s.players)) else { return };
        self.wanted = false;
        let who = s.table().iter().map(|&p| name(p, t)).collect();
        self.runs.push(Run::start(who, players, self.seed, self.games, self.gpu.then(|| libraries.gpu.clone()), ctx));
    }

    pub fn ui(&mut self, ui: &mut Ui, s: &Setup, t: &mut Training, libraries: &mut Libraries) {
        ScrollArea::vertical().auto_shrink([false, false]).show(ui, |ui| {
            let who: Vec<String> = s.table().iter().map(|&p| name(p, t)).collect();
            ui.label(format!("Plays many games with the players of the Players tab: {}.", who.join("; ")));
            if s.table().contains(&Player::You) {
                side::level(ui, t);
            }
            ui.checkbox(&mut self.gpu, "Use the graphics card if it can play them all");
            let busy = self.running() || self.wanted;
            ui.horizontal(|ui| {
                let games = DragValue::new(&mut self.games).speed(10_000).range(1_000..=1_000_000_000u64).suffix(" games");
                ui.add(games.custom_formatter(|n, _| thousands(n as u64)).custom_parser(|s| s.replace([',', ' '], "").parse().ok()));
                ui.label("seed");
                ui.add(DragValue::new(&mut self.seed)).on_hover_text("The same seed gives the same games. Change it for an independent run.");
            });
            ui.horizontal(|ui| {
                if ui.add_enabled(!busy, egui::Button::new("Simulate")).clicked() {
                    libraries.retry(s.players);
                    self.wanted = true;
                    ui.ctx().request_repaint();
                }
                if ui.add_enabled(busy, egui::Button::new("Stop")).clicked() {
                    self.wanted = false;
                    self.runs.iter().for_each(Run::stop);
                }
            });
            if s.needs_library() {
                libraries.status(ui, s.players);
            }
            for (k, r) in self.runs.iter().enumerate().rev() {
                ui.add_space(6.0);
                ui.separator();
                results(ui, r, k);
            }
            if !self.runs.is_empty() {
                ui.add_space(6.0);
                ui.label(RichText::new("A tie counts as half a game won. The true value is within the +/- 95% of the time.").small());
            }
        });
    }
}

/// You are played by your level.
fn name(p: Player, t: &Training) -> String {
    match p {
        Player::You => format!("You ({}{})", t.level.name(), if t.chart { " + endgame chart" } else { "" }),
        p => p.name(),
    }
}

/// Twice the standard error of the share of games won (a tie counts half).
fn error(s: &SeatStats, games: u64) -> f64 {
    let n = games.max(1) as f64;
    let share = (s.wins as f64 + 0.5 * s.ties as f64) / n;
    let square = (s.wins as f64 + 0.25 * s.ties as f64) / n;
    2.0 * ((square - share * share).max(0.0) / n).sqrt()
}

fn results(ui: &mut Ui, r: &Run, k: usize) {
    let Progress { stats, secs, device, done } = r.now();
    let count = if stats.games == r.games { thousands(r.games) } else { format!("{} of {}", thousands(stats.games), thousands(r.games)) };
    ui.horizontal(|ui| {
        ui.label(RichText::new(format!("{count} games, seed {}", r.seed)).strong());
        if !done {
            ui.spinner();
        } else if stats.games < r.games {
            ui.label("stopped");
        }
    });
    if stats.games == 0 {
        return;
    }
    let games = stats.games as f64;
    let rounds = stats.rounds.max(1) as f64;
    let speed = thousands((games / secs.max(1e-6)) as u64);
    ui.label(format!("{secs:.1} s, {speed} games a second, on {device}. {:.1} rounds a game.", rounds / games));
    if stats.capped > 0 {
        ui.label(format!("{} games were stopped because they took too many rounds.", thousands(stats.capped)));
    }
    egui::Grid::new(("run", k)).striped(true).spacing([8.0, 4.0]).show(ui, |ui| {
        for h in ["seat", "player", "games won"] {
            ui.label(RichText::new(h).strong());
        }
        ui.end_row();
        for (i, (who, seat)) in r.who.iter().zip(&stats.seats).enumerate() {
            let share = win_share(&stats, i);
            ui.label(i.to_string());
            ui.allocate_ui_with_layout(egui::vec2(132.0, 18.0), egui::Layout::left_to_right(egui::Align::Center), |ui| {
                ui.set_min_width(132.0);
                ui.add(egui::Label::new(who).truncate());
            });
            let text = format!("{:.2}% +/- {:.2}%", 100.0 * share, 100.0 * error(seat, stats.games));
            ui.add(ProgressBar::new(share as f32).desired_width(130.0).text(text));
            ui.end_row();
        }
    });
    egui::CollapsingHeader::new("Points, busts and ties").id_salt(("more", k)).show(ui, |ui| {
        egui::Grid::new(("details", k)).striped(true).spacing([10.0, 4.0]).show(ui, |ui| {
            for h in ["seat", "points", "busts", "sevens", "ties"] {
                ui.label(RichText::new(h).strong());
            }
            ui.end_row();
            for (i, seat) in stats.seats.iter().enumerate() {
                ui.label(i.to_string());
                ui.label(format!("{:.2}", seat.points as f64 / rounds));
                ui.label(percent(seat.busts as f64 / rounds));
                ui.label(percent(seat.sevens as f64 / rounds));
                ui.label(percent(seat.ties as f64 / games));
                ui.end_row();
            }
        });
        ui.label(RichText::new("Points, busts and sevens (seven numbers) a round; ties a game.").small());
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trainer::Level;

    fn table() -> Vec<AnyStrategy> {
        let s = Setup::new();
        players::strategies(s.table(), Level::Intermediate, &Levels::new(s.players, false), None).expect("needs no library")
    }

    fn wait(run: &Run) -> Progress {
        let start = Instant::now();
        while !run.now().done {
            assert!(start.elapsed().as_secs() < 60, "the simulation stalled");
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        run.now()
    }

    /// In growing batches, the games are the same as in one go.
    #[test]
    fn a_simulation_plays_every_game_once() {
        let run = Run::start(Vec::new(), table(), 7, 5_000, None, &egui::Context::default());
        assert_eq!(wait(&run).stats, run_parallel(Config::new(4), &table(), 7, 0, 5_000, 0));
    }

    #[test]
    fn a_simulation_can_be_stopped() {
        let run = Run::start(Vec::new(), table(), 7, u64::MAX, None, &egui::Context::default());
        run.stop();
        assert!(wait(&run).stats.games < u64::MAX);
    }

    #[test]
    fn the_error_is_that_of_the_share() {
        // Half of 10,000 games won: the standard error is 0.5%.
        let s = SeatStats { wins: 5_000, ..Default::default() };
        assert!((error(&s, 10_000) - 0.01).abs() < 1e-9);
        // Only ties: no spread.
        assert_eq!(error(&SeatStats { ties: 10, ..Default::default() }, 10), 0.0);
    }
}
