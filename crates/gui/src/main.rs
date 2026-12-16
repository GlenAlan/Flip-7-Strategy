//! The window of the simulator. You play a seat, or watch strategies play; each of your
//! decisions is compared with a level of the strategy card and priced by simulation (see
//! `trainer`). In the side panel, the Players tab chooses who sits where, and the Simulate
//! tab plays many games with them.

mod app;
mod cards;
mod game;
mod hints;
mod libraries;
mod players;
mod rules;
mod scores;
mod setup;
mod side;
mod simulate;
mod table;
mod text;
mod trainer;

use eframe::egui;

fn main() -> eframe::Result {
    let view = egui::ViewportBuilder::default()
        .with_inner_size([1360.0, 880.0])
        .with_min_inner_size([1000.0, 680.0])
        .with_title("Flip 7 Simulator");
    let options = eframe::NativeOptions { viewport: view, ..Default::default() };
    eframe::run_native(
        "Flip 7 Simulator",
        options,
        Box::new(|cc| {
            app::style(&cc.egui_ctx);
            Ok(Box::new(app::App::new()))
        }),
    )
}
