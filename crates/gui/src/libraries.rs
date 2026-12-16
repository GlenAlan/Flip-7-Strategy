//! The strategy libraries, one for each number of players. They are loaded from
//! `sim-cache/`, or built on first use (shared with the `sim` command line tool).

use std::collections::HashMap;
use std::path::Path;
use std::sync::mpsc::{Receiver, TryRecvError, channel};
use std::sync::{Arc, Mutex, MutexGuard};

use eframe::egui::{self, RichText, Ui};
use sim_gpu::GpuSim;
use sim_strategies::{Library, Runner};

use crate::text::BAD;

/// The graphics card, opened on first use; or why it can't be used.
#[derive(Clone, Default)]
pub struct Gpu(Arc<Mutex<Option<Result<GpuSim, String>>>>);

impl Gpu {
    /// Hold the graphics card; it is `Some` after this.
    pub fn open(&self) -> MutexGuard<'_, Option<Result<GpuSim, String>>> {
        let mut slot = self.0.lock().expect("gpu lock");
        slot.get_or_insert_with(GpuSim::new);
        slot
    }
}

#[derive(Default)]
pub struct Libraries {
    ready: HashMap<usize, Library>,
    loading: Option<(usize, Receiver<Result<Library, String>>)>,
    /// What the building has reported so far.
    log: Arc<Mutex<Vec<String>>>,
    failed: HashMap<usize, String>,
    pub gpu: Gpu,
}

impl Libraries {
    pub fn get(&self, players: usize) -> Option<&Library> {
        self.ready.get(&players)
    }

    /// The library can't be had, until [`Self::retry`].
    pub fn failed(&self, players: usize) -> bool {
        self.failed.contains_key(&players)
    }

    pub fn retry(&mut self, players: usize) {
        self.failed.remove(&players);
    }

    /// Load or build the library in the background, one at a time.
    pub fn want(&mut self, players: usize, ctx: &egui::Context) {
        if self.ready.contains_key(&players) || self.failed(players) || self.loading.is_some() {
            return;
        }
        let (tx, rx) = channel();
        let (gpu, log, ctx) = (self.gpu.clone(), self.log.clone(), ctx.clone());
        log.lock().expect("log lock").clear();
        std::thread::spawn(move || {
            let root = Path::new("sim-cache");
            // Only building needs the graphics card.
            let lib = Library::load(&Library::cache_dir(root, players), players).or_else(|_| {
                let slot = gpu.open();
                let runner = slot.as_ref().and_then(|g| g.as_ref().ok()).map_or(Runner::Cpu, Runner::Gpu);
                let mut push = |m: &str| {
                    log.lock().expect("log lock").push(m.trim().to_string());
                    ctx.request_repaint();
                };
                Library::load_or_build(players, root, runner, &mut push)
            });
            let _ = tx.send(lib.map_err(|e| e.to_string()));
            ctx.request_repaint();
        });
        self.loading = Some((players, rx));
    }

    /// Take in a library that has arrived.
    pub fn update(&mut self) {
        let Some((players, rx)) = &self.loading else { return };
        let players = *players;
        let result = match rx.try_recv() {
            Err(TryRecvError::Empty) => return,
            Err(TryRecvError::Disconnected) => Err("building it stopped with an error".into()),
            Ok(r) => r,
        };
        self.loading = None;
        match result {
            Ok(lib) => drop(self.ready.insert(players, lib)),
            Err(e) => drop(self.failed.insert(players, e)),
        }
    }

    /// The state of a library that is needed but not there yet.
    pub fn status(&mut self, ui: &mut Ui, players: usize) {
        if self.ready.contains_key(&players) {
            return;
        }
        if let Some(e) = self.failed.get(&players) {
            ui.label(RichText::new(format!("No strategy library for {players} players: {e}")).color(BAD));
            if ui.button("Try again").clicked() {
                self.retry(players);
            }
            return;
        }
        ui.horizontal_wrapped(|ui| {
            ui.spinner();
            ui.label(format!("Loading the strategy library for {players} players (built on first use, under a minute)"));
        });
        for line in self.log.lock().expect("log lock").iter() {
            ui.label(RichText::new(line).small());
        }
    }
}
