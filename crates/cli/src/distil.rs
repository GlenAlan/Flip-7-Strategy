//! Where the strategy card loses to the best computer strategy, and simple rules fitted
//! to the best strategy's choices.
//!
//! sim gap    [--players 4] [--cpu-games 100000] [--seed 7] [--forward 1]
//! sim distil [--players 4] [--games 200000] [--seed 11]   record the best strategy's decisions
//! sim trees  [--players 4] [--field optimal|card] [--dir DIR] [--games 500000] [--seed 7]
//!            play the trees fitted by tools/distil.py (default: the four-player trees)
//!
//! Each takes [--base card|final|advanced|advanced+]: start from the four-player card without
//! E3 (the default), the paper's heuristic (the intermediate level), the advanced level, or the advanced level with the 8-12 count
//! and the endgame chart. `sim gap` from a level also splits the decisions near the end by
//! situation.

use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use sim_engine::{Config, StrategySpec};
use sim_strategies::distil::{FEATURES, Hybrid, ROW, Tree, TreeStrategy, parts, record};
use sim_strategies::levels::{END_CHART, advanced, advanced_plus, intermediate};
use sim_strategies::{AnyStrategy, Library, Runner, Smart, rotated_share};

use crate::solved::four_player_card;
use crate::{cache_root, library, open_gpu, opt, runner, share_row};

/// The best computer strategy, as in the comparison tables.
fn best(lib: &Library) -> Smart {
    lib.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods().with_rollouts(lib.rollouts(8000, 50))
}

/// `--base`: the strategy to start from, its name, and the suffix of its data folder.
fn base(o: &HashMap<String, String>, players: usize) -> (AnyStrategy, &'static str, &'static str) {
    match o.get("base").map_or("card", String::as_str) {
        "card" => (StrategySpec::Param(four_player_card()).into(), "The card", ""),
        "final" => (StrategySpec::Param(intermediate(players)).into(), "The heuristic", "-final"),
        "advanced" => (advanced(players).into(), "The advanced level", "-advanced"),
        "advanced+" => (advanced_plus(players).with_end(END_CHART).into(), "Advanced, 8-12 count and chart", "-advanced-plus"),
        b => panic!("--base {b}: use card, final, advanced or advanced+"),
    }
}

fn dir(o: &HashMap<String, String>, players: usize) -> PathBuf {
    cache_root(o).join("distil").join(format!("p{players}{}", base(o, players).2))
}

/// The card with the best strategy taking over one kind of decision at a time, and the
/// best strategy with the card taking one back, all on the same deals.
pub fn gap(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "cpu-games", 100_000u64);
    let seed = opt(o, "seed", 7u32);
    // --forward 1: only the card with the best strategy's parts added (skips the three
    // slow rows that take parts away from the best strategy).
    let forward = opt(o, "forward", 0u8) == 1;
    let cfg = Config::new(players);
    let gpu = open_gpu(o);
    let lib = library(o, players, runner(&gpu));
    let field = lib.baseline();
    let (card, name, suffix) = base(o, players);
    let expert = best(&lib);
    use parts::*;
    // Gifts of a spare Second Chance count as targets only when all of them are taken
    // together ("ALL & !targets" keeps the best strategy's gifts, as first measured).
    let targets = FREEZE | FLIP_THREE;
    let mut rows: Vec<(u8, &str)> = vec![
        (0, name),
        (HIT, "  + best strategy's hit/stay away from the end"),
        (HIT_END, "  + best strategy's hit/stay near the end"),
        (FREEZE, "  + best strategy's Freeze targets"),
        (FLIP_THREE, "  + best strategy's Flip Three targets"),
        (HIT | HIT_END, "  + best strategy's hit/stay everywhere"),
        (targets, "  + best strategy's targets"),
        (ALL, "The best strategy"),
    ];
    if !suffix.is_empty() {
        rows.extend([
            (END_BANK, "  + near the end, banking now reaches the target"),
            (END_PASSED, "  + near the end, only an opponent is there"),
            (END_LEAD, "  + near the end, nobody is, you lead or are level"),
            (END_TRAIL, "  + near the end, nobody is, you are behind"),
        ]);
    }
    if !forward {
        rows.extend([
            (ALL & !HIT, "  with the card's hit/stay away from the end"),
            (ALL & !HIT_END, "  with the card's hit/stay near the end"),
            (ALL & !targets, "  with the card's targets"),
        ]);
    }
    println!("{players} players, one seat against {} x the optimal table, same deals for every row ({games} games per seat)", players - 1);
    println!("near the end = someone's projected total within {} of the target\n", Hybrid::new(card.clone(), expert.clone(), 0).within);
    let mut first = None;
    for (mask, name) in rows {
        let t = Instant::now();
        let s: AnyStrategy = Hybrid::new(card.clone(), expert.clone(), mask).into();
        let share = rotated_share(Runner::Cpu, cfg, &s, &field, seed, games);
        let b = *first.get_or_insert(share);
        share_row(name, share, games * players as u64, players, &format!("CPU {:.0?}  vs base {:+.2}", t.elapsed(), 100.0 * (share - b)));
    }
}

/// Record the best strategy's Hit/Stay decisions with their features.
pub fn distil(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 200_000u64);
    let seed = opt(o, "seed", 11u32);
    let cfg = Config::new(players);
    let gpu = open_gpu(o);
    let lib = library(o, players, runner(&gpu));
    let t = Instant::now();
    let rows = record(cfg, &best(&lib), &lib.baseline(), &base(o, players).0, seed, games);
    let n = rows.len() / ROW;
    let d = dir(o, players);
    std::fs::create_dir_all(&d).expect("cannot create the distil folder");
    let bytes: Vec<u8> = rows.iter().flat_map(|v| v.to_le_bytes()).collect();
    std::fs::write(d.join("data.f32"), bytes).expect("cannot write data.f32");
    let cols: Vec<&str> = FEATURES.iter().copied().chain(["best_hit", "margin"]).collect();
    std::fs::write(d.join("columns.txt"), cols.join("\n") + "\n").expect("cannot write columns.txt");
    std::fs::write(d.join("games.txt"), format!("{games}\n")).expect("cannot write games.txt");
    let hits = rows.as_chunks::<ROW>().0.iter().filter(|r| r[ROW - 2] == 1.0).count();
    println!(
        "{n} decisions from {games} games ({:.1} per game, {:.1}% hit) in {:.0?}; written to {}",
        n as f64 / games as f64,
        100.0 * hits as f64 / n.max(1) as f64,
        t.elapsed(),
        d.display()
    );
}

/// Play every `*.tree` in the folder (and the card, on the same deals).
pub fn trees(o: &HashMap<String, String>) {
    let players = opt(o, "players", 4usize);
    let games = opt(o, "games", 500_000u64);
    let seed = opt(o, "seed", 7u32);
    let cfg = Config::new(players);
    let gpu = open_gpu(o);
    let lib = library(o, players, runner(&gpu));
    let (card, name, _) = base(o, players);
    // --field card: against a table of card players instead of the optimal table.
    let card_field = o.get("field").is_some_and(|f| f == "card");
    let field: AnyStrategy = if card_field { StrategySpec::Param(four_player_card()).into() } else { lib.baseline() };
    let folder = o.get("dir").map(PathBuf::from).unwrap_or_else(|| dir(o, 4).join("trees"));
    let mut files: Vec<PathBuf> = std::fs::read_dir(&folder)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", folder.display()))
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "tree"))
        .collect();
    files.sort();
    let opponents = if card_field { "the card" } else { "the optimal table" };
    println!("{players} players, one seat against {} x {opponents}, same deals for every row ({games} games per seat)\n", players - 1);
    let first = rotated_share(Runner::Cpu, cfg, &card, &field, seed, games);
    share_row(name, first, games * players as u64, players, "CPU");
    for f in files {
        let name = f.file_stem().unwrap().to_string_lossy().to_string();
        let text = std::fs::read_to_string(&f).expect("cannot read tree");
        let tree = match Tree::parse(&text) {
            Ok(t) => t,
            Err(e) => {
                println!("  {name}: {e}");
                continue;
            }
        };
        let leaves = tree.leaves();
        let s: AnyStrategy = TreeStrategy { name: name.clone(), tree: Arc::new(tree), card: card.clone() }.into();
        let t = Instant::now();
        let share = rotated_share(Runner::Cpu, cfg, &s, &field, seed, games);
        share_row(&name, share, games * players as u64, players, &format!("CPU {:.0?}  {leaves} leaves  vs base {:+.2}", t.elapsed(), 100.0 * (share - first)));
    }
}
