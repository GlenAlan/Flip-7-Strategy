//! Everything the GPU-ready strategies need at one player count, built from the solver
//! and from simulation, and cached on disk so it is built once.
//!
//! Build steps (a few seconds to a minute, depending on the player count):
//! 1. Optimal table: the solver's expected-points play for every hand.
//! 2. Hazards and win model: measured from games where everyone plays the optimal table
//!    with sensible targeting (the baseline field).
//! 3. Win-aware tables: one solve per score situation, maximising win chance, with the
//!    measured hazards.
//! 4. Card-counting thresholds: fitted to the exact counting solver's decisions.
//! 5. Tuned rules: a quick parameter search against the baseline field.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use sim_engine::strategy::SELF_FLIP_NAMES;
use sim_engine::{Config, CountThresholds, DecisionTable, ParamStrategy, StrategySpec, TargetRule, Targeting, WinTables};
use sim_solver::{Deck, Hand, Hazards, MAX_POINTS, Objective, solve_with};

use crate::count::DecisionSampler;
use crate::hazard::{HazardMeter, HazardTable};
use crate::search::{SearchOptions, tune};
use crate::smart::Smart;
use crate::winmodel::{WinModel, WinRecorder};
use crate::{AnyStrategy, Both, Runner, observe};

pub const CACHE_VERSION: u32 = 4;
const MAGIC: u32 = 0x4d49_5343;
/// Score buckets of the win-aware tables.
pub const WIN_BUCKET: u32 = 20;

/// The strategies that the library provides.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Random,
    StayAt25,
    Optimal,
    WinAware,
    Counting,
    Tuned,
    Smart,
}

impl Choice {
    pub fn name(self) -> &'static str {
        match self {
            Choice::Random => "Random",
            Choice::StayAt25 => "Stay at 25",
            Choice::Optimal => "Optimal table",
            Choice::WinAware => "Win-aware tables",
            Choice::Counting => "Card counting",
            Choice::Tuned => "Tuned rules",
            Choice::Smart => "Smart solver (CPU)",
        }
    }

    /// Needs a built [`Library`].
    pub fn needs_library(self) -> bool {
        !matches!(self, Choice::Random | Choice::StayAt25)
    }

    /// Runs on the GPU.
    pub fn gpu(self) -> bool {
        self != Choice::Smart
    }
}

pub struct Library {
    pub players: usize,
    /// Expected-points play, no hazards: the classic solver answer.
    pub optimal: Arc<DecisionTable>,
    pub hazards: Arc<HazardTable>,
    pub win_model: Arc<WinModel>,
    pub win_tables: Arc<WinTables>,
    pub count: Arc<CountThresholds>,
    /// Share of the exact solver's decisions the thresholds reproduce.
    pub count_agreement: f64,
    pub tuned: ParamStrategy,
    /// Win share of `tuned` against the baseline field when it was found.
    pub tuned_share: f64,
}

/// Where the rule search starts. Fixed, so that a rebuilt library finds the same tuned rules.
const TUNE_FROM: ParamStrategy = ParamStrategy {
    stay_at: [255, 25, 25, 25, 27, 36],
    sc_hit: true,
    endgame: true,
    chase: true,
    lead: 0,
    adapt: 0,
    push: 0,
    targeting: Targeting::SENSIBLE,
};

impl Library {
    pub fn strategy(&self, c: Choice, hit_chance: f32) -> AnyStrategy {
        let t = Targeting::SENSIBLE;
        match c {
            Choice::Random => StrategySpec::Random { hit_chance }.into(),
            Choice::StayAt25 => StrategySpec::Param(ParamStrategy::default()).into(),
            Choice::Optimal => StrategySpec::Table { table: self.optimal.clone(), targeting: t }.into(),
            Choice::WinAware => StrategySpec::WinTable { tables: self.win_tables.clone(), targeting: t }.into(),
            Choice::Counting => StrategySpec::Count { thresholds: self.count.clone(), targeting: t }.into(),
            Choice::Tuned => StrategySpec::Param(self.tuned).into(),
            Choice::Smart => {
                self.smart(true, true, true, true).with_self_flip(0.5).with_exact_mods().with_rollouts(self.rollouts(8000, 50)).into()
            }
        }
    }

    /// The field strategies are measured against: optimal table, sensible targeting.
    pub fn baseline(&self) -> AnyStrategy {
        self.strategy(Choice::Optimal, 0.5)
    }

    pub fn smart(&self, counting: bool, hazards: bool, win: bool, targets: bool) -> Smart {
        Smart::new(counting, hazards.then(|| self.hazards.clone()), win.then(|| self.win_model.clone()), targets)
    }

    /// Endgame rollouts against this library's field, playing on with the tuned rules.
    pub fn rollouts(&self, games: u32, within: u32) -> crate::smart::Rollouts {
        crate::smart::Rollouts {
            field: StrategySpec::Table { table: self.optimal.clone(), targeting: Targeting::SENSIBLE },
            me: StrategySpec::Param(self.tuned),
            games,
            within,
        }
    }

    pub fn cache_dir(root: &Path, players: usize) -> PathBuf {
        root.join(format!("v{CACHE_VERSION}")).join(format!("p{players}"))
    }

    /// Load from `root` (see [`Self::cache_dir`]), or build and save.
    pub fn load_or_build(players: usize, root: &Path, runner: Runner, log: &mut dyn FnMut(&str)) -> io::Result<Library> {
        let dir = Self::cache_dir(root, players);
        if let Ok(lib) = Self::load(&dir, players) {
            log(&format!("loaded strategy library from {}", dir.display()));
            return Ok(lib);
        }
        log(&format!("building strategy library for {players} players (cached in {})", dir.display()));
        let lib = Self::build(players, runner, log);
        lib.save(&dir)?;
        Ok(lib)
    }

    pub fn build(players: usize, runner: Runner, log: &mut dyn FnMut(&str)) -> Library {
        let cfg = Config::new(players);
        let n = players as u64;
        let t = Instant::now();
        let optimal = Arc::new(optimal_table(cfg.decks));
        log(&format!("  optimal table solved ({:.1?})", t.elapsed()));

        let t = Instant::now();
        let baseline: AnyStrategy = StrategySpec::Table { table: optimal.clone(), targeting: Targeting::SENSIBLE }.into();
        let games = (4_000_000 / n).clamp(100_000, 1_000_000);
        let field = vec![baseline.clone(); players];
        let Both(meter, rec) =
            observe(cfg, &field, 0x5eed_0001, 0, games, || Both(HazardMeter::default(), WinRecorder::new(cfg.target)));
        let hazards = Arc::new(meter.table(players));
        let win_model = Arc::new(WinModel::from_recorder(&rec, players));
        log(&format!("  hazards and win model measured over {games} games ({:.1?})", t.elapsed()));

        let t = Instant::now();
        let win_tables = Arc::new(build_win_tables(&win_model, hazards.average, cfg.decks));
        log(&format!("  {} win-aware tables solved ({:.1?})", win_tables.na * win_tables.nb, t.elapsed()));

        let t = Instant::now();
        let (count, count_agreement, samples) = fit_count(cfg, hazards.clone(), (200_000 / n).clamp(5_000, 50_000));
        log(&format!(
            "  counting thresholds fitted to {samples} solver decisions, {:.1}% agreement ({:.1?})",
            count_agreement * 100.0,
            t.elapsed()
        ));

        let t = Instant::now();
        let (tuned, tuned_share) = tune(runner, cfg, TUNE_FROM, &baseline, &SearchOptions::quick(runner), &mut |_| {});
        log(&format!(
            "  tuned rules: {} ({:.2}% win share vs baseline, {:.1?})",
            format_param(&tuned),
            tuned_share * 100.0,
            t.elapsed()
        ));
        Library { players, optimal, hazards, win_model, win_tables, count: Arc::new(count), count_agreement, tuned, tuned_share }
    }

    pub fn save(&self, dir: &Path) -> io::Result<()> {
        fs::create_dir_all(dir)?;
        write_words(&dir.join("optimal.bin"), &self.optimal.bits)?;
        let w = &self.win_tables;
        write_words(&dir.join("win_tables.bin"), &[&[w.bucket, w.na, w.nb][..], &w.bits].concat())?;
        write_words(&dir.join("count.bin"), &self.count.theta)?;
        let m = &self.win_model;
        let mut words = vec![m.target, m.players as u32, m.cells as u32];
        for v in &m.p {
            let b = v.to_bits();
            words.extend([b as u32, (b >> 32) as u32]);
        }
        write_words(&dir.join("win_model.bin"), &words)?;
        fs::write(dir.join("meta.txt"), self.meta())
    }

    fn meta(&self) -> String {
        let h = &self.hazards;
        let mut s = format!("players {}\nhazard_intervals {}\n", self.players, h.intervals);
        s += &format!("hazard_average {} {}\n", h.average.stop, h.average.flip_three);
        for z in &h.by_active {
            s += &format!("hazard {} {}\n", z.stop, z.flip_three);
        }
        s += &format!("count_agreement {}\ntuned {}\ntuned_share {}\n", self.count_agreement, format_param(&self.tuned), self.tuned_share);
        s
    }

    pub fn load(dir: &Path, players: usize) -> io::Result<Library> {
        let bad = |what: &str| io::Error::new(io::ErrorKind::InvalidData, format!("bad cache: {what}"));
        let text = fs::read_to_string(dir.join("meta.txt"))?;
        let (mut by_active, mut average, mut intervals) = (Vec::new(), Hazards::default(), 0);
        let (mut count_agreement, mut tuned, mut tuned_share, mut p) = (0.0, None, 0.0, 0);
        for line in text.lines() {
            let (key, rest) = line.split_once(' ').unwrap_or((line, ""));
            let nums: Vec<f64> = rest.split_whitespace().filter_map(|v| v.parse().ok()).collect();
            let hz = || Hazards { stop: nums.first().copied().unwrap_or(0.0), flip_three: nums.get(1).copied().unwrap_or(0.0) };
            match key {
                "players" => p = nums.first().copied().unwrap_or(0.0) as usize,
                "hazard_intervals" => intervals = nums.first().copied().unwrap_or(0.0) as u64,
                "hazard_average" => average = hz(),
                "hazard" => by_active.push(hz()),
                "count_agreement" => count_agreement = nums.first().copied().unwrap_or(0.0),
                "tuned" => tuned = parse_param(rest),
                "tuned_share" => tuned_share = nums.first().copied().unwrap_or(0.0),
                _ => {}
            }
        }
        if p != players || by_active.len() != players {
            return Err(bad("player count"));
        }
        let tuned = tuned.ok_or_else(|| bad("tuned"))?;
        let optimal = read_words(&dir.join("optimal.bin"))?;
        let wt = read_words(&dir.join("win_tables.bin"))?;
        let theta = read_words(&dir.join("count.bin"))?;
        let wm = read_words(&dir.join("win_model.bin"))?;
        if optimal.len() != sim_engine::strategy::TABLE_WORDS || wt.len() < 3 || wm.len() < 3 {
            return Err(bad("sizes"));
        }
        let win_tables = WinTables { bucket: wt[0], na: wt[1], nb: wt[2], bits: wt[3..].to_vec() };
        if win_tables.bits.len() != (win_tables.na * win_tables.nb) as usize * sim_engine::strategy::TABLE_WORDS {
            return Err(bad("win tables"));
        }
        let cells = wm[2] as usize;
        let pv: Vec<f64> = wm[3..].as_chunks::<2>().0.iter().map(|c| f64::from_bits(c[0] as u64 | (c[1] as u64) << 32)).collect();
        if pv.len() != cells * cells || theta.len() != sim_engine::strategy::COUNT_K * sim_engine::strategy::COUNT_S {
            return Err(bad("model sizes"));
        }
        Ok(Library {
            players,
            optimal: Arc::new(DecisionTable { bits: optimal }),
            hazards: Arc::new(HazardTable { by_active, average, intervals }),
            win_model: Arc::new(WinModel { target: wm[0], players: wm[1] as usize, cells, p: pv }),
            win_tables: Arc::new(win_tables),
            count: Arc::new(CountThresholds { theta }),
            count_agreement,
            tuned,
            tuned_share,
        })
    }

    /// Human-readable summary.
    pub fn report(&self) -> String {
        let m = &self.win_model;
        let mut s = format!("strategy library, {} players\n", self.players);
        s += &self.hazards.report();
        s += "win chance after a round (rows: your total, columns: best opponent):\n      ";
        let pts = [0u32, 50, 100, 150, 180, 195];
        for b in pts {
            s += &format!("{b:>6}");
        }
        s += "\n";
        for a in pts {
            s += &format!("{a:>6}");
            for b in pts {
                s += &format!("{:>5.0}%", m.value(a as f64, b as f64) * 100.0);
            }
            s += "\n";
        }
        s += &format!(
            "win-aware tables: {} x {} score situations, {}-point buckets\n",
            self.win_tables.na, self.win_tables.nb, self.win_tables.bucket
        );
        s += &format!("counting thresholds reproduce {:.1}% of exact counting decisions\n", self.count_agreement * 100.0);
        s += &format!("tuned rules: {} ({:.2}% vs baseline)\n", format_param(&self.tuned), self.tuned_share * 100.0);
        s
    }
}

/// Expected-points decision table for `decks` decks.
pub fn optimal_table(decks: u8) -> DecisionTable {
    DecisionTable { bits: solve_with(Hand::default(), Deck::for_decks(decks), &Objective::points()).decision_bits() }
}

/// One win-maximising decision table per (your total, best opponent) bucket.
pub fn build_win_tables(model: &WinModel, hazards: Hazards, decks: u8) -> WinTables {
    let na = model.target.div_ceil(WIN_BUCKET);
    let nb = na + 3;
    let mut bits = Vec::with_capacity((na * nb) as usize * sim_engine::strategy::TABLE_WORDS);
    for i in 0..na {
        for j in 0..nb {
            let (mine, other) = ((i * WIN_BUCKET + WIN_BUCKET / 2) as f64, (j * WIN_BUCKET + WIN_BUCKET / 2) as f64);
            let utility = (0..MAX_POINTS).map(|p| model.value(mine + p as f64, other)).collect();
            let obj = Objective { utility, hazards };
            bits.extend(solve_with(Hand::default(), Deck::for_decks(decks), &obj).decision_bits());
        }
    }
    WinTables { bucket: WIN_BUCKET, na, nb, bits }
}

/// Fit counting thresholds to the exact counting solver (with hazards) playing itself.
/// Returns (thresholds, agreement, decisions sampled).
pub fn fit_count(cfg: Config, hazards: Arc<HazardTable>, games: u64) -> (CountThresholds, f64, u64) {
    let smart: AnyStrategy = Smart::new(true, Some(hazards), None, false).into();
    let field = vec![smart; cfg.n()];
    let sampler = observe(cfg, &field, 0x5eed_0002, 0, games, DecisionSampler::default);
    let (th, agree) = sampler.fit();
    (th, agree, sampler.samples())
}

pub fn format_param(p: &ParamStrategy) -> String {
    let s = p.stay_at;
    let t = p.targeting;
    format!(
        "stay_at={},{},{},{},{},{} sc_hit={} endgame={} lead={} chase={} adapt={} push={} targets={},{},{} self_flip={}",
        s[0], s[1], s[2], s[3], s[4], s[5], p.sc_hit as u8, p.endgame as u8, p.lead, p.chase as u8, p.adapt, p.push,
        t.freeze.name(), t.flip_three.name(), t.gift.name(), SELF_FLIP_NAMES[t.self_flip as usize & 7]
    )
}

pub fn parse_param(text: &str) -> Option<ParamStrategy> {
    let mut p = ParamStrategy::default();
    let rule = |v: &str| TargetRule::ALL.into_iter().find(|r| r.name() == v);
    for field in text.split_whitespace() {
        let (k, v) = field.split_once('=')?;
        match k {
            "stay_at" => {
                let vals: Vec<u8> = v.split(',').map(|x| x.parse().ok()).collect::<Option<_>>()?;
                p.stay_at = vals.try_into().ok()?;
            }
            "sc_hit" => p.sc_hit = v == "1",
            "endgame" => p.endgame = v == "1",
            "chase" => p.chase = v == "1",
            "lead" => p.lead = v.parse().ok()?,
            "adapt" => p.adapt = v.parse().ok()?,
            "push" => p.push = v.parse().ok()?,
            "targets" => {
                let r: Vec<TargetRule> = v.split(',').map(rule).collect::<Option<_>>()?;
                p.targeting = Targeting { freeze: *r.first()?, flip_three: *r.get(1)?, gift: *r.get(2)?, ..p.targeting };
            }
            "self_flip" => p.targeting.self_flip = SELF_FLIP_NAMES.iter().position(|n| *n == v)? as u8,
            _ => return None,
        }
    }
    Some(p)
}

fn write_words(path: &Path, words: &[u32]) -> io::Result<()> {
    let mut bytes = Vec::with_capacity(12 + words.len() * 4);
    for w in [MAGIC, CACHE_VERSION, words.len() as u32].iter().chain(words) {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    fs::write(path, bytes)
}

fn read_words(path: &Path) -> io::Result<Vec<u32>> {
    let bytes = fs::read(path)?;
    let words: Vec<u32> = bytes.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c)).collect();
    if words.len() < 3 || words[0] != MAGIC || words[1] != CACHE_VERSION || words[2] as usize != words.len() - 3 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("bad cache file {}", path.display())));
    }
    Ok(words[3..].to_vec())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn params_round_trip_as_text() {
        let p = ParamStrategy {
            stay_at: [13, 22, 26, 27, 30, 40],
            sc_hit: false,
            endgame: true,
            chase: false,
            lead: 15,
            adapt: -3,
            push: 20,
            targeting: Targeting {
                freeze: TargetRule::Trailing,
                flip_three: TargetRule::Random,
                gift: TargetRule::LeastProgress,
                self_flip: 4,
            },
        };
        assert_eq!(parse_param(&format_param(&p)), Some(p));
    }
}
