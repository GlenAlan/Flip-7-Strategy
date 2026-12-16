//! Tune [`ParamStrategy`] settings against a field, and iterate best responses.
//!
//! Coordinate search: for each setting in turn (each stay threshold, each flag, each
//! target rule), try nearby values and keep the best if it beats the current win share
//! by more than `min_gain`. Every candidate is scored on the same deals (common random
//! numbers), in every seat, so comparisons are much sharper than the raw noise level.

use sim_engine::strategy::SELF_FLIP_NAMES;
use sim_engine::{Config, ParamStrategy, StrategySpec, TargetRule};

use crate::library::format_param;
use crate::{AnyStrategy, Runner, rotated_share};

#[derive(Clone, Copy, Debug)]
pub struct SearchOptions {
    /// Games per seat per candidate.
    pub games: u64,
    pub passes: usize,
    pub seed: u32,
    pub min_gain: f64,
}

impl SearchOptions {
    pub fn quick(runner: Runner) -> Self {
        SearchOptions { games: if runner.is_gpu() { 300_000 } else { 30_000 }, passes: 2, seed: 0x5eed_0003, min_gain: 0.0005 }
    }

    pub fn thorough(runner: Runner) -> Self {
        SearchOptions { games: if runner.is_gpu() { 1_000_000 } else { 100_000 }, passes: 4, seed: 0x5eed_0004, min_gain: 0.0002 }
    }
}

const COORDS: usize = 16;

fn coord_name(i: usize) -> String {
    match i {
        0..6 => format!("stay_at[{}]", i + 1),
        6 => "sc_hit".into(),
        7 => "endgame".into(),
        8 => "chase".into(),
        9 => "freeze target".into(),
        10 => "flip three target".into(),
        11 => "gift target".into(),
        12 => "adapt".into(),
        13 => "self_flip".into(),
        14 => "endgame lead".into(),
        _ => "endgame push".into(),
    }
}

/// With one card, any threshold above 12 means "always hit".
fn normalise(mut p: ParamStrategy) -> ParamStrategy {
    p.stay_at[0] = p.stay_at[0].min(13);
    p
}

fn neighbours(p: &ParamStrategy, coord: usize) -> Vec<ParamStrategy> {
    let mut out = Vec::new();
    match coord {
        0..6 => {
            let hi = if coord == 0 { 13 } else { 120 };
            for d in [-4i32, -2, -1, 1, 2, 4] {
                let v = (p.stay_at[coord] as i32 + d).clamp(1, hi) as u8;
                if v != p.stay_at[coord] {
                    let mut q = *p;
                    q.stay_at[coord] = v;
                    out.push(q);
                }
            }
        }
        6 => out.push(ParamStrategy { sc_hit: !p.sc_hit, ..*p }),
        7 => out.push(ParamStrategy { endgame: !p.endgame, ..*p }),
        8 => out.push(ParamStrategy { chase: !p.chase, ..*p }),
        13 => {
            for l in 0..SELF_FLIP_NAMES.len() as u8 {
                if l != p.targeting.self_flip {
                    let mut q = *p;
                    q.targeting.self_flip = l;
                    out.push(q);
                }
            }
        }
        14 => {
            for l in [0u8, 5, 10, 15, 20, 25, 30, 40, 50, 70, 100] {
                if l != p.lead {
                    out.push(ParamStrategy { lead: l, ..*p });
                }
            }
        }
        15 => {
            for w in [0u8, 10, 15, 20, 25, 30, 40] {
                if w != p.push {
                    out.push(ParamStrategy { push: w, ..*p });
                }
            }
        }
        12 => {
            for d in [-4i8, -2, -1, 1, 2, 4] {
                let a = (p.adapt + d).clamp(-12, 12);
                if a != p.adapt {
                    out.push(ParamStrategy { adapt: a, ..*p });
                }
            }
        }
        _ => {
            for r in TargetRule::ALL {
                let mut q = *p;
                let slot = match coord {
                    9 => &mut q.targeting.freeze,
                    10 => &mut q.targeting.flip_three,
                    11 => &mut q.targeting.gift,
                    _ => unreachable!("coordinate {coord}"),
                };
                if *slot != r {
                    *slot = r;
                    out.push(q);
                }
            }
        }
    }
    out.dedup();
    out
}

/// Win share of a parametric strategy over every seat against `field`.
pub fn param_share(runner: Runner, cfg: Config, p: &ParamStrategy, field: &AnyStrategy, seed: u32, games: u64) -> f64 {
    rotated_share(runner, cfg, &StrategySpec::Param(*p).into(), field, seed, games)
}

/// Coordinate search from `start` against `field`. Returns the best settings found and
/// their win share.
pub fn tune(
    runner: Runner,
    cfg: Config,
    start: ParamStrategy,
    field: &AnyStrategy,
    opts: &SearchOptions,
    log: &mut dyn FnMut(&str),
) -> (ParamStrategy, f64) {
    tune_by(start, opts, &mut |p| param_share(runner, cfg, p, field, opts.seed, opts.games), log)
}

/// Coordinate search from `start`, scoring each candidate with `eval` (higher is
/// better; `opts.games` and `opts.seed` are left to `eval`). Returns the best settings
/// found and their score.
pub fn tune_by(
    start: ParamStrategy,
    opts: &SearchOptions,
    eval: &mut dyn FnMut(&ParamStrategy) -> f64,
    log: &mut dyn FnMut(&str),
) -> (ParamStrategy, f64) {
    let mut best = normalise(start);
    let mut best_v = eval(&best);
    log(&format!("start  {:6.3}%  {}", best_v * 100.0, format_param(&best)));
    for pass in 1..=opts.passes {
        let mut improved = false;
        for coord in 0..COORDS {
            let mut top: Option<(f64, ParamStrategy)> = None;
            for cand in neighbours(&best, coord) {
                let v = eval(&cand);
                if v > best_v + opts.min_gain && top.is_none_or(|(tv, _)| v > tv) {
                    top = Some((v, cand));
                }
            }
            if let Some((v, cand)) = top {
                best = cand;
                best_v = v;
                improved = true;
                log(&format!("pass {pass} {:6.3}%  {} -> {}", v * 100.0, coord_name(coord), format_param(&best)));
            }
        }
        if !improved {
            break;
        }
    }
    (best, best_v)
}

/// Iterated best response among parametric strategies: tune against a field of the
/// current settings, adopt the result, repeat. Stops early at a fixed point (no
/// profitable change found). Returns each round's best response and its win share
/// against the field it answered.
pub fn best_response_chain(
    runner: Runner,
    cfg: Config,
    start: ParamStrategy,
    iterations: usize,
    opts: &SearchOptions,
    log: &mut dyn FnMut(&str),
) -> Vec<(ParamStrategy, f64)> {
    let mut cur = normalise(start);
    let mut chain = Vec::new();
    for it in 1..=iterations {
        log(&format!("best response {it}: field plays {}", format_param(&cur)));
        let field: AnyStrategy = StrategySpec::Param(cur).into();
        let seeded = SearchOptions { seed: opts.seed.wrapping_add(it as u32), ..*opts };
        let (br, share) = tune(runner, cfg, cur, &field, &seeded, log);
        chain.push((br, share));
        if br == cur {
            log("fixed point: no profitable deviation found");
            break;
        }
        cur = br;
    }
    chain
}
