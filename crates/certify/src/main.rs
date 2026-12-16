//! Interval-arithmetic certificates for the solved values.
//!
//! `certify duel [--rule optimal|proven|card|card2|card3] [--cache DIR]` checks the
//! two-player numbers-only game (perfect play, or X following a rule against a perfect
//! Y) and `certify solo [--cache DIR]` the expected rounds of solo play in Model S. Each
//! re-derives the model from the rules (no round logic is shared with the solvers),
//! evaluates every round in interval arithmetic rounded outward, and proves an
//! enclosure of every value; the solvers' numbers serve only as starting guesses. See
//! `duel.rs` and `solo.rs` for the arguments.

mod duel;
mod iv;
mod solo;

use std::collections::HashMap;
use std::path::PathBuf;
use std::time::Instant;

use iv::{Acc, Iv};

fn opts() -> (String, HashMap<String, String>) {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cmd = args.first().cloned().unwrap_or_default();
    let mut o = HashMap::new();
    let mut i = 1;
    while i + 1 < args.len() {
        o.insert(args[i].trim_start_matches("--").to_string(), args[i + 1].clone());
        i += 2;
    }
    (cmd, o)
}

fn cache(o: &HashMap<String, String>) -> PathBuf {
    PathBuf::from(o.get("cache").map_or("sim-cache", String::as_str))
}

fn read_f64s(path: &PathBuf) -> Vec<f64> {
    let b = std::fs::read(path).unwrap_or_else(|e| panic!("cannot read {}: {e} (run the solver first)", path.display()));
    b.as_chunks::<8>().0.iter().map(|c| f64::from_le_bytes(*c)).collect()
}

fn write_ivs(path: &PathBuf, vals: &[Iv]) {
    let bytes: Vec<u8> = vals.iter().flat_map(|v| v.lo.to_le_bytes().into_iter().chain(v.hi.to_le_bytes())).collect();
    match std::fs::write(path, bytes) {
        Ok(()) => println!("saved the enclosures (lo, hi pairs) to {}", path.display()),
        Err(e) => println!("could not save {}: {e}", path.display()),
    }
}

fn pct(v: Iv) -> String {
    format!("[{:.10}%, {:.10}%]", 100.0 * v.lo, 100.0 * v.hi)
}

fn duel_cmd(o: &HashMap<String, String>) {
    use sim_solver::duel::{card_rule, card2_rule, card3_rule, proven_rule};
    let name = o.get("rule").map_or("optimal", String::as_str);
    let play = match name {
        "optimal" => duel::Play::Perfect,
        "proven" => duel::Play::Rule(proven_rule),
        "card" => duel::Play::Rule(card_rule),
        "card2" => duel::Play::Rule(card2_rule),
        "card3" => duel::Play::Rule(card3_rule),
        _ => panic!("unknown rule {name}"),
    };
    let dir = cache(o).join("duel");
    let vals = read_f64s(&dir.join(format!("{name}.bin")));
    let t2 = 200 * 200;
    assert_eq!(vals.len(), 2 * t2, "unexpected table size");
    let (gf, gs) = vals.split_at(t2);
    println!("Certificate for the two-player numbers-only game: X = {name}, Y = perfect play.");
    let t0 = Instant::now();
    let c = duel::certify(play, gf, gs, &mut |s| println!("{s}"));
    println!("{} round evaluations ({} box retries) in {:.0?}", c.rounds, c.retries, t0.elapsed());
    let tt = c.target as usize;
    let (f00, s00) = (c.first[0], c.second[0]);
    let mut acc = Acc::default();
    acc.add(1, f00);
    acc.add(1, s00.one_minus());
    let share = acc.div(2);
    println!("X acts first in round 1, X wins: {}", pct(f00));
    println!("Y acts first in round 1, X wins: {}", pct(s00.one_minus()));
    println!("X's share over both starts:      {}", pct(share));
    let all = c.first.iter().chain(&c.second);
    let widest = all.clone().map(|v| v.width()).fold(0.0, f64::max);
    let outside = all.clone().zip(gf.iter().chain(gs)).filter(|(v, g)| !v.contains(**g)).count();
    let dev = all.zip(gf.iter().chain(gs)).map(|(v, g)| (g - 0.5 * (v.lo + v.hi)).abs()).fold(0.0, f64::max);
    println!("widest enclosure {widest:.3e}; solver values outside their enclosure: {outside} of {}; largest distance from the middle {dev:.3e}", 2 * tt * tt);
    let mut out = c.first.clone();
    out.extend_from_slice(&c.second);
    write_ivs(&dir.join(format!("{name}.cert.bin")), &out);
}

fn solo_cmd(o: &HashMap<String, String>) {
    let _ = o;
    println!("Certificate for solo play in Model S (expected rounds to 200, perfect play).");
    let t0 = Instant::now();
    let c = solo::certify(&mut |s| println!("{s}"));
    println!("{} round evaluations ({} box retries) in {:.0?}", c.passes, c.retries, t0.elapsed());
    println!("expected rounds from 0: [{:.10}, {:.10}]", c.rounds[0].lo, c.rounds[0].hi);
    for t in [50usize, 100, 150, 175, 199] {
        println!("  from {t:>3}: [{:.10}, {:.10}]", c.rounds[t].lo, c.rounds[t].hi);
    }
    let widest = c.rounds.iter().map(|v| v.width()).fold(0.0, f64::max);
    let outside = c.rounds.iter().zip(&c.guess).filter(|(v, g)| !v.contains(**g)).count();
    println!("widest enclosure {widest:.3e}; solver values outside their enclosure: {outside} of {}", c.rounds.len());
    let dir = cache(o).join("solo");
    let _ = std::fs::create_dir_all(&dir);
    write_ivs(&dir.join("optimal.cert.bin"), &c.rounds);
}

fn main() {
    let (cmd, o) = opts();
    match cmd.as_str() {
        "duel" => duel_cmd(&o),
        "solo" => solo_cmd(&o),
        _ => println!("usage: certify duel [--rule optimal|proven|card|card2|card3] | certify solo   [--cache DIR]"),
    }
}
