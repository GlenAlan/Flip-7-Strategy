//! `sim trace`: record complete games as JSON lines (every card taken from the draw pile,
//! every decision, every round's result) so that the engine can be checked against the
//! independent reference implementation in `tools/reference/flip7_ref.py`.
//!
//! sim trace [--games 20000] [--seed 1] [--out sim-cache/trace.jsonl] [--players N]
//!
//! Without `--players`, each game picks a player count (mostly 2 to 8, some up to 18,
//! some with two decks) and each seat a strategy (random hitting with random targets,
//! the strategy card, always hit, and so on), so that rare rules come up often.

use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::rc::Rc;

use sim_engine::cards::*;
use sim_engine::strategy::Targeting;
use sim_engine::{Config, Event, Game, Observer, ParamStrategy, Rng, State, Status, Strategy, StrategySpec};

/// Card token used in traces.
pub fn token(c: Card) -> String {
    match c {
        0..=MAX_NUMBER => c.to_string(),
        PLUS_FIRST..=PLUS_LAST => format!("+{}", plus_value(c)),
        X2 => "x2".into(),
        FREEZE => "FREEZE".into(),
        FLIP_THREE => "FLIP3".into(),
        SECOND_CHANCE => "SECOND".into(),
        _ => panic!("unknown card {c}"),
    }
}

fn seats_json(mask: u64) -> String {
    let v: Vec<String> = (0..64).filter(|i| mask >> i & 1 == 1).map(|i: u32| i.to_string()).collect();
    format!("[{}]", v.join(","))
}

/// A strategy that logs every decision it is asked for, in the order asked.
struct Rec {
    inner: StrategySpec,
    log: Rc<RefCell<Vec<String>>>,
}

impl Strategy for Rec {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        let h = self.inner.hit(st, seat, rng);
        self.log.borrow_mut().push(format!("{{\"seat\":{seat},\"kind\":\"hit\",\"hit\":{h}}}"));
        h
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        let t = self.inner.target(st, seat, card, candidates, rng);
        // The engine replaces an illegal answer by the lowest candidate; log what it uses.
        let t = if t < 64 && candidates >> t & 1 == 1 { t } else { candidates.trailing_zeros() as usize };
        let opts = seats_json(candidates);
        let rec = if card == SECOND_CHANCE {
            format!("{{\"seat\":{seat},\"kind\":\"gift\",\"options\":{opts},\"choice\":{t}}}")
        } else {
            format!("{{\"seat\":{seat},\"kind\":\"target\",\"card\":\"{}\",\"options\":{opts},\"choice\":{t}}}", token(card))
        };
        self.log.borrow_mut().push(rec);
        t
    }
}

/// Records the draw stream and the end of every round.
#[derive(Default)]
struct Tracer {
    stream: Vec<String>,
    rounds: Vec<String>,
    verbose: bool,
}

impl Observer for Tracer {
    fn on(&mut self, st: &State, e: Event) {
        match e {
            Event::Draw { card, .. } => self.stream.push(format!("\"{}\"", token(card))),
            Event::Reshuffle => {
                // Emitted after the discards become the draw pile, before the draw.
                let parts: Vec<String> =
                    (0..NUM_TYPES).filter(|&t| st.deck[t] > 0).map(|t| format!("\"{}\":{}", token(t as Card), st.deck[t])).collect();
                self.stream.push(format!("{{\"reshuffle\":{{{}}}}}", parts.join(",")));
            }
            Event::OutOfCards => self.stream.push("\"OUT\"".into()),
            Event::RoundEnd => {
                if self.verbose && st.round.is_multiple_of(50) {
                    eprintln!("  round {} totals {:?} deck {} discard {}", st.round, st.seats().iter().map(|p| p.total).collect::<Vec<_>>(), st.deck_len, st.discard_len);
                }
                let s = st.seats();
                let score: Vec<String> = s.iter().map(|p| p.round_score().to_string()).collect();
                let status: Vec<&str> = s
                    .iter()
                    .map(|p| match p.status {
                        Status::Active => "\"in\"",
                        Status::Stayed => "\"stayed\"",
                        Status::Frozen => "\"frozen\"",
                        Status::Busted => "\"busted\"",
                    })
                    .collect();
                let total: Vec<String> = s.iter().map(|p| p.total.to_string()).collect();
                self.rounds.push(format!(
                    "{{\"dealer\":{},\"score\":[{}],\"status\":[{}],\"total\":[{}]}}",
                    st.dealer,
                    score.join(","),
                    status.join(","),
                    total.join(",")
                ));
            }
            _ => {}
        }
    }
}

/// A player count for game `g`: mostly 2 to 8, sometimes 1 or 9 to 18, sometimes two decks.
fn pick_players(rng: &mut Rng) -> usize {
    match rng.below(20) {
        0 => 1,
        1..=14 => 2 + rng.below(7) as usize,
        15..=17 => 9 + rng.below(10) as usize,
        _ => 19 + rng.below(18) as usize,
    }
}

/// A strategy for one seat, chosen so that every rule comes up: random hitting with random
/// targets (including always hit, which busts and completes seven numbers often), the
/// default rules, and the strategy card with Flip Three on itself and endgame rule E3.
fn pick_strategy(rng: &mut Rng) -> StrategySpec {
    match rng.below(6) {
        0 | 1 => StrategySpec::Random { hit_chance: [0.2, 0.4, 0.6, 0.8, 0.9, 1.0][rng.below(6) as usize] },
        2 => StrategySpec::Param(ParamStrategy::default()),
        3 => StrategySpec::Param(ParamStrategy {
            stay_at: [255, 25, 27, 29, 31, 40],
            lead: 20,
            push: 20,
            targeting: Targeting { self_flip: 2, ..Targeting::SENSIBLE },
            ..ParamStrategy::default()
        }),
        4 => StrategySpec::Param(ParamStrategy { sc_hit: false, endgame: false, chase: false, targeting: Targeting::RANDOM, ..ParamStrategy::default() }),
        _ => StrategySpec::Param(ParamStrategy {
            stay_at: [255, 40, 45, 50, 55, 60],
            targeting: Targeting { self_flip: 7, ..Targeting::SENSIBLE },
            ..ParamStrategy::default()
        }),
    }
}

pub fn trace(o: &HashMap<String, String>) {
    let games: u64 = o.get("games").and_then(|v| v.parse().ok()).unwrap_or(20_000);
    let seed: u32 = o.get("seed").and_then(|v| v.parse().ok()).unwrap_or(1);
    let fixed: Option<usize> = o.get("players").and_then(|v| v.parse().ok());
    let from: u64 = o.get("from").and_then(|v| v.parse().ok()).unwrap_or(0);
    let verbose = o.contains_key("verbose");
    let out = o.get("out").cloned().unwrap_or_else(|| "sim-cache/trace.jsonl".into());
    if let Some(dir) = std::path::Path::new(&out).parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    let mut f = std::io::BufWriter::new(std::fs::File::create(&out).expect("create trace file"));
    let (mut draws, mut decisions, mut rounds) = (0usize, 0usize, 0usize);
    for g in from..from + games {
        if verbose {
            eprintln!("game {g}");
        }
        let mut pick = Rng::for_game(seed ^ 0x7ace_5eed, g);
        let n = fixed.unwrap_or_else(|| pick_players(&mut pick));
        let cfg = Config::new(n);
        let log = Rc::new(RefCell::new(Vec::new()));
        let mut strats: Vec<Rec> = (0..n).map(|_| Rec { inner: pick_strategy(&mut pick), log: log.clone() }).collect();
        let mut tr = Tracer { verbose, ..Tracer::default() };
        if verbose {
            eprintln!("  {n} players: {:?}", strats.iter().map(|s| s.inner.label()).collect::<Vec<_>>());
        }
        let out = Game::new(cfg, Rng::for_game(seed, g), &mut strats, &mut tr).play();
        let log = log.borrow();
        draws += tr.stream.len();
        decisions += log.len();
        rounds += tr.rounds.len();
        let mut line = String::new();
        let _ = write!(
            line,
            "{{\"game\":{g},\"players\":{n},\"decks\":{},\"target\":{},\"max_rounds\":{},\"first_dealer\":0,\"stream\":[{}],\"decisions\":[{}],\"rounds\":[{}],\"winners\":{},\"capped\":{}}}",
            cfg.decks,
            cfg.target,
            cfg.max_rounds,
            tr.stream.join(","),
            log.join(","),
            tr.rounds.join(","),
            seats_json(out.winners),
            out.capped
        );
        writeln!(f, "{line}").expect("write trace");
    }
    f.flush().expect("flush trace");
    println!("wrote {games} games to {out}: {rounds} rounds, {draws} stream items, {decisions} decisions");
}

/// sim variants [--players 4] [--games 1000000] [--seed N]
///
/// How much each alternative reading of an ambiguous rule (see `sim_engine::variant`)
/// moves the results: one seat against the optimal-table field, on the CPU, for the
/// paper's heuristic, "stay at 25" and the field itself, under the standard reading
/// and under each alternative in turn. The same deals are used in every row.
pub fn variants(o: &HashMap<String, String>) {
    use sim_engine::variant;
    use sim_strategies::{AnyStrategy, Choice, Runner, rotated_share};
    let players = crate::opt(o, "players", 4usize);
    let games = crate::opt(o, "games", 1_000_000u64);
    let seed = crate::opt(o, "seed", 0x5e75u32);
    let lib = crate::library(o, players, Runner::Cpu);
    let field = lib.baseline();
    let rows: Vec<(&str, AnyStrategy)> = vec![
        ("The heuristic", StrategySpec::Param(crate::solved::intermediate(players)).into()),
        ("Stay at 25", lib.strategy(Choice::StayAt25, 0.5)),
    ];
    println!("{players} players, one seat against the optimal-table field, {games} games per seat (CPU, same deals per row).");
    let mut readings: Vec<(u8, &str)> = vec![(0, "standard reading")];
    readings.extend(variant::ALL);
    for (rules, name) in readings {
        let cfg = Config { rules, ..Config::new(players) };
        let t = std::time::Instant::now();
        let shares: Vec<f64> = rows.iter().map(|(_, s)| rotated_share(Runner::Cpu, cfg, s, &field, seed, games)).collect();
        let parts: Vec<String> = rows.iter().zip(&shares).map(|((n, _), s)| format!("{n} {:.2}%", s * 100.0)).collect();
        println!("  {name:<52} {}  ({:.0?})", parts.join("   "), t.elapsed());
    }
    let se = (0.3f64 * 0.7 / (games * players as u64) as f64).sqrt();
    println!("  (95% interval about +/-{:.2} points per entry; differences between rows share deals, so are tighter)", 1.96 * se * 100.0);
}
