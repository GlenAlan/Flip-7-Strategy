//! Rollout audit: could changing a single decision win more often?
//!
//! A strategy plays one seat against the field. For one sampled decision per game, the
//! game is replayed up to that decision (play is deterministic given the seed), each
//! alternative is forced, and the game is played on to the end from a fresh random
//! stream. Every alternative gets the same streams (common random numbers), so their
//! win rates differ only through the decision. This estimates the value of each
//! alternative when the strategy plays on as usual: its Q-values.
//!
//! A best response to the field cannot be improved by changing one decision and
//! playing on as before (Bellman optimality), so the gain these rollouts find measures
//! how far the strategy is from a best response. It is a lower bound on the gap: a
//! strategy can fail to be optimal in ways that no single change reveals.

use sim_engine::{Card, Config, Rng, State, Strategy, play_game};

use crate::AnyStrategy;

/// What a decision is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    HitStay,
    /// Whom to give a Freeze, Flip Three or spare Second Chance.
    Target(Card),
}

#[derive(Clone, Copy, Debug)]
pub struct Decision {
    /// Position among the seat's decisions in this game.
    pub index: u32,
    pub kind: Kind,
    /// The strategy's choice: 1 = hit / 0 = stay, or the target seat.
    pub choice: u8,
    /// Alternatives as a bit mask: `0b11` for hit/stay, the candidate seats for a target.
    pub options: u64,
    pub numbers: u8,
    pub sum: u8,
    pub total: u32,
    pub best_other: u32,
    pub round: u32,
}

/// One audited decision: wins of each alternative over even and odd rollouts.
#[derive(Clone, Debug)]
pub struct Audited {
    pub game: u64,
    pub seat: usize,
    /// Decisions of the kinds audited that the seat made in this game.
    pub eligible: u32,
    pub decision: Decision,
    /// (alternative, wins over even rollouts, wins over odd rollouts).
    pub wins: Vec<(u8, f64, f64)>,
    pub rollouts: u32,
}

impl Audited {
    /// Win rate of alternative `a` over all rollouts.
    pub fn q(&self, a: u8) -> f64 {
        let w = self.wins.iter().find(|w| w.0 == a).expect("not an alternative");
        (w.1 + w.2) / self.rollouts as f64
    }

    /// The best alternative by the rollouts.
    pub fn best(&self) -> u8 {
        let mut b = self.wins[0].0;
        for w in &self.wins {
            if self.q(w.0) > self.q(b) {
                b = w.0;
            }
        }
        b
    }

    /// Gain from switching to the alternative the even rollouts prefer, if they prefer it
    /// by more than `z` standard errors, measured on the odd rollouts. Choosing and
    /// measuring on separate rollouts makes this an unbiased estimate of what that
    /// switching rule gains; a higher `z` switches less often on noise.
    pub fn split_gain(&self, z: f64) -> f64 {
        let half = (self.rollouts / 2).max(1) as f64;
        let pick = self.wins.iter().fold(self.wins[0], |b, w| if w.1 > b.1 { *w } else { b });
        let chosen = *self.wins.iter().find(|w| w.0 == self.decision.choice).expect("choice not an alternative");
        let (qp, qc) = (pick.1 / half, chosen.1 / half);
        let se = ((qp * (1.0 - qp) + qc * (1.0 - qc)) / half).sqrt().max(1e-9);
        if pick.0 == chosen.0 || (qp - qc) / se <= z {
            return 0.0;
        }
        (pick.2 - chosen.2) / half
    }
}

struct Seat {
    inner: AnyStrategy,
    count: u32,
    /// (decision index, forced alternative, random stream from then on; `None` keeps
    /// the game's own stream)
    force: Option<(u32, u8, Option<Rng>)>,
    log: Option<Vec<Decision>>,
    targets: bool,
}

impl Seat {
    fn note(&mut self, st: &State, seat: usize, kind: Kind, choice: u8, options: u64) {
        let Some(log) = &mut self.log else { return };
        let p = &st.players[seat];
        if kind == Kind::HitStay && p.number_count() == 0 {
            return; // cannot bust: always hit
        }
        if !self.targets && kind != Kind::HitStay {
            return;
        }
        let best_other = (0..st.cfg.n()).filter(|&i| i != seat).map(|i| st.projected(i)).max().unwrap_or(0);
        log.push(Decision {
            index: self.count - 1,
            kind,
            choice,
            options,
            numbers: p.number_count() as u8,
            sum: p.number_sum() as u8,
            total: p.total,
            best_other,
            round: st.round,
        });
    }
}

impl Strategy for Seat {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        self.count += 1;
        if let Some((k, a, fresh)) = self.force
            && self.count - 1 == k
        {
            if let Some(f) = fresh {
                *rng = f;
            }
            return a == 1;
        }
        let h = self.inner.hit(st, seat, rng);
        self.note(st, seat, Kind::HitStay, h as u8, 0b11);
        h
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        self.count += 1;
        if let Some((k, a, fresh)) = self.force
            && self.count - 1 == k
        {
            if let Some(f) = fresh {
                *rng = f;
            }
            return a as usize;
        }
        let t = self.inner.target(st, seat, card, candidates, rng);
        self.note(st, seat, Kind::Target(card), t as u8, candidates);
        t
    }
}

enum Slot {
    Field(AnyStrategy),
    Test(Seat),
}

impl Strategy for Slot {
    fn hit(&mut self, st: &State, seat: usize, rng: &mut Rng) -> bool {
        match self {
            Slot::Field(s) => s.hit(st, seat, rng),
            Slot::Test(s) => s.hit(st, seat, rng),
        }
    }

    fn target(&mut self, st: &State, seat: usize, card: Card, candidates: u64, rng: &mut Rng) -> usize {
        match self {
            Slot::Field(s) => s.target(st, seat, card, candidates, rng),
            Slot::Test(s) => s.target(st, seat, card, candidates, rng),
        }
    }
}

/// Audit `games` games (seat = game number mod players), one sampled decision each,
/// with `rollouts` rollouts per alternative. `targets`: also sample target choices.
pub fn audit(
    cfg: Config,
    candidate: &AnyStrategy,
    field: &AnyStrategy,
    seed: u32,
    games: u64,
    rollouts: u32,
    targets: bool,
) -> Vec<Audited> {
    let n = cfg.n();
    let slots = |seat: usize, force: Option<(u32, u8, Option<Rng>)>, log: bool| -> Vec<Slot> {
        (0..n)
            .map(|i| {
                if i == seat {
                    Slot::Test(Seat { inner: candidate.clone(), count: 0, force, log: log.then(Vec::new), targets })
                } else {
                    Slot::Field(field.clone())
                }
            })
            .collect()
    };
    let one = |g: u64| -> Option<Audited> {
        let seat = (g % n as u64) as usize;
        let mut s = slots(seat, None, true);
        play_game(cfg, seed, g, &mut s, &mut ());
        let Slot::Test(t) = &mut s[seat] else { unreachable!() };
        let log = t.log.take().unwrap_or_default();
        if log.is_empty() {
            return None;
        }
        let d = log[(sim_engine::rng::mix32(g as u32 ^ seed) as usize) % log.len()];
        let mut wins: Vec<(u8, f64, f64)> =
            (0..n as u8).filter(|&a| d.options >> a & 1 == 1).map(|a| (a, 0.0, 0.0)).collect();
        for r in 0..rollouts {
            let fresh = Rng::for_game(seed ^ 0xa0d1_7000, g * rollouts as u64 + r as u64);
            for w in &mut wins {
                let mut s = slots(seat, Some((d.index, w.0, Some(fresh))), false);
                let out = play_game(cfg, seed, g, &mut s, &mut ());
                let x = crate::seat_share(out.winners, seat);
                if r % 2 == 0 {
                    w.1 += x;
                } else {
                    w.2 += x;
                }
            }
        }
        Some(Audited { game: g, seat, eligible: log.len() as u32, decision: d, wins, rollouts })
    };
    let threads = std::thread::available_parallelism().map(|t| t.get()).unwrap_or(1);
    let next = std::sync::atomic::AtomicU64::new(0);
    std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|_| {
                sc.spawn(|| {
                    let mut out = Vec::new();
                    loop {
                        let g = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if g >= games {
                            break;
                        }
                        if let Some(a) = one(g) {
                            out.push(a);
                        }
                    }
                    out
                })
            })
            .collect();
        let mut all: Vec<Audited> = hs.into_iter().flat_map(|h| h.join().expect("audit thread panicked")).collect();
        all.sort_by_key(|a| a.game);
        all
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::{ParamStrategy, StrategySpec};

    fn slots(n: usize, seat: usize, cand: &AnyStrategy, field: &AnyStrategy, force: Option<(u32, u8, Option<Rng>)>) -> Vec<Slot> {
        (0..n)
            .map(|i| {
                if i == seat {
                    Slot::Test(Seat { inner: cand.clone(), count: 0, force, log: Some(Vec::new()), targets: true })
                } else {
                    Slot::Field(field.clone())
                }
            })
            .collect()
    }

    /// Forcing the strategy's own choice on the game's own random stream replays the
    /// game exactly: decisions are counted correctly and play is deterministic.
    #[test]
    fn forcing_the_own_choice_replays_the_game() {
        let cfg = Config::new(3);
        let cand: AnyStrategy = StrategySpec::Param(ParamStrategy::default()).into();
        let field: AnyStrategy = StrategySpec::Param(ParamStrategy { stay_at: [255, 22, 22, 22, 22, 22], ..ParamStrategy::default() }).into();
        let mut checked = 0;
        for g in 0..40u64 {
            let seat = (g % 3) as usize;
            let mut s = slots(3, seat, &cand, &field, None);
            let out = play_game(cfg, 5, g, &mut s, &mut ());
            let Slot::Test(t) = &s[seat] else { unreachable!() };
            let log = t.log.clone().unwrap();
            for d in log.iter().step_by(5) {
                let mut s = slots(3, seat, &cand, &field, Some((d.index, d.choice, None)));
                assert_eq!(play_game(cfg, 5, g, &mut s, &mut ()), out, "game {g}, decision {}", d.index);
                checked += 1;
            }
        }
        assert!(checked > 50, "{checked}");
    }

    #[test]
    fn audit_reports_every_alternative() {
        let cfg = Config::new(3);
        let cand: AnyStrategy = StrategySpec::Param(ParamStrategy::default()).into();
        let res = audit(cfg, &cand, &cand, 3, 30, 8, true);
        assert!(res.len() > 20);
        for a in &res {
            assert_eq!(a.wins.len() as u32, a.decision.options.count_ones());
            assert!(a.wins.iter().any(|w| w.0 == a.decision.choice));
            for w in &a.wins {
                assert!(w.1 <= 4.0 && w.2 <= 4.0);
            }
            assert!((0.0..=1.0).contains(&a.q(a.best())));
        }
    }
}
