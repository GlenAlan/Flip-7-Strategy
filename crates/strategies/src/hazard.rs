//! How often other players interfere between your turns, measured by simulation.
//!
//! An interval opens when a player takes a card on their turn and closes at their next
//! decision. It ends in a *stop* if, in between, another player freezes them or another
//! player collects seven numbers (either way they bank their hand), or in a *flip three*
//! if another player makes them flip three cards. Intervals in which the player busts
//! or collects seven on their own card are not counted: the solver handles those.

use sim_engine::cards::{FLIP_THREE, FREEZE};
use sim_engine::{Event, MAX_PLAYERS, Observer, State};
use sim_solver::Hazards;

use crate::Merge;

const CLOSED: u8 = u8::MAX;

#[derive(Clone, Debug)]
pub struct HazardMeter {
    /// Active opponents when the seat's interval opened, or `CLOSED`.
    open: [u8; MAX_PLAYERS],
    /// Indexed by active opponents at the start of the interval.
    pub intervals: [u64; MAX_PLAYERS],
    pub stops: [u64; MAX_PLAYERS],
    pub flips: [u64; MAX_PLAYERS],
}

impl Default for HazardMeter {
    fn default() -> Self {
        HazardMeter { open: [CLOSED; MAX_PLAYERS], intervals: [0; MAX_PLAYERS], stops: [0; MAX_PLAYERS], flips: [0; MAX_PLAYERS] }
    }
}

enum End {
    Survived,
    Stop,
    Flip,
    /// Not a hazard interval after all (own bust, own seven, own action on self).
    Discard,
}

impl HazardMeter {
    fn close(&mut self, seat: usize, end: End) {
        let c = self.open[seat];
        if c == CLOSED {
            return;
        }
        self.open[seat] = CLOSED;
        let c = c as usize;
        match end {
            End::Discard => return,
            End::Survived => {}
            End::Stop => self.stops[c] += 1,
            End::Flip => self.flips[c] += 1,
        }
        self.intervals[c] += 1;
    }

    /// Per-opponent-count hazards; counts with too little data use the pooled rate.
    pub fn table(&self, players: usize) -> HazardTable {
        let rate = |i: u64, s: u64, f: u64| Hazards { stop: s as f64 / i.max(1) as f64, flip_three: f as f64 / i.max(1) as f64 };
        let (i, s, f) = (self.intervals.iter().sum(), self.stops.iter().sum(), self.flips.iter().sum());
        let average = rate(i, s, f);
        let by_active = (0..players)
            .map(|c| {
                if c == 0 {
                    Hazards::default() // nobody else can act
                } else if self.intervals[c] >= 2000 {
                    rate(self.intervals[c], self.stops[c], self.flips[c])
                } else {
                    average
                }
            })
            .collect();
        HazardTable { by_active, average, intervals: i }
    }
}

impl Observer for HazardMeter {
    fn on(&mut self, st: &State, ev: Event) {
        match ev {
            Event::RoundStart | Event::RoundEnd | Event::OutOfCards => self.open = [CLOSED; MAX_PLAYERS],
            Event::Hit { seat } => {
                let s = seat as usize;
                self.close(s, End::Survived);
                self.open[s] = (st.active_mask().count_ones() - 1) as u8;
            }
            Event::Stay { seat } => self.close(seat as usize, End::Survived),
            Event::Action { from, to, card } => {
                let end = match card {
                    _ if from == to => End::Discard,
                    FREEZE => End::Stop,
                    FLIP_THREE => End::Flip,
                    _ => return,
                };
                self.close(to as usize, end);
            }
            Event::SevenCards { seat } => {
                for o in 0..st.cfg.n() {
                    self.close(o, if o == seat as usize { End::Discard } else { End::Stop });
                }
            }
            Event::Bust { seat, .. } => self.close(seat as usize, End::Discard),
            _ => {}
        }
    }
}

impl Merge for HazardMeter {
    fn merge(&mut self, o: Self) {
        for c in 0..MAX_PLAYERS {
            self.intervals[c] += o.intervals[c];
            self.stops[c] += o.stops[c];
            self.flips[c] += o.flips[c];
        }
    }
}

/// Measured hazards by number of active opponents.
#[derive(Clone, Debug, PartialEq)]
pub struct HazardTable {
    pub by_active: Vec<Hazards>,
    /// Pooled over all intervals.
    pub average: Hazards,
    pub intervals: u64,
}

impl HazardTable {
    pub fn none(players: usize) -> Self {
        HazardTable { by_active: vec![Hazards::default(); players], average: Hazards::default(), intervals: 0 }
    }

    #[inline]
    pub fn get(&self, active_opponents: usize) -> Hazards {
        self.by_active.get(active_opponents).copied().unwrap_or(self.average)
    }

    pub fn report(&self) -> String {
        let mut s = format!(
            "hazards per turn cycle ({} intervals): pooled stop {:.2}%, flip three {:.2}%\n",
            self.intervals,
            self.average.stop * 100.0,
            self.average.flip_three * 100.0
        );
        for (c, h) in self.by_active.iter().enumerate().skip(1) {
            s += &format!("  {c:>2} active opponents: stop {:5.2}%  flip three {:5.2}%\n", h.stop * 100.0, h.flip_three * 100.0);
        }
        s
    }
}
