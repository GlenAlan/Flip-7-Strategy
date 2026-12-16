//! The rules of each level in words, the endgame chart, and how the win chances are found.

use eframe::egui::{self, Color32, RichText, Ui};
use sim_strategies::counting::{END_COLS, END_ROWS, EndChart};
use sim_strategies::levels::END_CHART;

use crate::game::{Game, Training};
use crate::text::YOU;
use crate::trainer::{Level, Levels};

pub fn ui(ui: &mut Ui, g: &mut Game, t: &mut Training) {
    egui::ScrollArea::vertical().auto_shrink([false, false]).show(ui, |ui| {
        ui.label(RichText::new(format!("What the {} level says", t.level.name().to_lowercase())).strong());
        for (i, line) in rules(t.level, &g.levels).iter().enumerate() {
            ui.label(format!("{}. {line}", i + 1));
        }
        ui.add_space(6.0);
        ui.checkbox(&mut t.chart, "Add the endgame chart to the levels");
        if t.chart {
            let now = g.view().zip(g.you).and_then(|(f, you)| END_CHART.cell(&f.st, you));
            chart(ui, &END_CHART, now);
        }
        ui.add_space(6.0);
        ui.label(RichText::new("How the win chances are found").strong());
        ui.label(
            "From each decision the computer plays the game on to the end up to 400,000 times for every option, and counts how often \
             you win (a tie counts half). It knows which cards are left in the pile, as a perfect card counter would, but not their \
             order. After the decision you play the advanced level, counting the 8s and 9s too, with the endgame chart; the \
             others play their own strategy (the smart solver is too slow for this, so the tuned rules stand in for it).",
        );
        ui.label("Differences smaller than the error of the simulations are shown as too close to call, and cost nothing in the totals.");
    });
}

/// Labels of the bands between `edges`: "under 140", "140-159", ..., "180+".
fn bands(edges: &[u16]) -> Vec<String> {
    let mut out = vec![format!("under {}", edges[0])];
    out.extend(edges.windows(2).map(|w| format!("{}-{}", w[0], w[1] - 1)));
    out.push(format!("{}+", edges[edges.len() - 1]));
    out
}

/// The endgame chart, with the cell that applies now (if any) highlighted.
fn chart(ui: &mut Ui, chart: &EndChart, now: Option<(usize, usize)>) {
    let small = |s: String| RichText::new(s).small();
    ui.label(small("Rows: your banked total. Columns: the leading opponent's total with this round's points.".into()));
    egui::Grid::new("chart").striped(true).min_col_width(20.0).spacing([8.0, 4.0]).show(ui, |ui| {
        ui.label("");
        for c in bands(&END_COLS) {
            // Two lines keep the columns narrow enough for the panel.
            ui.label(small(c.replace("under ", "under\n").replace('-', "-\n")).strong());
        }
        ui.end_row();
        for (r, name) in bands(&END_ROWS).into_iter().enumerate() {
            ui.label(small(name).strong());
            for (c, v) in chart.shift[r].iter().enumerate() {
                let text = RichText::new(if *v == 0 { "0".to_string() } else { format!("{v:+}") });
                ui.label(if now == Some((r, c)) { text.strong().color(Color32::BLACK).background_color(YOU) } else { text });
            }
            ui.end_row();
        }
    });
    let note = match now {
        Some((r, c)) => format!("Now: {:+} to your stay point.", chart.shift[r][c]),
        None => format!("Not in use now: nobody has {} with this round's points.", chart.near),
    };
    ui.label(small(note));
}

/// The level's rules in short, with the stay points for this player count.
fn rules(level: Level, lv: &Levels) -> Vec<String> {
    let stay_to_win = "Stay to win: stay if banking now takes you to 200 or more, ahead of everyone who has finished the round \
                       and more than 20 points ahead of everyone still in it (count the points in front of them)."
        .to_string();
    let behind = "Don't stop behind: keep hitting if a player who has finished the round has passed 200 and is ahead of you, \
                  or if your total with this round's points is 180 or more and someone else's is at least as high."
        .to_string();
    let targets = "Targets: Freeze whoever has the most banked less the points in front of them, because a Freeze banks those \
                   points. Flip Three on whoever has most in front, except on yourself while you hold no numbers. A spare Second \
                   Chance to whoever is furthest behind."
        .to_string();
    let s = |p: &sim_engine::ParamStrategy| format!("{}, {}, {}, {}", p.stay_at[2], p.stay_at[3], p.stay_at[4], p.stay_at[5]);
    let p = &lv.card(level).base;
    let mut out = match level {
        Level::Simple => vec![
            "Free hits: hit while you have no numbers, and while you hold a Second Chance.".into(),
            format!("Stay at {}: otherwise stay once your numbers add up to {0} or more (ignore modifiers).", p.stay_at[1]),
            "Action cards go to the leader: Freeze the opponent with the most banked, whatever is in front of them. Flip Three \
             on the opponent with the most points, counting the points in front of them. A spare Second Chance to the opponent \
             with the fewest."
                .into(),
            stay_to_win,
            behind,
        ],
        Level::Intermediate => vec![
            "Free hits: hit while you have no numbers, and while you hold a Second Chance.".into(),
            format!("When to stay: stay once your numbers (ignore modifiers) add up to -, -, {} with 1, 2, 3, 4, 5, 6 numbers. A dash means hit.", s(p)),
            stay_to_win,
            behind,
            targets,
        ],
        Level::Advanced => vec![
            "Free hits: hit while you have no numbers, and while you hold a Second Chance.".into(),
            format!(
                "When to stay: stay once your numbers (ignore modifiers) add up to your stay point: -, {}, {} with 1, 2, 3, 4, 5, 6 \
                 numbers, changed by rules 3 and 4. A dash means hit. With two numbers you stay only if those rules lower the {0}.",
                p.stay_at[1],
                s(p)
            ),
            "The count: keep track of the 10s, 11s and 12s seen since the last shuffle. For each copy of a number you hold \
             seen more than normal, raise your stay point (about 50 / cards left per copy); for each copy fewer, lower it. \
             The trainer works the change out from the chance of busting, which the card's table rounds."
                .into(),
            "The scores (banked): 20 or more ahead of everyone, stay 3 sooner; the leader has 140 or more and is 20 or \
             more ahead of you, stay 3 later."
                .into(),
            stay_to_win,
            behind,
            targets,
        ],
    };
    if lv.card(level).end.near > 0 {
        let instead = if level == Level::Advanced { " It takes the place of rule 4 while it is in use." } else { "" };
        out.push(format!(
            "The endgame chart: once anyone has {} or more, counting the points in front of them, add the chart's number to your \
             stay point. The free hits and the endgame rules still come first.{instead}",
            lv.card(level).end.near
        ));
    }
    out
}
