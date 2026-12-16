//! The chart of everyone's scores: the banked points as a bar, and this round's cards after
//! it, each as long as it is worth.

use eframe::egui::{Align2, Color32, FontId, Rect, Sense, Stroke, Ui, pos2, vec2};
use sim_engine::Status;
use sim_engine::cards::{MAX_NUMBER, X2, plus_value};

use crate::cards::short;
use crate::game::{Frame, Game};
use crate::text::{BAD, YOU};

const TOP: f32 = 22.0;

fn lane(players: usize) -> f32 {
    if players > 5 { 21.0 } else { 34.0 }
}

pub fn height(players: usize) -> f32 {
    lane(players) * players as f32 + TOP + 12.0
}

pub fn ui(ui: &mut Ui, g: &Game, f: &Frame) {
    let n = g.cfg.n();
    let lane = lane(n);
    let (r, _) = ui.allocate_exact_size(ui.available_size(), Sense::hover());
    let sc = Scale::new(f, r.left() + 80.0, r.right() - 8.0, g.cfg.target);
    sc.axis(ui, r.top() + 2.0, r.top() + TOP + lane * n as f32);
    // In the order of the boxes above, ending with the large one.
    for k in 0..n {
        let i = (g.main_seat() + 1 + k) % n;
        let y = r.top() + TOP + (k as f32 + 0.5) * lane;
        let (name, c) = if g.you == Some(i) { ("you".into(), YOU) } else { (format!("seat {i}"), ui.visuals().text_color()) };
        ui.painter().text(pos2(r.left() + 8.0, y), Align2::LEFT_CENTER, name, FontId::proportional(14.0), c);
        track(ui, f, i, &sc, y, lane * 0.72);
    }
}

/// Where points are on the chart.
struct Scale {
    left: f32,
    right: f32,
    far: f32,
    target: u32,
}

impl Scale {
    /// Long enough for the target and every player's points.
    fn new(f: &Frame, left: f32, right: f32, target: u32) -> Self {
        let most = (0..f.hands.len()).map(|i| f.split(i)).map(|(b, r)| b + r).max().unwrap_or(0);
        Scale { left, right, far: most.max(target) as f32 + 12.0, target }
    }

    fn x(&self, v: u32) -> f32 {
        self.left + v as f32 / self.far * (self.right - self.left)
    }

    /// Numbers along the top and lines down to `bottom`.
    fn axis(&self, ui: &Ui, top: f32, bottom: f32) {
        let (p, v) = (ui.painter(), ui.visuals());
        for n in (0..=self.far as u32).step_by(if self.right - self.left > 700.0 { 20 } else { 50 }) {
            let x = self.x(n);
            let (line, color) = if n == self.target {
                (Stroke::new(2.0, v.strong_text_color()), v.strong_text_color())
            } else {
                (v.widgets.noninteractive.bg_stroke, v.weak_text_color())
            };
            p.vline(x, top + 16.0..=bottom, line);
            p.text(pos2(x, top), Align2::CENTER_TOP, n, FontId::proportional(12.0), color);
        }
    }
}

fn track(ui: &Ui, f: &Frame, i: usize, sc: &Scale, y: f32, h: f32) {
    let p = ui.painter();
    let (banked, front) = f.split(i);
    let bar = |a: f32, b: f32| Rect::from_min_max(pos2(a, y - h / 2.0), pos2(b, y + h / 2.0));
    let font = FontId::monospace((h * 0.62).clamp(10.0, 14.0));
    p.rect_filled(bar(sc.left, sc.right), 2.0, ui.visuals().extreme_bg_color);
    let b = bar(sc.left, sc.x(banked));
    p.rect_filled(b, 2.0, ui.visuals().selection.bg_fill);
    if banked >= 15 {
        p.text(b.right_center() - vec2(5.0, 0.0), Align2::RIGHT_CENTER, banked, font.clone(), Color32::WHITE);
    }
    let busted = f.st.players[i].status == Status::Busted;
    let mut tip = banked;
    for q in pieces(f, i) {
        let b = bar(sc.x(tip), sc.x(tip + q.points)).shrink2(vec2(0.75, 0.0));
        let fill = if q.bonus { Color32::from_rgb(240, 200, 90) } else { Color32::from_gray(225) };
        p.rect_filled(b, 2.0, if busted { BAD.gamma_multiply(0.35) } else { fill });
        let g = p.layout_no_wrap(q.label, font.clone(), Color32::BLACK);
        if g.size().x < b.width() {
            p.galley(b.center() - g.size() / 2.0, g, Color32::BLACK);
        }
        tip += q.points;
    }
    if !busted && front > 0 {
        p.text(pos2(sc.x(tip) + 6.0, y), Align2::LEFT_CENTER, banked + front, font, ui.visuals().strong_text_color());
    }
}

struct Piece {
    points: u32,
    label: String,
    bonus: bool,
}

/// The cards of player `i`, adding up to the round's points (an x2 is worth the numbers it
/// doubles).
fn pieces(f: &Frame, i: usize) -> Vec<Piece> {
    let p = &f.st.players[i];
    let held = || f.hands[i].iter().filter(|h| !h.dup).map(|h| h.card);
    // A card just drawn counts once it is placed.
    let numbers = held().filter(|&c| c > 0 && c <= MAX_NUMBER && p.numbers >> c & 1 == 1);
    let mut out: Vec<Piece> = numbers.map(|c| Piece { points: c as u32, label: c.to_string(), bonus: false }).collect();
    if p.doubles > 0 {
        out.push(Piece { points: p.number_sum() * ((1 << p.doubles) - 1), label: "x2".into(), bonus: true });
    }
    out.extend(held().filter(|&c| c > MAX_NUMBER && c < X2).map(|c| Piece { points: plus_value(c) as u32, label: short(c), bonus: true }));
    if p.number_count() == 7 {
        out.push(Piece { points: 15, label: "+15".into(), bonus: true });
    }
    out
}
