//! The cards: how they look and how they move.

use std::collections::HashMap;
use std::sync::Arc;

use eframe::egui::{
    self, Color32, FontData, FontDefinitions, FontFamily, FontId, Painter, Pos2, Rect, Shape, Stroke, StrokeKind,
    emath::Rot2,
    epaint::{RectShape, TextShape},
    pos2, vec2,
};
use sim_engine::Card;
use sim_engine::cards::{FLIP_THREE, FREEZE, MAX_NUMBER, PLUS_LAST, SECOND_CHANCE, X2, plus_value};

/// Width of a card as a share of its height.
pub const RATIO: f32 = 0.7;

const fn rgb(x: u32) -> Color32 {
    Color32::from_rgb((x >> 16) as u8, (x >> 8) as u8, x as u8)
}

/// The colors of the numbers 0 to 12.
const NUMBERS: [u32; 13] = [0x5b6470, 0x8d6e4a, 0xa07c10, 0xc2571a, 0x1a8484, 0x2b8550, 0x7b3fa8, 0xb0304f, 0x4a8a24, 0xc46a12, 0xc0392b, 0x2f62b5, 0x4a4a5e];

/// A bold font for the cards from the computer, as egui brings none. Without one, the
/// standard font is used.
pub fn fonts(ctx: &egui::Context) {
    const FILES: [&str; 7] = [
        "C:/Windows/Fonts/segoeuib.ttf",
        "C:/Windows/Fonts/arialbd.ttf",
        "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        "/usr/share/fonts/TTF/DejaVuSans-Bold.ttf",
        "/usr/share/fonts/dejavu-sans-fonts/DejaVuSans-Bold.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
    ];
    let mut f = FontDefinitions::default();
    let mut list = f.families[&FontFamily::Proportional].clone();
    if let Some(bytes) = FILES.iter().find_map(|p| std::fs::read(p).ok()) {
        f.font_data.insert("cards".into(), Arc::new(FontData::from_owned(bytes)));
        list.insert(0, "cards".into());
    }
    f.families.insert(FontFamily::Name("cards".into()), list);
    ctx.set_fonts(f);
}

fn font(size: f32) -> FontId {
    FontId::new(size, FontFamily::Name("cards".into()))
}

/// Text centred on `c`, turned by `a`.
fn turned(p: &Painter, c: Pos2, a: f32, text: &str, size: f32, color: Color32) {
    let g = p.layout_no_wrap(text.into(), font(size), color);
    let pos = c - Rot2::from_angle(a) * (g.size() / 2.0);
    p.add(TextShape::new(pos, g, color).with_angle(a));
}

/// Where a card is.
#[derive(Clone, Copy, Debug)]
pub struct Pose {
    /// The middle.
    pub c: Pos2,
    /// The height.
    pub h: f32,
    /// 0 = face down, 1 = face up, and turning in between.
    pub flip: f32,
}

impl Pose {
    pub fn face(c: Pos2, h: f32) -> Self {
        Pose { c, h, flip: 1.0 }
    }

    pub fn back(c: Pos2, h: f32) -> Self {
        Pose { c, h, flip: 0.0 }
    }
}

pub fn draw_card(p: &Painter, pose: Pose, card: Card, opacity: f32, glow: Option<Color32>) {
    let mut p = p.clone();
    p.multiply_opacity(opacity);
    let Pose { c, h, flip } = pose;
    let wide = (2.0 * flip - 1.0).abs().max(0.05);
    let size = vec2(h * RATIO * wide, h);
    let r = Rect::from_center_size(c, size);
    let at = |x: f32, y: f32| c + vec2(x * size.x, y * size.y);
    let radius = h * 0.075;
    if let Some(g) = glow {
        p.rect_filled(r.expand(h * 0.045), radius * 1.4, g);
    }
    if flip <= 0.5 {
        let ink = Stroke::new(h * 0.012, rgb(0x7f99ba));
        p.rect(r, radius, rgb(0x39506e), Stroke::new(1.1, rgb(0xe8e8e4)), StrokeKind::Inside);
        p.rect_stroke(Rect::from_center_size(c, size * 0.82), radius * 0.6, ink, StrokeKind::Inside);
        if wide > 0.3 {
            for y in [-0.22, 0.0, 0.22] {
                p.add(Shape::closed_line(vec![at(0.0, y - 0.1), at(0.2, y), at(0.0, y + 0.1), at(-0.2, y)], ink));
            }
        }
        return;
    }
    let action = card >= FREEZE;
    let modifier = !action && card > MAX_NUMBER;
    let (fill, ink, edge) = match card {
        FREEZE => (rgb(0x2f79b8), Color32::WHITE, rgb(0x2f79b8)),
        FLIP_THREE => (rgb(0xd9791a), Color32::WHITE, rgb(0xd9791a)),
        SECOND_CHANCE => (rgb(0xbb3557), Color32::WHITE, rgb(0xbb3557)),
        _ if modifier => (rgb(0xf7d470), rgb(0x5f3f00), rgb(0xd8ad3c)),
        n => (rgb(0xf4f4f1), rgb(NUMBERS[n as usize]), rgb(0xcfcfca)),
    };
    p.rect(r, radius, fill, Stroke::new(1.1, edge), StrokeKind::Inside);
    if wide < 0.6 {
        return;
    }
    if action {
        let named = h > 64.0;
        icon(&p, card, at(0.0, if named { -0.08 } else { 0.0 }), h * 0.2, ink, fill);
        if named {
            let lines: &[(&str, f32)] = match card {
                FREEZE => &[("Freeze", 0.33)],
                FLIP_THREE => &[("Flip", 0.275), ("Three", 0.385)],
                _ => &[("Second", 0.275), ("Chance", 0.385)],
            };
            for &(text, y) in lines {
                turned(&p, at(0.0, y), 0.0, text, h * 0.1, ink);
            }
        }
        return;
    }
    let label = short(card);
    if h > 44.0 {
        let size = h * if modifier { 0.115 } else { 0.17 };
        turned(&p, at(-0.33, -0.375), 0.0, &label, size, ink);
        turned(&p, at(0.33, 0.375), std::f32::consts::PI, &label, size, ink);
    }
    let scale = match label.len() {
        1 => 0.5,
        2 if !modifier => 0.42,
        2 => 0.36,
        _ => 0.3,
    };
    turned(&p, c, 0.0, &label, h * scale, ink);
}

/// What a number or modifier card shows.
pub fn short(card: Card) -> String {
    match card {
        0..=MAX_NUMBER => card.to_string(),
        X2 => "x2".into(),
        c if c <= PLUS_LAST => format!("+{}", plus_value(c)),
        _ => String::new(),
    }
}

/// The sign of an action card, about `2 * r` high.
fn icon(p: &Painter, card: Card, c: Pos2, r: f32, ink: Color32, back: Color32) {
    let at = |x: f32, y: f32| c + vec2(x * r, y * r);
    match card {
        FREEZE => {
            let s = Stroke::new(r * 0.13, ink);
            for k in 0..6 {
                let turn = Rot2::from_angle(k as f32 * std::f32::consts::FRAC_PI_3);
                let t = |x: f32, y: f32| c + turn * vec2(x, y) * r;
                p.line_segment([t(0.0, 0.0), t(1.0, 0.0)], s);
                p.line_segment([t(0.6, 0.0), t(0.88, 0.28)], s);
                p.line_segment([t(0.6, 0.0), t(0.88, -0.28)], s);
            }
        }
        FLIP_THREE => {
            for t in [-1.0f32, 0.0, 1.0] {
                let rect = Rect::from_center_size(at(t * 0.55, t.abs() * 0.12), vec2(r * 0.85, r * 1.25));
                p.add(RectShape::new(rect, r * 0.12, ink, Stroke::new(r * 0.1, back), StrokeKind::Inside).with_angle(t * 0.28));
            }
        }
        _ => {
            p.circle_filled(at(-0.44, -0.28), r * 0.5, ink);
            p.circle_filled(at(0.44, -0.28), r * 0.5, ink);
            p.add(Shape::convex_polygon(vec![at(-0.87, -0.02), at(0.0, -0.3), at(0.87, -0.02), at(0.0, 0.95)], ink, Stroke::NONE));
        }
    }
}

/// Places for `n` cards of height `h` in a row from `left`, at most `width` wide: side by
/// side if there is room, else overlapping.
pub fn row(left: Pos2, n: usize, h: f32, width: f32) -> impl Iterator<Item = Pose> {
    let w = h * RATIO;
    let step = if n > 1 { ((width - w) / (n - 1) as f32).min(w * 1.06) } else { 0.0 };
    (0..n).map(move |i| Pose::face(pos2(left.x + w / 2.0 + i as f32 * step, left.y), h))
}

/// A card to draw; `id` stays with the card while it moves.
pub struct Placed {
    pub id: u64,
    pub card: Card,
    pub pose: Pose,
    pub opacity: f32,
    pub glow: Option<Color32>,
}

/// Moves cards from where they were to where the layout wants them now.
#[derive(Default)]
pub struct Anim {
    at: HashMap<u64, Moving>,
    frame: u64,
}

struct Moving {
    pose: Pose,
    card: Card,
    /// The last frame the card was on the table.
    frame: u64,
    /// From 0 to 1 as a card that left the table fades.
    gone: f32,
}

impl Anim {
    /// Draw `cards`, `dt` seconds after the last time. New ones come from `pile`, and those
    /// cleared away go back there. `jump`: everything is in its place at once.
    pub fn paint(&mut self, p: &Painter, cards: &[Placed], pile: Pos2, dt: f32, jump: bool) {
        self.frame += 1;
        let frame = self.frame;
        for c in cards {
            let start = Moving { pose: Pose::back(pile, 60.0), card: c.card, frame, gone: 0.0 };
            let m = self.at.entry(c.id).or_insert(start);
            (m.frame, m.gone) = (frame, 0.0);
            if jump {
                m.pose = c.pose;
            } else {
                let k = 1.0 - (-dt * 9.0).exp();
                m.pose.c += (c.pose.c - m.pose.c) * k;
                m.pose.h += (c.pose.h - m.pose.h) * k;
                m.pose.flip = (m.pose.flip + dt * 3.2).min(1.0);
            }
        }
        // The cards on their way out go below the others.
        self.at.retain(|_, m| {
            if m.frame == frame {
                return true;
            }
            m.gone += dt * 2.6;
            m.pose.c += (pile - m.pose.c) * (1.0 - (-dt * 8.0).exp());
            if !jump && m.gone < 1.0 {
                draw_card(p, m.pose, m.card, 1.0 - m.gone, None);
            }
            !jump && m.gone < 1.0
        });
        for c in cards {
            draw_card(p, self.at[&c.id].pose, c.card, c.opacity, c.glow);
        }
    }
}
