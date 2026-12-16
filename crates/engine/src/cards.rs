//! Card types and deck composition.
//!
//! A card is a `u8` type index. The deck is stored as a count per type, not as an
//! ordered list: drawing a uniformly random card from the remaining counts is
//! statistically identical to drawing from a thoroughly shuffled deck, and it keeps
//! the whole deck in 22 bytes (small enough for GPU registers).
//!
//! The type order below is part of the CPU/GPU contract (draws scan it in order).

pub type Card = u8;

/// Number of distinct card types.
pub const NUM_TYPES: usize = 22;
/// Highest number card. Types `0..=12` are the number cards.
pub const MAX_NUMBER: Card = 12;
/// First "+N" modifier type. Types `13..=17` are +2, +4, +6, +8, +10.
pub const PLUS_FIRST: Card = 13;
pub const PLUS_LAST: Card = 17;
pub const X2: Card = 18;
pub const FREEZE: Card = 19;
pub const FLIP_THREE: Card = 20;
pub const SECOND_CHANCE: Card = 21;

/// Cards in one deck.
pub const CARDS_PER_DECK: u32 = 94;
/// Bonus for seven unique number cards.
pub const SEVEN_BONUS: u32 = 15;

/// Copies of a card type in one deck: the number cards 1-12 have as many copies as
/// their value, the 0 has one, each modifier has one, each action card has three.
#[inline]
pub const fn copies_per_deck(card: Card) -> u8 {
    match card {
        0 => 1,
        1..=MAX_NUMBER => card,
        PLUS_FIRST..=X2 => 1,
        _ => 3,
    }
}

#[inline]
pub const fn is_number(card: Card) -> bool {
    card <= MAX_NUMBER
}

/// Freeze and Flip Three are played on a target player.
#[inline]
pub const fn is_targeted_action(card: Card) -> bool {
    card == FREEZE || card == FLIP_THREE
}

/// Value of a "+N" modifier (13 -> 2, ..., 17 -> 10).
#[inline]
pub const fn plus_value(card: Card) -> u8 {
    (card - MAX_NUMBER) * 2
}

/// Full composition of `decks` decks.
pub fn full_deck(decks: u8) -> [u8; NUM_TYPES] {
    let mut d = [0u8; NUM_TYPES];
    for (t, c) in d.iter_mut().enumerate() {
        *c = copies_per_deck(t as Card) * decks;
    }
    d
}

pub fn card_name(card: Card) -> String {
    match card {
        0..=MAX_NUMBER => card.to_string(),
        PLUS_FIRST..=PLUS_LAST => format!("+{}", plus_value(card)),
        X2 => "x2".into(),
        FREEZE => "Freeze".into(),
        FLIP_THREE => "Flip Three".into(),
        SECOND_CHANCE => "Second Chance".into(),
        _ => format!("?{card}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_deck_has_94_cards() {
        let d = full_deck(1);
        assert_eq!(d.iter().map(|&c| c as u32).sum::<u32>(), CARDS_PER_DECK);
        let numbers: u32 = d[..=MAX_NUMBER as usize].iter().map(|&c| c as u32).sum();
        assert_eq!(numbers, 79);
        assert_eq!(d[12], 12);
        assert_eq!(d[0], 1);
        assert_eq!(d[FREEZE as usize], 3);
    }

    #[test]
    fn plus_values() {
        let v: Vec<u8> = (PLUS_FIRST..=PLUS_LAST).map(plus_value).collect();
        assert_eq!(v, [2, 4, 6, 8, 10]);
    }
}
