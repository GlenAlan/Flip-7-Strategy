# Flip 7 reference engine: interpretations

The reference engine (`flip7_ref.py`) was written from the rulebook alone
(ruleset edition 3.1, published by The Op; not included here). This file lists
every place where the rulebook is ambiguous or silent and the choice the engine
makes, with the page of the rulebook it rests on. Entries are numbered so that
code comments and tests can cite them as `[I-n]`. Conventions that come from the
trace format, rather than the rulebook, are marked **(format)**.

## Setup

**I-1 Deck composition.** One deck is 94 cards: number cards 0 (x1), 1 (x1),
2 (x2), ..., 12 (x12), 79 cards in all; one each of +2, +4, +6, +8, +10 and x2;
three each of Freeze, Flip Three and Second Chance. With `decks` = d, every
count is multiplied by d. The rules are the same however many decks are in
play.
(Rulebook, p. 2.)

**I-2 Number of players.** The engine accepts any number of players from 1 up.
The box says 3 players or more, and the back suggests counting the rounds that
one or two players need to reach 200. With one player, every action card is
played on that player and a spare Second Chance is always discarded (I-12,
I-20).

## The deal

**I-3 Deal order.** The dealer deals to the player on their left first, then
around the table, and to themselves last. **(format)** "Left" is seat + 1.
(Rulebook, p. 4.)

The rulebook does not say who is dealt first. Left of the dealer, with the
dealer last, is the usual card-game convention, and "including themself"
reads as the dealer coming at the end.

**I-4 Who plays an action card.** The player who gets an action card, whether
dealt to them, drawn on a Hit, or revealed in a Flip Three, is the one who
plays it and chooses its target. During the deal this is the player being
dealt the card, not the dealer.
(Rulebook, pp. 4 and 6.)

**I-5 A player out of the round gets no deal card.** If a player is frozen,
or busts in a Flip Three, before the deal reaches them, the deal skips them.
They take no more cards that round. A player frozen before their deal card
therefore has no number card at all and scores 0.
(Rulebook, pp. 4 and 6.)

**I-6 An active player always gets their deal card.** A player who received
cards through a Flip Three earlier in the deal still gets their own deal card
when the deal reaches them, if they are still active. The deal is a single
pass, one card per player, and resolving an action only "pauses" it. The
cards taken in a Flip Three are not that player's deal card.
(Rulebook, p. 4.)

The other reading is possible: someone who took Flip Three cards has already
been "dealt a card". The rulebook uses "dealt" loosely elsewhere, and its
remark on how many cards a player may hold after the deal fits either reading,
so the engine follows the single-pass, pause-and-continue wording.

**I-7 The round can end during the deal. There are no Hit/Stay decisions in
the deal.** If someone completes seven numbers during the deal (only possible
through Flip Three), or nobody is left active, or the cards run out (OUT),
the round ends at once and the remaining players are not dealt. Hit/Stay
turns begin only after the deal pass, and everything it set off, is complete.
(Rulebook, p. 4.)

## Turns

**I-8 Turn order after the deal.** Turns begin with the player to the
dealer's left and go around the table, the dealer last in each cycle. Cycles
repeat until the round ends. Players who are not active are skipped. A turn
is one Hit (one card, plus everything that card sets off) or one Stay. After
a Hit that does not end the round, the turn passes to the next player.
(Rulebook, p. 4.)

**I-9 Active player.** A player is active unless they have busted, stayed or
been frozen. The rulebook's definition names only busting and staying, but
Freeze puts a player "out of the round".
(Rulebook, p. 6.)

**I-10 Where played action cards go.** A Freeze or Flip Three card is placed
in front of the player it was played on (the recipient), above their number
cards. It stays there until the end of the round, scores nothing, and goes to
the discard pile with the rest of the round's cards. It is therefore not in
the discard pile during a mid-round reshuffle.
(Rulebook, p. 6.)

So a player whose only card was an action card they played on someone else
has nothing in front of them.

**I-11 "A card in front of you" (who may Stay).** Any card physically in
front of the player counts: number cards, modifier cards, a Second Chance
being kept, and Freeze or Flip Three cards that were played on them (I-10).
An active player with no card in front of them must Hit. That is not a
choice, so no decision record is used. In practice the forced Hit happens to
a player whose deal card was an action card they played on someone else. A
player whose only card is a received Flip Three card (all three cards they
revealed were action cards played elsewhere) may Stay and scores 0.
(Rulebook, p. 4.)

## Freeze and Flip Three

**I-12 Legal targets.** A Freeze or Flip Three may be played on any active
player, including the player playing it. With exactly one active player it
goes to that player, with no choice made. With two or more there is a
"target" decision whose options are all active players, in ascending seat
order.
(Rulebook, p. 6.)

**I-13 Freeze.** The target's status becomes "frozen". They keep the cards in
front of them and score them at the end of the round. They take no more cards
and can no longer be targeted or given a Second Chance.

**I-14 Flip Three.** The target takes the next three cards from the draw pile
one at a time. Each card is handled as if the target had received it
normally (numbers, modifiers, bust, Second Chance), except Freeze and Flip
Three, which are set aside (I-15). Flipping stops early as soon as the target
busts or completes seven numbers. A duplicate cancelled by a Second Chance
counts as one of the three cards, and the flipping continues.
(Rulebook, pp. 6 and 7.)

**I-15 Deferred action cards: order and who chooses.** Freeze and Flip Three
cards revealed during a Flip Three are resolved after the three cards, in the
order they were revealed. The Flip Three target (the player who revealed
them) plays them and chooses their targets. Each is resolved completely
before the next one. A nested Flip Three, including that player's own
deferred cards, is fully resolved before the outer list continues (depth
first).
(Rulebook, p. 7.)

The rulebook does not give the order or say who chooses. Revealed order and
the revealing player follow from I-4.

**I-16 Deferred cards are still played after the player stops being
active.** If the player resolving deferred cards stops being active partway
through, they still play the remaining cards on whoever is active at that
moment. This happens if they freeze themselves with the first card, or are
frozen through a nested Flip Three. Only a bust during the three cards
cancels the deferred cards.
(Rulebook, p. 7.)

**I-17 Unplayed deferred cards of a busted player.** When the Flip Three
target busts, the Freeze or Flip Three cards they had set aside are never
played. They stay in front of that player, like the rest of a busted
player's cards, until the end of the round. They are not discarded mid-round
and are not in a mid-round reshuffle.
(Rulebook, p. 12.)

**I-18 An action card with no legal target.** This happens only when nobody
is active, and then the round is over (I-26). The card has no effect, stays
where it is, and goes to the discard pile with the round's cards. Freeze and
Flip Three drawn in the deal or on a Hit always have a legal target, because
the player who drew it is active. Only cards still waiting in a Flip Three's
deferred list can be left without one.

## Second Chance

**I-19 A Second Chance must be kept.** A player who receives a Second Chance
and has none keeps it. They may not give it away instead. The general
sentence that action cards can be played on any active player does not override
the card's own text. There is no decision.
(Rulebook, p. 7.)

**I-20 A spare Second Chance.** A player who already holds one and receives
another must give it to another active player who holds none. With exactly
one such player it goes to them automatically. With two or more there is a
"gift" decision, options in ascending seat order. With none it goes straight
to the discard pile.
(Rulebook, p. 7.)

**I-21 Using a Second Chance.** Using it is automatic, not a choice. When a
player holding a Second Chance receives a number already in their line, the
Second Chance and the duplicate go to the discard pile at once. The player
stays in the round with their line unchanged and no Second Chance. They may
get and keep another one later.
(Rulebook, p. 7.)

**I-22 A Second Chance revealed in a Flip Three.** It is dealt with at once,
not deferred, since only Freeze and Flip Three are deferred. If the target
has none, they keep it and it protects them for the rest of the same Flip
Three. "May be set aside and used" is read as permission, not an option. If
the target already holds one, the spare is given away at once (I-20),
before the next card is flipped.
(Rulebook, p. 7.)

## Bust, Flip 7 and the end of a round

**I-23 Bust.** A player busts on receiving a number already in their line
(including a second 0) without a Second Chance. A busted player scores 0. All
their cards, including the duplicate that busted them, stay in front of them
until the end of the round. Modifier and action cards never cause a bust,
even duplicate modifiers in multi-deck games.
(Rulebook, pp. 1, 3 and 8.)

**I-24 Flip 7 ends the round immediately.** The seventh distinct number ends
the round at that instant, in the deal, on a Hit, or in the middle of a Flip
Three. Any Flip Three cards still to flip are not flipped, and deferred
action cards are not played.
(Rulebook, pp. 6 and 9.)

**I-25 Players still in when the round ends score.** When the round ends by a
Flip 7 or by OUT, every player still active scores the cards in front of
them, as if they had stayed. Their status in the round entry is "in"
**(format)**, and so is the status of the player who completed seven numbers.
(Rulebook, p. 1.)

**I-26 The round ends as soon as nobody is active,** even mid-deal or while
deferred action cards are waiting.
(Rulebook, p. 9.)

## Scoring

**I-27 Formula.** The round score is the sum of the number cards, doubled for
each x2 card (I-29), plus every +2..+10 card, plus 15 for seven numbers. It
is 0 if busted. Frozen and stayed players score the cards they had when they
left the round. Second Chance, Freeze and Flip Three cards are worth nothing.
(Rulebook, p. 10.)

**I-28 x2 and the seven-card bonus.** x2 doubles only the sum of the number
cards. The +2..+10 cards are added after doubling, and the 15-point bonus is
added last and is not doubled. The order in which the cards arrived does not
matter.
(Rulebook, p. 8.)

The rulebook's worked examples agree: 3+11+5+7+10 = 36, with x2 = 72, with
+10 = 46, and seven numbers 3+11+5+7+10+9+4 + 15 = 64.

**I-29 Several x2 cards (multi-deck only).** Each x2 card doubles: two give
x4, three give x8. The card's text is applied once per card. A single deck has
only one x2, so this matters only for `decks` >= 2. Step 2 of the scoring could
instead be read as doubling once at most.

**I-30 Modifier-only hands.** A player with modifiers and no numbers scores
the +N cards. An x2 alone scores 0, since there is nothing to double.
(Rulebook, p. 8.)

## Deck handling between and within rounds

**I-31 After a round.** Every card in front of every player goes to the
discard pile, whatever their status: numbers, modifiers, unused Second
Chances, action cards, busting cards and unplayed deferred cards. The draw
pile is not reshuffled. It carries over to the next round, and the deal
passes to the left (seat + 1).
(Rulebook, pp. 7 and 12.)

**I-32 Reshuffling.** A new draw pile is formed only when a card must be
taken and the draw pile is empty, never as soon as it empties
**(format, and consistent with the rulebook's text on reshuffling mid-round)**. The new
draw pile is the whole discard pile, which then becomes empty. That includes
earlier rounds' cards and cards discarded earlier in the same round: a used
Second Chance and its duplicate, or a spare Second Chance nobody could take.
Cards in front of players are not included, whatever their status.
(Rulebook, p. 12.)

**I-33 OUT and the per-round card limit (format).** When a card must be taken,
the round ends at once and is scored as it stands (I-25) in either of two
cases. The stream shows "OUT" at that point in both.
- (a) The draw pile and the discard pile are both empty.
- (b) This round has already taken 376 x `decks` cards from the draw pile
  (376 = 4 x 94). Every card taken in the round counts, the deal's cards
  included. Reshuffle markers do not count. The counter restarts at 0 at the
  start of every round.

Any unfinished Flip Three or deferred action cards are abandoned. The limit
is checked first, before any reshuffle. So when a round reaches the limit
with an empty draw pile, the stream shows "OUT", not a reshuffle marker.

The rulebook allows an endless round, which is why case (b) exists. If the
only cards left to draw are a Second Chance and a duplicate of a number a
player holds, a player who keeps hitting draws them alternately for ever.
Using the Second Chance sends both to the discard pile, which becomes the
draw pile again (I-21, I-32). The rulebook says nothing about this.

## End of the game

**I-34 Game end.** After each round, if any total is at least the target
(200 in the rulebook, the trace's `target` here), the game ends and the
highest total wins. Several players tied on the highest total are all winners
**(format)**. Otherwise, if `max_rounds` rounds have been played, the game
stops with `capped` true and the highest totals win **(format)**. The target
is checked first, so a game that reaches the target in its last allowed round
is not capped.
(Rulebook, p. 12.)

## Checker conventions (not rules)

**C-1 Indices.** All indices in reports are 0-based. `round` is the index
into the `rounds` list. `stream_index` and `decision_index` are the positions
of the next unconsumed stream item and decision record when the divergence
was found, so for a mismatched item it is that item's index. For round-entry
divergences, they are the positions at the end of that round.

**C-2 Order of checks.**
1. While playing, every stream item and decision record is checked as it is
   consumed, and the game stops at the first mismatch. The engine never
   starts a round that the trace's `rounds` list does not contain.
2. The per-round entries of both sides are compared, first round first. In
   each round the order is dealer, then status, then score, then total,
   seats in ascending order. Status comes before score because a status
   difference usually explains a score difference.
3. Round count (also reported when the trace stops before the engine's game
   is over).
4. Leftover stream items (`extra_stream`), then leftover decisions
   (`extra_decisions`).
5. `winners` (compared as sets), then `capped`.

Scores never influence play, only when the game ends. Steps 1 to 3 together
mean a scoring difference is reported as `round_score` or `round_total` in
the round where it first appears, rather than as an `extra_stream` or
`stream_exhausted` at the end of the game.

**C-3 Divergence kinds.**
- `stream_card_not_in_pile`: the stream card is not in the engine's draw pile.
- `unexpected_reshuffle`: a reshuffle marker while the engine's draw pile is not empty.
- `missing_reshuffle`: a card where the engine has to reshuffle.
- `reshuffle_composition`: the marker's cards differ from the engine's new draw pile.
- `unexpected_out`: OUT while the engine still has cards in the draw or
  discard pile and the round is below its card limit.
- `missing_out`: anything but OUT when the engine has no card anywhere or the
  round has reached its card limit (I-33).
- `stream_exhausted`: the stream ended while the engine needs a card.
- `stream_bad_item`: an item that is not a card token, OUT or a valid reshuffle marker.
- `decision_kind`, `decision_seat`, `decision_card`, `decision_options`: the
  next record does not match the decision the engine needs. Checked in that
  order.
- `decision_bad_choice`: the choice is not among the options.
- `decision_bad_record`: a malformed record.
- `decisions_exhausted`: the decisions ended while the engine needs one.
- `round_dealer`, `round_status`, `round_score`, `round_total`, `round_count`.
- `extra_stream`, `extra_decisions`, `winners`, `capped`.
- `bad_trace`: the line is not JSON, or lacks the fields needed to start.

**C-4 Defaults.** Missing `decks`, `target`, `max_rounds` and `first_dealer`
default to 1, 200, 1000 and 0. Missing `players`, `stream`, `decisions` or
`rounds` gives `bad_trace`.

**C-5 Report.** `rounds` holds the engine's own round entries (partial if
play diverged). `winners` and `capped` are `null` when the engine's game did
not finish. `state` lists each seat as `s<seat> <status>[cards] t=<total>`:
numbers, then modifiers, `SC` for a kept Second Chance, action cards played
on the player, `(card)` for a set-aside deferred card, and `!card` for the
busting card. Then come the dealer, the draw and discard pile sizes, and
`taken=N/L`: the cards this round has taken and the round's limit (I-33). At
the end of a round it is the state just before the cards are discarded.

## Wording in the rulebook that is contradictory or inconsistent

- **Active players and frozen players.** The definition of an active player
  (p. 6) and the first end condition (p. 9) name only busting and staying.
  Freeze, though, puts the player "out of the round". Resolved by I-9.
- **Second Chance is listed among the action cards**, which can be played on
  any active player. Yet its own text says to keep it, and it may be given away
  only when it is a spare. Resolved by I-19.
- **A Second Chance in a Flip Three "may be set aside and used"** (p. 7), which
  sounds optional, against the order to keep the card and the mandatory
  spare-card rule. Resolved by I-22.
- **The example on p. 5** has a player who hit four times and holds four cards.
  Four hits plus the deal card should make five. It also uses "rounds" for
  turns, while everywhere else a round is the whole hand.
- **"Dealt" is used loosely.** It means any card received, which makes it unclear
  when everyone has been dealt a card if some took Flip Three cards in the deal.
  Resolved by I-6.
- **Scoring step 2** (p. 10), read alone, would double modifiers and the bonus
  too. The note on the x2 card (p. 8) and the order of the steps limit it to the
  number cards. Resolved by I-28.
- **The box says 3 players or more**, against the challenge for one or two on the
  back. Not a rules conflict. See I-2.
