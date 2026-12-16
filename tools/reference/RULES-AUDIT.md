# Rules audit

Does the simulator play the game in the rulebook (ruleset edition 3.1; our summary is in
[docs/rules.md](../../docs/rules.md))? This file records three checks and what they found.

1. **One test per rule.** Every rule in the rulebook has a unit test in
   `crates/engine/src/tests.rs` that sets up the situation and checks the outcome.
2. **A second, independent implementation.** A separate engine in Python was written
   from the rulebook alone, without access to the simulator's code. It replays games the
   simulator recorded and checks every card, decision and score.
3. **Readings where the rulebook is silent or unclear.** The simulator can play six
   alternative readings. We measured how much each one changes the win shares that the
   paper reports.

**Result.** The two implementations agree on every one of 70,000 recorded games
(625,352 rounds). They read the rulebook the same way everywhere except one corner of
Flip Three, where the Python engine can be switched to either reading. The audit found
one real defect in the simulator, a round that could go on for ever, now fixed. With
four or six players no alternative reading moves a win share by more than 0.2 percentage points.
With three, one of them costs the heuristic 0.48 points.

## 1. Rule-by-rule tests

| Rule (rulebook wording, summarised) | Engine test |
|---|---|
| The dealer deals one card to each player, starting on their left and ending with themself | `deal_starts_left_of_the_dealer_and_ends_with_the_dealer` |
| The deal passes to the left after each round | `the_deal_passes_left_every_round` |
| An action card in the deal is resolved at once; a frozen player gets no more cards | `freeze_in_the_deal_skips_the_frozen_player` |
| A number you already hold busts you for 0 | `duplicate_number_busts` |
| Seven different numbers end the round for everyone, with 15 extra points | `seven_numbers_end_the_round_for_everyone` |
| Freeze: the target banks their points and is out | `a_frozen_player_banks_their_points` |
| Flip Three: take three cards; Freeze and Flip Three among them wait until after; Second Chance can be used at once | `flip_three_defers_actions_and_keeps_second_chance` |
| Flip Three stops early on a bust, and the waiting cards are dropped | `flip_three_stops_early_on_bust`, `flip_three_stops_on_bust_and_drops_deferred_actions` |
| Flip Three stops early on a seventh number | `flip_three_stops_at_seven_numbers` |
| A Flip Three among the three cards is played after the first finishes | `nested_flip_three_resolves_after_the_first` |
| The only active player must target themself | `only_active_player_must_target_themself` |
| Second Chance cancels one duplicate; both are discarded | `second_chance_absorbs_one_duplicate` |
| A second Second Chance is given to another active player | `spare_second_chance_is_given_away`, `a_second_chance_drawn_in_flip_three_while_holding_one_is_given_away` |
| ... or discarded if nobody can take it | `a_spare_second_chance_nobody_can_take_is_discarded` |
| Unused Second Chances are discarded at the end of the round | `unused_second_chances_are_discarded_at_the_end_of_the_round` |
| Modifiers never bust you and do not count towards seven | `modifiers_never_bust_and_do_not_count_towards_seven` |
| You may stay with only a modifier and score it | `a_player_may_stay_with_only_a_modifier_and_scores_it` |
| Scoring order: numbers, x2 on numbers only, then + modifiers, then the bonus (the rulebook's worked examples) | `rulebook_scoring_examples` |
| A mid-round reshuffle leaves the cards in front of players where they are | `a_reshuffle_mid_round_leaves_the_cards_in_front_of_players` |
| The deck is not reshuffled between rounds | `the_deck_is_not_reshuffled_between_rounds` |
| The game ends after the round in which someone reaches 200; the most points win | `the_game_ends_after_the_round_and_the_most_points_win` |
| Every card is accounted for, and games finish | `cards_are_conserved_and_games_finish` |
| A round that could repeat for ever is cut off (see section 3) | `endless_second_chance_loop_is_capped` |

## 2. The independent reference engine

`flip7_ref.py` was written by a separate AI agent (Claude) that was given only the rulebook
and a description of the trace format. It never saw the simulator's code. It lists every
choice it had to make where the rulebook is silent or ambiguous in `INTERPRETATIONS.md`
(I-1 to I-34), and has its own tests (`test_flip7_ref.py`, 37 tests).

`sim trace` plays games with a wide mix of strategies and player counts and records:

- every card drawn, in order;
- every reshuffle, with the new pile's composition;
- every decision: hit or stay, the target of each action card, and who receives a
  spare Second Chance, with the options that were open;
- each round's dealer, scores, statuses and totals.

The reference replays each game and checks every step: the next card, whose decision it
is and what kind, which targets were legal, every round's scores, the reshuffles and
the winner.

The strategies in the traces:

- random hitting at several rates;
- the round-optimal table;
- strategy-card variants;
- random targeting;
- bold thresholds with frequent Flip Three on yourself.

Player counts run from 1 to 36. Most games have 2 to 8 players, and games with 19 or
more use two decks.

| Trace | Games | Rounds | Result |
|---|---|---|---|
| `sim trace --games 20000 --seed 1` | 20,000 | 179,129 | all match |
| `sim trace --games 50000 --seed 2` | 50,000 | 446,223 | all match |

The first trace alone has:

- 5.26 million cards and 4.28 million decisions;
- 46,073 reshuffles and 2,078 two-deck games;
- 7,391 Second Chance gifts and 63,200 action cards played on oneself;
- 99 tied games, and 2 rounds that ended because no card could be taken.

**The one difference in reading** (I-16). Suppose a player is resolving a Flip Three
and busts during a second Flip Three that came up among its cards. What happens to the
Freeze and Flip Three cards still waiting from the first? The rulebook says waiting
cards are played "only if the player hasn't busted". The simulator drops them, because
the player has busted. The reference, by default, drops them only when the bust comes
among the first Flip Three's own three cards. With the reference's default the traces
differ in 87 of 20,000 and 241 of 50,000 games, every one of them at this point. With
`--nested-bust-cancels` (the simulator's reading) every game matches. The simulator can
also play the reference's reading (variant 4 below). The choice moves no win share by
more than 0.01 points.

To repeat the check:

```sh
sim trace --games 20000 --seed 1 --out sim-cache/trace.jsonl
python tools/reference/flip7_ref.py sim-cache/trace.jsonl --nested-bust-cancels
python -m unittest discover tools/reference
```

## 3. The defect found: a round that never ends

The first trace hung at game 2,392, which had 18 players and one deck. Suppose the only
cards left to draw are a Second Chance and a duplicate of a number some player holds,
and that player keeps hitting. They draw the Second Chance, then the duplicate, which
uses it up, and both go to the discard pile. The discard pile becomes the draw pile
again, and the same two cards come round for ever. The rulebook does not cover this.
Both engines now end the round, scored as it stands, once it has taken 376 cards per
deck (four times the deck). In the first trace, 2 of the 179,129 rounds ended because
no card could be taken, by this limit or with both piles empty, both in games of 18
players sharing one deck. The test
`endless_second_chance_loop_is_capped` builds the loop. The GPU kernel has the same
limit, and the CPU and GPU still agree card for card (`sim-gpu` parity tests).

## 4. Readings where the rulebook is silent or unclear

`Config.rules` holds bit flags for six alternative readings (`sim_engine::variant`, CPU
only). The standard reading is the one the reference engine also chose, except for
variant 4.

| # | Alternative reading | Standard reading |
|---|---|---|
| 1 | A tie for the most points after 200 is broken by playing more rounds | Tied players share the win (the rulebook does not say) |
| 2 | The deal skips a player who already has cards from a Flip Three in the deal | Every active player gets a deal card (I-6) |
| 3 | A used Second Chance, its duplicate and an unwanted spare stay on the table until the round ends | They go to the discard pile at once, so a mid-round reshuffle includes them (I-32) |
| 4 | A bust in a nested Flip Three keeps the outer Flip Three's waiting cards | They are dropped (see section 2) |
| 5 | A player keeps hitting until they stay or bust, then the next player goes | One card per turn, round the table |
| 6 | A duplicate cancelled by a Second Chance does not count as one of the three Flip Three cards | It counts |

`sim variants --players N` plays the same deals under each reading. In each game one
seat plays the strategy (the paper's heuristic, or "stay at 25") and the others play
the round-optimal table. Win share of that seat (%):

| Reading | 3 players: heuristic | stay at 25 | 4 players: heuristic | stay at 25 | 6 players: heuristic | stay at 25 |
|---|---|---|---|---|---|---|
| standard | 38.79 | 35.97 | 30.76 | 27.85 | 22.33 | 19.50 |
| 1 ties replayed | 38.81 | 35.98 | 30.79 | 27.86 | 22.37 | 19.51 |
| 2 deal skips | 38.80 | 35.98 | 30.77 | 27.86 | 22.34 | 19.50 |
| 3 discards wait | 38.79 | 35.98 | 30.76 | 27.86 | 22.35 | 19.51 |
| 4 nested bust keeps | 38.79 | 35.97 | 30.76 | 27.85 | 22.33 | 19.50 |
| 5 whole turns | 38.31 | 35.81 | 30.58 | 27.67 | 22.37 | 19.33 |
| 6 cancelled not counted | 38.76 | 35.98 | 30.71 | 27.85 | 22.30 | 19.49 |

Games: 10 million per seat at 4 players and 5 million at 3 and 6, so each entry is good
to about 0.01 to 0.02 points. Rows share deals, so differences between rows are tighter
still.

The largest change is 0.48 points: whole turns at three players cost the heuristic that much.
With four and six players the same reading changes a win share by up to 0.18, and no other
reading changes one by more than 0.05. The heuristic leads "stay at 25" by 2.8 to 2.9 points
under the standard reading, and by at least 2.5 under every other. None of the paper's
conclusions depends on how these gaps in the rulebook are filled.
