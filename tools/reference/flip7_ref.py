#!/usr/bin/env python3
"""Reference rules engine and trace checker for the card game Flip 7.

An independent reference implementation of the Flip 7 rules (rulebook
"ruleset edition 3.1"), written from the rulebook alone, used to check game
traces written by another implementation. Wherever the rulebook is ambiguous
or silent, the choice made is listed in INTERPRETATIONS.md next to this file;
comments refer to its entries as [I-n] and [C-n].

Usage:
    python tools/reference/flip7_ref.py TRACE.jsonl [--report REPORT.jsonl]

The trace holds one game per line. For each game the checker replays the game
with this engine, taking every card from the trace's stream and every genuine
choice from the trace's decisions, and reports the first place where the trace
and the engine disagree. Exit status: 0 if every game matches, 1 if any game
diverges.

In reports, rounds, stream positions and decision positions are 0-based.
Python 3 standard library only.
"""

import argparse
import json
import random
import sys
from collections import Counter

# --------------------------------------------------------------------- cards

NUMBER_CARDS = tuple(str(value) for value in range(13))   # "0" .. "12"
PLUS_CARDS = ("+2", "+4", "+6", "+8", "+10")
TIMES_TWO = "x2"
MODIFIER_CARDS = PLUS_CARDS + (TIMES_TWO,)
FREEZE = "FREEZE"
FLIP_THREE = "FLIP3"
SECOND_CHANCE = "SECOND"
ALL_CARDS = NUMBER_CARDS + MODIFIER_CARDS + (FREEZE, FLIP_THREE, SECOND_CHANCE)

NUMBER_SET = frozenset(NUMBER_CARDS)
MODIFIER_SET = frozenset(MODIFIER_CARDS)
CARD_SET = frozenset(ALL_CARDS)

# Player status within a round. "in" means still active. [I-9]
IN, STAYED, FROZEN, BUSTED = "in", "stayed", "frozen", "busted"

# Most cards one round may take from the draw pile, per deck in play. [I-33]
ROUND_CARD_LIMIT_PER_DECK = 4 * 94

# Reading of "(but only if the player hasn't busted)" for deferred cards [I-16]. False (this
# implementation's own reading): only a bust during the three cards cancels them. True (the
# simulator's reading, added after the trace comparison found the difference): a bust at any
# time before a deferred card is played, including during a nested Flip Three that the
# player played on themself, cancels it and the rest. Set with --nested-bust-cancels.
NESTED_BUST_CANCELS = False


def deck_composition(decks=1):
    """The cards of `decks` copies of the 94-card deck, as a Counter. [I-1]"""
    one = Counter({"0": 1})
    for value in range(1, 13):
        one[str(value)] = value            # one 1, two 2s, ..., twelve 12s
    for card in MODIFIER_CARDS:
        one[card] = 1                      # +2 +4 +6 +8 +10 x2, one of each
    for card in (FREEZE, FLIP_THREE, SECOND_CHANCE):
        one[card] = 3
    assert sum(one.values()) == 94
    return Counter({card: count * decks for card, count in one.items()})


def pile_size(pile):
    return sum(pile.values())


def pile_text(pile):
    """A Counter of cards as text, in a fixed card order."""
    parts = [f"{card}x{pile[card]}" for card in ALL_CARDS if pile[card]]
    return " ".join(parts) if parts else "empty"


# --------------------------------------------------------------- exceptions

class RoundOver(Exception):
    """Ends a round at once: a Flip 7 ("flip7"), no card left anywhere ("out"),
    or the round's card limit reached ("card_limit")."""

    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


class Divergence(Exception):
    """The trace disagrees with the engine."""

    def __init__(self, kind, detail):
        super().__init__(f"{kind}: {detail}")
        self.kind = kind
        self.detail = detail


# --------------------------------------------------------------------- seat

class Seat:
    """The cards one player has in front of them during a round, and their status."""

    def __init__(self):
        self.status = IN
        self.numbers = []         # number cards in the line, as ints; always distinct
        self.modifiers = []       # "+2" .. "+10" and "x2"
        self.second_chance = []   # the Second Chance being kept (at most one)
        self.actions = []         # Freeze / Flip Three cards played on this player [I-10]
        self.set_aside = []       # Freeze / Flip Three revealed in a Flip Three, not yet played [I-15, I-17]
        self.bust_card = None     # the duplicate number that busted this player [I-23]

    def cards(self):
        """Every card physically in front of this player."""
        cards = [str(value) for value in self.numbers]
        cards += self.modifiers + self.second_chance + self.actions + self.set_aside
        if self.bust_card is not None:
            cards.append(self.bust_card)
        return cards

    def has_card_in_front(self):
        """May this player Stay? Any card in front of them counts. [I-11]"""
        return bool(self.cards())

    def score(self):
        """Points for the round. [I-27, I-28, I-29, I-30]"""
        if self.status == BUSTED:
            return 0
        points = sum(self.numbers)
        for card in self.modifiers:
            if card == TIMES_TWO:
                points *= 2
        for card in self.modifiers:
            if card != TIMES_TWO:
                points += int(card[1:])
        if len(self.numbers) == 7:
            points += 15
        return points

    def summary(self):
        parts = [str(value) for value in self.numbers] + self.modifiers
        if self.second_chance:
            parts.append("SC")
        parts += self.actions
        parts += [f"({card})" for card in self.set_aside]
        if self.bust_card is not None:
            parts.append(f"!{self.bust_card}")
        return f"{self.status}[{' '.join(parts)}]"


# --------------------------------------------------------------------- game

class Game:
    """One game of Flip 7.

    `feed` decides which card comes off the draw pile (and is told about
    reshuffles and OUT); `decider` makes the players' genuine choices. Both
    are asked only when the rules call for it, so the same engine replays a
    trace (TraceFeed / TraceDecider) or plays at random (RandomFeed /
    RandomDecider).
    """

    def __init__(self, players, feed, decider, decks=1, target=200, max_rounds=1000,
                 first_dealer=0, deck=None):
        if players < 1:
            raise ValueError("need at least one player")
        self.players = players
        self.feed = feed
        self.decider = decider
        self.target = target
        self.max_rounds = max_rounds
        start = deck_composition(decks) if deck is None else Counter(deck)
        self.draw_pile = +start               # drops zero counts
        self.discard_pile = Counter()
        self.card_count = pile_size(self.draw_pile)
        self.round_card_limit = ROUND_CARD_LIMIT_PER_DECK * decks     # [I-33]
        self.cards_this_round = 0
        self.dealer = first_dealer % players
        self.totals = [0] * players
        self.seats = None                     # list of Seat while a round is being played
        self.rounds = []                      # one entry per round, in the trace format
        self.round_states = []                # state summary at the end of each round
        self.round_endings = []               # "flip7", "out" or "no_active" per round
        self.over = False
        self.winners = None
        self.capped = None

    # ------------------------------------------------------------ game flow

    def play(self):
        while not self.over:
            self.play_round()

    def play_round(self):
        """Play one round with the current dealer, record it, then end the game or pass the deal."""
        if self.over:
            raise RuntimeError("the game is over")
        self.seats = [Seat() for _ in range(self.players)]
        self.cards_this_round = 0
        ending = "no_active"
        try:
            self._deal()
            self._take_turns()
        except RoundOver as over:
            ending = over.reason
        scores = [seat.score() for seat in self.seats]
        for seat, points in enumerate(scores):
            self.totals[seat] += points
        entry = {"dealer": self.dealer,
                 "score": scores,
                 "status": [seat.status for seat in self.seats],
                 "total": list(self.totals)}
        self.rounds.append(entry)
        self.round_endings.append(ending)
        self.round_states.append(self.state_summary())
        for seat in self.seats:                       # every card of the round is set aside [I-31]
            self.discard_pile.update(seat.cards())
        self.seats = None
        if pile_size(self.draw_pile) + pile_size(self.discard_pile) != self.card_count:
            raise AssertionError("engine bug: cards were lost or created")
        best = max(self.totals)
        if best >= self.target or len(self.rounds) >= self.max_rounds:     # [I-34]
            self.over = True
            self.capped = best < self.target
            self.winners = [seat for seat, total in enumerate(self.totals) if total == best]
        else:
            self.dealer = (self.dealer + 1) % self.players                 # [I-31]
        return entry

    def _deal(self):
        """One card to each player in turn, starting left of the dealer. [I-3, I-5, I-6, I-7]"""
        for offset in range(1, self.players + 1):
            seat = (self.dealer + offset) % self.players
            if self.seats[seat].status != IN:
                continue                      # frozen or busted earlier in the deal [I-5]
            self._receive(seat, self._take_card())

    def _take_turns(self):
        """Hit or Stay, in turn order from the dealer's left, until nobody is active. [I-8, I-26]"""
        seat = self.dealer
        while self._active():
            seat = (seat + 1) % self.players
            player = self.seats[seat]
            if player.status != IN:
                continue
            if player.has_card_in_front():
                hit = self.decider.hit(self, seat)
            else:
                hit = True                    # nothing in front of them: they may not Stay [I-11]
            if hit:
                self._receive(seat, self._take_card())
            else:
                player.status = STAYED

    # ------------------------------------------------------------ cards

    def _take_card(self):
        """Take the top card of the draw pile, reshuffling the discard pile if needed. [I-32, I-33]"""
        if self.cards_this_round >= self.round_card_limit:
            self.feed.out(self)               # checked before any reshuffle
            raise RoundOver("card_limit")
        if not self.draw_pile:
            if not self.discard_pile:
                self.feed.out(self)
                raise RoundOver("out")
            self.draw_pile, self.discard_pile = self.discard_pile, Counter()
            self.feed.reshuffle(self, Counter(self.draw_pile))
        card = self.feed.card(self, self.draw_pile)
        if self.draw_pile[card] <= 0:
            raise Divergence("stream_card_not_in_pile", f"{card} is not in the draw pile")
        self.draw_pile[card] -= 1
        if not self.draw_pile[card]:
            del self.draw_pile[card]
        self.cards_this_round += 1
        return card

    def _receive(self, seat, card, pending=None):
        """`seat` gets `card`, just taken from the draw pile.

        Inside a Flip Three, `pending` is the list that collects the Freeze and
        Flip Three cards to resolve after the three cards. [I-14, I-15]
        """
        player = self.seats[seat]
        if card in NUMBER_SET:
            value = int(card)
            if value not in player.numbers:
                player.numbers.append(value)
                if len(player.numbers) == 7:
                    raise RoundOver("flip7")                  # [I-24]
            elif player.second_chance:                        # [I-21]
                self.discard_pile[player.second_chance.pop()] += 1
                self.discard_pile[card] += 1
            else:                                             # [I-23]
                player.bust_card = card
                player.status = BUSTED
        elif card in MODIFIER_SET:
            player.modifiers.append(card)
        elif card == SECOND_CHANCE:
            if not player.second_chance:
                player.second_chance.append(card)             # [I-19, I-22]
            else:
                self._give_away_second_chance(seat, card)     # [I-20, I-22]
        elif pending is not None:
            player.set_aside.append(card)                     # [I-15]
            pending.append(card)
        else:
            self._play_action(seat, card)                     # [I-4]

    def _play_action(self, holder, card):
        """`holder` plays a Freeze or Flip Three on an active player. [I-4, I-10, I-12, I-13]"""
        options = self._active()
        assert options, "an action card is only played while someone is active"
        if len(options) == 1:
            target = options[0]
        else:
            target = self.decider.target(self, holder, card, options)
        receiver = self.seats[target]
        receiver.actions.append(card)
        if card == FREEZE:
            receiver.status = FROZEN
        else:
            self._flip_three(target)

    def _flip_three(self, target):
        """`target` takes the next three cards one at a time. [I-14 .. I-18]"""
        player = self.seats[target]
        pending = []
        for _ in range(3):
            self._receive(target, self._take_card(), pending)   # a Flip 7 raises RoundOver
            if player.status == BUSTED:
                return            # stop; the set-aside cards stay in front of them unplayed [I-17]
        for card in pending:      # in the order revealed, played by the target [I-15, I-16]
            if NESTED_BUST_CANCELS and player.status == BUSTED:
                return            # busted in a nested Flip Three: the rest stay unplayed [I-16]
            if not self._active():
                return            # nobody can be targeted: the round is over [I-18]
            player.set_aside.remove(card)
            self._play_action(target, card)

    def _give_away_second_chance(self, holder, card):
        """`holder` already has a Second Chance and gets another. [I-20]"""
        options = [seat for seat in self._active()
                   if seat != holder and not self.seats[seat].second_chance]
        if not options:
            self.discard_pile[card] += 1
            return
        if len(options) == 1:
            receiver = options[0]
        else:
            receiver = self.decider.gift(self, holder, options)
        self.seats[receiver].second_chance.append(card)

    def _active(self):
        return [seat for seat, player in enumerate(self.seats) if player.status == IN]

    # ------------------------------------------------------------ reporting

    def state_summary(self):
        """Every seat's cards, status and total, the dealer and the pile sizes."""
        parts = []
        for seat in range(self.players):
            cards = "" if self.seats is None else " " + self.seats[seat].summary()
            parts.append(f"s{seat}{cards} t={self.totals[seat]}")
        parts.append(f"dealer={self.dealer} draw={pile_size(self.draw_pile)} "
                     f"discard={pile_size(self.discard_pile)} "
                     f"taken={self.cards_this_round}/{self.round_card_limit}")
        return "; ".join(parts)

    def round_limit_reached(self):
        return self.cards_this_round >= self.round_card_limit

    def taken_text(self):
        return f"this round has taken {self.cards_this_round} of at most {self.round_card_limit} cards"


# ------------------------------------------------------- trace feed/decider

def stream_item_kind(item):
    if isinstance(item, str):
        if item == "OUT":
            return "out"
        return "card" if item in CARD_SET else "bad"
    if isinstance(item, dict) and list(item) == ["reshuffle"] and isinstance(item["reshuffle"], dict):
        return "reshuffle"
    return "bad"


class TraceFeed:
    """Cards from a trace's stream, each checked against the engine's piles."""

    def __init__(self, stream):
        self.stream = stream
        self.pos = 0              # index of the next stream item

    def _peek(self, wanted):
        if self.pos >= len(self.stream):
            raise Divergence("stream_exhausted",
                             f"the engine needs {wanted} but the stream ended after {len(self.stream)} items")
        return self.stream[self.pos]

    def card(self, game, pile):
        item = self._peek("a card")
        kind = stream_item_kind(item)
        if kind == "reshuffle":
            raise Divergence("unexpected_reshuffle",
                             f"stream has a reshuffle marker but the engine's draw pile still holds "
                             f"{pile_size(pile)} cards")
        if kind == "out":
            raise Divergence("unexpected_out",
                             f"stream has OUT but the engine's draw pile still holds {pile_size(pile)} cards "
                             f"and {game.taken_text()}")
        if kind != "card":
            raise Divergence("stream_bad_item", f"unrecognised stream item {item!r}")
        if pile[item] <= 0:
            raise Divergence("stream_card_not_in_pile",
                             f"stream card {item} is not in the engine's draw pile ({pile_text(pile)})")
        self.pos += 1
        return item

    def reshuffle(self, game, new_pile):
        item = self._peek("a reshuffle marker")
        kind = stream_item_kind(item)
        if kind == "card":
            raise Divergence("missing_reshuffle",
                             f"the engine's draw pile is empty and it reshuffles the discard pile "
                             f"({pile_text(new_pile)}), but the stream has card {item}")
        if kind == "out":
            raise Divergence("unexpected_out",
                             f"stream has OUT but the engine has {pile_size(new_pile)} discarded cards "
                             f"to reshuffle ({pile_text(new_pile)}) and {game.taken_text()}")
        if kind != "reshuffle":
            raise Divergence("stream_bad_item", f"unrecognised stream item {item!r}")
        claimed = Counter()
        for card, count in item["reshuffle"].items():
            if card not in CARD_SET or not isinstance(count, int) or isinstance(count, bool) or count < 0:
                raise Divergence("stream_bad_item", f"bad reshuffle marker {item!r}")
            if count:
                claimed[card] = count
        if claimed != new_pile:
            differences = [f"{card}: engine {new_pile[card]}, trace {claimed[card]}"
                           for card in ALL_CARDS if new_pile[card] != claimed[card]]
            raise Divergence("reshuffle_composition",
                             "new draw pile differs: " + "; ".join(differences))
        self.pos += 1

    def out(self, game):
        item = self._peek("OUT")
        if stream_item_kind(item) != "out":
            if game.round_limit_reached():
                why = f"{game.taken_text()}, the limit"
            else:
                why = "the engine has no card in the draw or discard pile"
            raise Divergence("missing_out", f"{why}, so it expects OUT, but the stream has {item!r}")
        self.pos += 1


class TraceDecider:
    """Players' choices from a trace's decisions, each checked against the engine's state."""

    def __init__(self, decisions):
        self.decisions = decisions
        self.pos = 0              # index of the next decision record

    def _expect(self, seat, kind, card=None, options=None):
        wanted = {"seat": seat, "kind": kind}
        if card is not None:
            wanted["card"] = card
        if options is not None:
            wanted["options"] = options
        if self.pos >= len(self.decisions):
            raise Divergence("decisions_exhausted",
                             f"the engine needs a decision {json.dumps(wanted)} but the decisions ended "
                             f"after {len(self.decisions)} records")
        record = self.decisions[self.pos]
        if not isinstance(record, dict):
            raise Divergence("decision_bad_record", f"decision record {record!r} is not an object")
        problem = None
        if record.get("kind") != kind:
            problem = "decision_kind"
        elif record.get("seat") != seat or isinstance(record.get("seat"), bool):
            problem = "decision_seat"
        elif card is not None and record.get("card") != card:
            problem = "decision_card"
        elif options is not None and record.get("options") != options:
            problem = "decision_options"
        if problem:
            raise Divergence(problem, f"the engine expects {json.dumps(wanted)}, the trace has "
                                      f"{json.dumps(record)}")
        return record

    def _choice(self, record, options):
        choice = record.get("choice")
        if isinstance(choice, bool) or choice not in options:
            raise Divergence("decision_bad_choice",
                             f"choice {choice!r} is not one of the options {options}")
        self.pos += 1
        return choice

    def hit(self, game, seat):
        record = self._expect(seat, "hit")
        value = record.get("hit")
        if not isinstance(value, bool):
            raise Divergence("decision_bad_record", f"hit record without a true/false 'hit': {record!r}")
        self.pos += 1
        return value

    def target(self, game, seat, card, options):
        return self._choice(self._expect(seat, "target", card, options), options)

    def gift(self, game, seat, options):
        return self._choice(self._expect(seat, "gift", options=options), options)


# ------------------------------------------------------ random feed/decider

class RandomFeed:
    """Draws a uniformly random card from the draw pile and records the stream."""

    def __init__(self, rng):
        self.rng = rng
        self.stream = []

    def card(self, game, pile):
        cards = [card for card in ALL_CARDS if pile[card]]
        card = self.rng.choices(cards, weights=[pile[card] for card in cards])[0]
        self.stream.append(card)
        return card

    def reshuffle(self, game, new_pile):
        self.stream.append({"reshuffle": {card: new_pile[card] for card in ALL_CARDS if new_pile[card]}})

    def out(self, game):
        self.stream.append("OUT")


class RandomDecider:
    """Makes every genuine choice at random and records the decisions."""

    def __init__(self, rng, hit_probability=0.6):
        self.rng = rng
        self.hit_probability = hit_probability
        self.decisions = []

    def hit(self, game, seat):
        value = self.rng.random() < self.hit_probability
        self.decisions.append({"seat": seat, "kind": "hit", "hit": value})
        return value

    def target(self, game, seat, card, options):
        choice = self.rng.choice(options)
        self.decisions.append({"seat": seat, "kind": "target", "card": card,
                               "options": list(options), "choice": choice})
        return choice

    def gift(self, game, seat, options):
        choice = self.rng.choice(options)
        self.decisions.append({"seat": seat, "kind": "gift", "options": list(options), "choice": choice})
        return choice


def self_play(game_id, players, decks=1, target=200, max_rounds=1000, first_dealer=0,
              seed=None, hit_probability=0.6):
    """Play one game with random cards and random choices. Returns (trace, game)."""
    rng = random.Random(seed)
    feed = RandomFeed(rng)
    decider = RandomDecider(rng, hit_probability)
    game = Game(players, feed, decider, decks=decks, target=target, max_rounds=max_rounds,
                first_dealer=first_dealer)
    game.play()
    trace = {"game": game_id, "players": players, "decks": decks, "target": target,
             "max_rounds": max_rounds, "first_dealer": first_dealer,
             "stream": feed.stream, "decisions": decider.decisions,
             "rounds": game.rounds, "winners": game.winners, "capped": game.capped}
    return trace, game


# ------------------------------------------------------------------ checker

def divergence_record(kind, round_index, stream_index, decision_index, detail, state):
    return {"kind": kind, "round": round_index, "stream_index": stream_index,
            "decision_index": decision_index, "detail": detail, "state": state}


def _is_int(value):
    return isinstance(value, int) and not isinstance(value, bool)


def trace_format_problem(trace):
    """Why a trace line cannot be checked at all, or None."""
    if not isinstance(trace, dict):
        return "the line is not a JSON object"
    players = trace.get("players")
    if not _is_int(players) or players < 1:
        return f"bad 'players': {players!r}"
    for field, low in (("decks", 1), ("target", 0), ("max_rounds", 1), ("first_dealer", 0)):
        if field in trace and (not _is_int(trace[field]) or trace[field] < low):
            return f"bad '{field}': {trace[field]!r}"
    if trace.get("first_dealer", 0) >= players:
        return f"'first_dealer' {trace['first_dealer']} is not a seat"
    for field in ("stream", "decisions", "rounds"):
        if not isinstance(trace.get(field), list):
            return f"missing or bad '{field}'"
    return None


def compare_rounds(game, trace_rounds, positions):
    """The first difference between the engine's round entries and the trace's, or None. [C-2]"""
    for index, (mine, theirs) in enumerate(zip(game.rounds, trace_rounds)):
        stream_index, decision_index = positions[index]

        def found(kind, detail):
            return divergence_record(kind, index, stream_index, decision_index, detail,
                                     game.round_states[index])

        if not isinstance(theirs, dict):
            return found("bad_trace", f"round entry {theirs!r} is not an object")
        if theirs.get("dealer") != mine["dealer"]:
            return found("round_dealer", f"engine dealer {mine['dealer']}, trace {theirs.get('dealer')!r}")
        for field in ("status", "score", "total"):
            kind = "round_" + field
            values = theirs.get(field)
            if not isinstance(values, list) or len(values) != len(mine[field]):
                return found(kind, f"trace {field} {values!r} does not have one entry per seat "
                                   f"(engine {mine[field]})")
            for seat, (a, b) in enumerate(zip(mine[field], values)):
                if a != b or isinstance(b, bool):
                    return found(kind, f"seat {seat}: engine {field} {a!r}, trace {b!r} "
                                       f"(engine {mine[field]}, trace {values})")
    return None


def compare_ending(game, trace, feed, decider):
    """Round count, leftover stream or decisions, winners and capped. [C-2]"""
    trace_rounds = trace["rounds"]
    played = len(game.rounds)
    state = game.state_summary()

    def found(kind, round_index, detail):
        return divergence_record(kind, round_index, feed.pos, decider.pos, detail, state)

    if not game.over:
        return found("round_count", played,
                     f"the trace ends after {len(trace_rounds)} round(s) but the game is not over "
                     f"(highest total {max(game.totals)}, target {game.target}, "
                     f"max_rounds {game.max_rounds})")
    if len(trace_rounds) != played:
        why = "the cap was reached" if game.capped else f"a total reached {game.target}"
        return found("round_count", min(played, len(trace_rounds)),
                     f"the game ends after {played} round(s) ({why}), the trace has {len(trace_rounds)}")
    stream, decisions = trace["stream"], trace["decisions"]
    if feed.pos < len(stream):
        return found("extra_stream", played,
                     f"{len(stream) - feed.pos} stream item(s) left after the game ended, the first "
                     f"is {stream[feed.pos]!r}")
    if decider.pos < len(decisions):
        return found("extra_decisions", played,
                     f"{len(decisions) - decider.pos} decision(s) left after the game ended, the first "
                     f"is {json.dumps(decisions[decider.pos])}")
    winners = trace.get("winners")
    if (not isinstance(winners, list) or not all(_is_int(w) for w in winners)
            or sorted(winners) != sorted(game.winners)):
        return found("winners", played - 1, f"engine winners {game.winners}, trace {winners!r} "
                                            f"(totals {game.totals})")
    if trace.get("capped") is not game.capped:
        return found("capped", played - 1, f"engine capped {game.capped}, trace {trace.get('capped')!r}")
    return None


def check_game(trace):
    """Replay one trace with the engine. Returns the report entry for the game. [C-1, C-2]"""
    game_id = trace.get("game") if isinstance(trace, dict) else None
    report = {"game": game_id, "match": False, "divergence": None,
              "rounds": [], "winners": None, "capped": None}
    problem = trace_format_problem(trace)
    if problem:
        report["divergence"] = divergence_record("bad_trace", None, None, None, problem, "")
        return report
    feed = TraceFeed(trace["stream"])
    decider = TraceDecider(trace["decisions"])
    game = Game(trace["players"], feed, decider, decks=trace.get("decks", 1),
                target=trace.get("target", 200), max_rounds=trace.get("max_rounds", 1000),
                first_dealer=trace.get("first_dealer", 0))
    trace_rounds = trace["rounds"]
    positions = []            # (stream position, decision position) at the end of each round
    divergence = None
    try:
        # Never start a round the trace does not list: if the engine wants more
        # rounds than the trace has, that shows up as round_count below. [C-2]
        while not game.over and len(game.rounds) < len(trace_rounds):
            game.play_round()
            positions.append((feed.pos, decider.pos))
    except Divergence as found:
        divergence = divergence_record(found.kind, len(game.rounds), feed.pos, decider.pos,
                                       found.detail, game.state_summary())
    if divergence is None:
        divergence = compare_rounds(game, trace_rounds, positions)
    if divergence is None:
        divergence = compare_ending(game, trace, feed, decider)
    report.update(match=divergence is None, divergence=divergence, rounds=game.rounds,
                  winners=game.winners, capped=game.capped)
    return report


def check_file(trace_path, report_path=None):
    """Check every game in a JSONL trace file; optionally write the report. Returns a summary dict."""
    checked = matched = 0
    kinds = Counter()
    examples = {}
    out = open(report_path, "w", encoding="utf-8", newline="\n") if report_path else None
    try:
        with open(trace_path, encoding="utf-8") as lines:
            for line_number, line in enumerate(lines, 1):
                if not line.strip():
                    continue
                try:
                    trace = json.loads(line)
                except json.JSONDecodeError as error:
                    report = {"game": None, "match": False,
                              "divergence": divergence_record("bad_trace", None, None, None,
                                                              f"line {line_number}: not JSON ({error})", ""),
                              "rounds": [], "winners": None, "capped": None}
                else:
                    report = check_game(trace)
                checked += 1
                if report["match"]:
                    matched += 1
                else:
                    kind = report["divergence"]["kind"]
                    kinds[kind] += 1
                    label = report["game"] if report["game"] is not None else f"line {line_number}"
                    if len(examples.setdefault(kind, [])) < 5:
                        examples[kind].append(label)
                if out:
                    out.write(json.dumps(report) + "\n")
    finally:
        if out:
            out.close()
    return {"checked": checked, "matched": matched, "diverged": checked - matched,
            "kinds": kinds, "examples": examples}


def format_summary(summary):
    lines = [f"games checked:   {summary['checked']}",
             f"games matching:  {summary['matched']}",
             f"games diverging: {summary['diverged']}"]
    if summary["kinds"]:
        lines.append("first divergence, by kind:")
        for kind, count in summary["kinds"].most_common():
            shown = ", ".join(str(game) for game in summary["examples"][kind])
            lines.append(f"  {kind:<24} {count:>7}   e.g. game {shown}")
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Check Flip 7 game traces against the reference rules.")
    parser.add_argument("trace", help="JSONL trace file, one game per line")
    parser.add_argument("--report", help="write one JSON line per game to this file")
    parser.add_argument("--nested-bust-cancels", action="store_true",
                        help="a bust in a nested Flip Three also cancels the remaining deferred cards [I-16]")
    args = parser.parse_args(argv)
    global NESTED_BUST_CANCELS
    NESTED_BUST_CANCELS = args.nested_bust_cancels
    summary = check_file(args.trace, args.report)
    print(format_summary(summary))
    return 0 if summary["diverged"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
