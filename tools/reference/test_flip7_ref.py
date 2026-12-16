"""Tests for the Flip 7 reference engine and trace checker.

Run from the repository root:
    python -m unittest discover -s tools/reference -v

Scenario tests feed hand-made card streams and decisions through the same
TraceFeed / TraceDecider the checker uses: if the engine asks for a card or a
decision the scenario did not script (or in a different order, by a different
seat, with different options), the scenario fails with a Divergence. Each
test names the INTERPRETATIONS.md entries it pins down.
"""

import contextlib
import copy
import io
import json
import os
import sys
import tempfile
import unittest
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import flip7_ref as f7  # noqa: E402

FREEZE, FLIP3, SECOND = f7.FREEZE, f7.FLIP_THREE, f7.SECOND_CHANCE


def H(seat, hit):
    return {"seat": seat, "kind": "hit", "hit": hit}


def T(seat, card, options, choice):
    return {"seat": seat, "kind": "target", "card": card, "options": options, "choice": choice}


def G(seat, options, choice):
    return {"seat": seat, "kind": "gift", "options": options, "choice": choice}


def seat_with(numbers=(), modifiers=(), status=f7.IN):
    seat = f7.Seat()
    seat.numbers = list(numbers)
    seat.modifiers = list(modifiers)
    seat.status = status
    return seat


class ScenarioCase(unittest.TestCase):
    def play(self, players, stream, decisions, rounds=1, dealer=0, deck=None, decks=1, target=10**9):
        """Play `rounds` rounds from a scripted stream; every item must be used exactly."""
        feed = f7.TraceFeed(stream)
        decider = f7.TraceDecider(decisions)
        game = f7.Game(players, feed, decider, decks=decks, target=target, max_rounds=rounds,
                       first_dealer=dealer, deck=deck)
        game.play()
        self.assertEqual(feed.pos, len(stream), "stream not fully used")
        self.assertEqual(decider.pos, len(decisions), "decisions not fully used")
        return game

    def assertRound(self, entry, score, status):
        self.assertEqual(entry["score"], score)
        self.assertEqual(entry["status"], status)


class DeckAndScoring(unittest.TestCase):
    def test_deck_composition(self):  # [I-1]
        deck = f7.deck_composition()
        self.assertEqual(sum(deck.values()), 94)
        self.assertEqual(deck["0"], 1)
        self.assertEqual(deck["1"], 1)
        self.assertEqual(deck["12"], 12)
        for card in f7.MODIFIER_CARDS:
            self.assertEqual(deck[card], 1)
        for card in (FREEZE, FLIP3, SECOND):
            self.assertEqual(deck[card], 3)
        self.assertEqual(sum(f7.deck_composition(3).values()), 282)

    def test_rulebook_scoring_examples(self):  # [I-27, I-28]
        line = [3, 11, 5, 7, 10]
        self.assertEqual(seat_with(line).score(), 36)
        self.assertEqual(seat_with(line, ["x2"]).score(), 72)
        self.assertEqual(seat_with(line, ["+10"]).score(), 46)
        self.assertEqual(seat_with(line + [9, 4]).score(), 64)
        self.assertEqual(seat_with([11, 5, 12], ["+4"]).score(), 32)

    def test_x2_doubles_numbers_only_never_the_bonus(self):  # [I-28]
        # (49 * 2) + 4 + 15: modifiers and the seven-card bonus are not doubled,
        # whatever order the cards arrived in.
        self.assertEqual(seat_with([3, 11, 5, 7, 10, 9, 4], ["+4", "x2"]).score(), 117)
        self.assertEqual(seat_with([3, 11, 5, 7, 10, 9, 4], ["x2", "+4"]).score(), 117)

    def test_modifier_only_hands(self):  # [I-30]
        self.assertEqual(seat_with([], ["+4"]).score(), 4)
        self.assertEqual(seat_with([], ["x2"]).score(), 0)
        self.assertEqual(seat_with([], ["x2", "+6"]).score(), 6)

    def test_two_x2_cards_quadruple(self):  # [I-29], only possible with 2+ decks
        self.assertEqual(seat_with([5, 6], ["x2", "x2", "+2"]).score(), 46)

    def test_busted_and_frozen(self):  # [I-13, I-23]
        self.assertEqual(seat_with([5, 6], ["+10"], status=f7.BUSTED).score(), 0)
        self.assertEqual(seat_with([5, 6], ["+10"], status=f7.FROZEN).score(), 21)


class DealScenarios(ScenarioCase):
    def test_freeze_before_deal_card_skips_player_and_empty_player_must_hit(self):  # [I-4, I-5, I-10, I-11]
        # Dealer 0 deals to 1, 2, 0. Seat 1 is dealt Freeze and freezes seat 2,
        # who is then skipped by the deal. Seat 1 has nothing in front (the
        # Freeze lies in front of seat 2), so seat 1 must Hit: no decision.
        game = self.play(3, [FREEZE, "5", "7"],
                         [T(1, FREEZE, [0, 1, 2], 2), H(0, False), H(1, False)])
        self.assertRound(game.rounds[0], [5, 7, 0], ["stayed", "stayed", "frozen"])

    def test_flip_three_on_undealt_player_who_still_gets_deal_card(self):  # [I-4, I-6, I-11]
        # Seat 1's Flip Three makes seat 2 take 3, 4, +2 before seat 2's turn in
        # the deal; seat 2 is still dealt a card (6) when the deal reaches them.
        game = self.play(3, [FLIP3, "3", "4", "+2", "6", "8", "9"],
                         [T(1, FLIP3, [0, 1, 2], 2), H(2, False), H(0, False), H(1, False)])
        self.assertRound(game.rounds[0], [8, 9, 15], ["stayed"] * 3)

    def test_everyone_frozen_in_deal_last_player_freezes_self_without_choice(self):  # [I-7, I-12, I-26]
        game = self.play(3, [FREEZE, FREEZE, FREEZE],
                         [T(1, FREEZE, [0, 1, 2], 1), T(2, FREEZE, [0, 2], 2)])
        self.assertRound(game.rounds[0], [0, 0, 0], ["frozen"] * 3)

    def test_flip7_during_deal_ends_round_before_others_are_dealt(self):  # [I-7, I-24, I-25]
        stream = [FLIP3, "1", "2", FLIP3, "3", "4", FLIP3, "5", "6", "7"]
        decisions = [T(1, FLIP3, [0, 1, 2], 1)] * 3
        game = self.play(3, stream, decisions)
        self.assertRound(game.rounds[0], [0, 28 + 15, 0], ["in"] * 3)
        self.assertEqual(game.round_endings, ["flip7"])


class TurnScenarios(ScenarioCase):
    def test_turns_start_left_of_dealer_and_deal_passes_left(self):  # [I-3, I-8, I-31, I-34]
        stream = ["1", "2", "3",          # round 0, dealer 0: seats 1, 2, 0
                  "4", "5", "6"]          # round 1, dealer 1: seats 2, 0, 1
        decisions = [H(1, False), H(2, False), H(0, False),
                     H(2, False), H(0, False), H(1, False)]
        game = self.play(3, stream, decisions, rounds=2)
        self.assertEqual([r["dealer"] for r in game.rounds], [0, 1])
        self.assertEqual(game.rounds[0]["score"], [3, 1, 2])
        self.assertEqual(game.rounds[1]["score"], [5, 6, 4])
        self.assertEqual(game.rounds[1]["total"], [8, 7, 6])
        self.assertTrue(game.capped)
        self.assertEqual(game.winners, [0])

    def test_game_ends_at_target_and_ties_all_win(self):  # [I-34]
        game = self.play(3, ["12", "12", "1"], [H(1, False), H(2, False), H(0, False)],
                         rounds=5, target=10)
        self.assertEqual(len(game.rounds), 1)
        self.assertEqual(game.winners, [1, 2])
        self.assertFalse(game.capped)

    def test_stay_allowed_with_only_a_flip_three_card_in_front(self):  # [I-10, I-11, I-15, I-16]
        # 4 players, dealer 0, deal order 1, 2, 3, 0.
        stream = ["3", FREEZE, "4",                    # deal: seat 2 freezes seat 0 (never dealt)
                  FLIP3,                               # seat 1 hits: Flip Three on seat 2
                  FREEZE, FLIP3, FLIP3,                # seat 2 reveals only action cards
                  "+2", "+4", "+6",                    # seat 3's first Flip Three
                  "x2", "+8", "+10"]                   # seat 3's second Flip Three
        decisions = [T(2, FREEZE, [0, 1, 2, 3], 0),
                     H(1, True),
                     T(1, FLIP3, [1, 2, 3], 2),
                     T(2, FREEZE, [1, 2, 3], 1),
                     T(2, FLIP3, [2, 3], 3),
                     T(2, FLIP3, [2, 3], 3),
                     H(2, False),                      # seat 2 holds only the Flip Three card
                     H(3, False)]
        game = self.play(4, stream, decisions)
        self.assertRound(game.rounds[0], [0, 3, 0, 4 * 2 + 30],
                         ["frozen", "frozen", "stayed", "stayed"])


class FlipThreeScenarios(ScenarioCase):
    def test_deferred_cards_resolved_in_order_by_recipient_even_after_freezing_self(self):  # [I-15, I-16]
        # Seat 1 is dealt Flip Three and takes it; reveals Freeze, Flip Three, 4.
        # The Freeze is played first (on seat 1 itself), then the Flip Three,
        # still played by the now frozen seat 1, on seat 3.
        stream = [FLIP3, FREEZE, FLIP3, "4", "7", "8", "9", "10", "11", "12"]
        decisions = [T(1, FLIP3, [0, 1, 2, 3], 1),
                     T(1, FREEZE, [0, 1, 2, 3], 1),
                     T(1, FLIP3, [0, 2, 3], 3),
                     H(2, False), H(3, False), H(0, False)]
        game = self.play(4, stream, decisions)
        self.assertRound(game.rounds[0], [12, 4, 10, 35], ["stayed", "frozen", "stayed", "stayed"])

    def test_nested_flip_three_resolved_depth_first(self):  # [I-15]
        # Seat 2 reveals Flip Three then Freeze. Its Flip Three goes to seat 3,
        # whose own deferred Freeze (on seat 0) is resolved before seat 2's Freeze.
        stream = [FLIP3, FLIP3, FREEZE, "5", FREEZE, "6", "7", "8", "9"]
        decisions = [T(1, FLIP3, [0, 1, 2, 3], 2),
                     T(2, FLIP3, [0, 1, 2, 3], 3),
                     T(3, FREEZE, [0, 1, 2, 3], 0),
                     T(2, FREEZE, [1, 2, 3], 1),
                     H(2, False), H(3, False)]
        game = self.play(4, stream, decisions)
        self.assertRound(game.rounds[0], [0, 0, 13, 22], ["frozen", "frozen", "stayed", "stayed"])

    def test_bust_stops_flip_three_and_cancels_deferred_cards(self):  # [I-14, I-17, I-23, I-32]
        # Dealer 2, deal order 0, 1, 2. Seat 0 holds 5; seat 1's Flip Three makes
        # seat 0 reveal Freeze (set aside) then 5: bust after two cards. The Freeze
        # is never played and stays in front of seat 0 with both 5s, so the
        # mid-round reshuffle holds only the Second Chance and 6 seat 2 discarded.
        deck = Counter({FLIP3: 1, FREEZE: 1, "5": 2, SECOND: 1, "6": 3})
        stream = ["5", FLIP3, FREEZE, "5", SECOND, "6", "6", "6",
                  {"reshuffle": {SECOND: 1, "6": 1}}, SECOND]
        decisions = [T(1, FLIP3, [0, 1, 2], 0),
                     H(2, True), H(1, False), H(2, True), H(2, True), H(2, False)]
        game = self.play(3, stream, decisions, dealer=2, deck=deck)
        self.assertRound(game.rounds[0], [0, 6, 6], ["busted", "stayed", "stayed"])

    def test_bust_in_nested_flip_three_and_remaining_deferred_cards(self):  # [I-16]
        # Seat 1 is dealt Flip Three and plays it on themself: 5, Flip Three, Freeze (both
        # set aside). After the three cards seat 1 plays the Flip Three on themself again and
        # busts on a second 5. With this implementation's reading the Freeze is still played
        # (here on seat 0); with --nested-bust-cancels it is not.
        stream = [FLIP3, "5", FLIP3, FREEZE, "5", "6", "7"]
        common = [T(1, FLIP3, [0, 1, 2], 1), T(1, FLIP3, [0, 1, 2], 1)]
        game = self.play(3, stream[:-1], common + [T(1, FREEZE, [0, 2], 0), H(2, False)])
        self.assertRound(game.rounds[0], [0, 0, 6], ["frozen", "busted", "stayed"])
        f7.NESTED_BUST_CANCELS = True
        try:
            game = self.play(3, stream, common + [H(2, False), H(0, False)])
        finally:
            f7.NESTED_BUST_CANCELS = False
        self.assertRound(game.rounds[0], [7, 0, 6], ["stayed", "busted", "stayed"])

    def test_flip7_inside_flip_three_ends_round_and_others_score(self):  # [I-24, I-25]
        stream = ["1", "2", "3", "4", "10", "5", "11", "6", "12", "9", "+4",
                  FLIP3, "7", FREEZE, "8"]
        decisions = [H(1, True), H(2, False), H(0, True), H(1, True), H(0, True), H(1, True),
                     H(0, True), H(1, True), H(0, True), H(1, True), T(1, FLIP3, [0, 1], 1)]
        game = self.play(3, stream, decisions)
        # Seat 1: 1+4+5+6+9+7+8 = 40, +15. Seat 0 is still in and scores 36 + 4.
        # The Freeze revealed in the Flip Three is never played.
        self.assertRound(game.rounds[0], [40, 55, 2], ["in", "in", "stayed"])


class SecondChanceScenarios(ScenarioCase):
    def test_second_chance_revealed_in_flip_three_while_holding_one_is_given_at_once(self):  # [I-21, I-22]
        # Seat 1 holds a Second Chance and reveals another in a Flip Three: it is
        # given away immediately (to seat 3), then the duplicate 5 uses seat 1's own.
        stream = [SECOND, FLIP3, SECOND, "5", "5", "12", "11", "10"]
        decisions = [T(2, FLIP3, [0, 1, 2, 3], 1),
                     G(1, [0, 2, 3], 3),
                     H(1, False), H(3, False), H(0, False), H(2, False)]
        game = self.play(4, stream, decisions)
        self.assertRound(game.rounds[0], [11, 5, 10, 12], ["stayed"] * 4)

    def test_gift_automatic_with_one_option_discarded_with_none_and_reshuffled(self):  # [I-11, I-20, I-32]
        deck = Counter({SECOND: 4, "3": 1, "4": 1, "5": 1})
        stream = [SECOND, SECOND, "3",
                  SECOND,                           # seat 1's spare: only seat 0 can take it
                  SECOND,                           # seat 2's spare: nobody can, discarded
                  "4", "5",
                  {"reshuffle": {SECOND: 1}},       # the discarded one comes back this round
                  SECOND]                           # seat 2's spare again: discarded
        decisions = [H(1, True), H(2, True), H(0, True), H(1, True), H(2, True),
                     H(0, False), H(1, False), H(2, False)]   # seat 2 may Stay holding only SC
        game = self.play(3, stream, decisions, deck=deck)
        self.assertRound(game.rounds[0], [7, 5, 0], ["stayed"] * 3)

    def test_used_second_chance_and_duplicate_reshuffled_same_round(self):  # [I-21, I-23, I-32]
        deck = Counter({SECOND: 1, "5": 2, "1": 1, "2": 1})
        stream = [SECOND, "1", "2", "5", "5", {"reshuffle": {SECOND: 1, "5": 1}}, "5"]
        decisions = [H(1, True), H(2, False), H(0, False), H(1, True), H(1, True)]
        game = self.play(3, stream, decisions, deck=deck)
        self.assertRound(game.rounds[0], [2, 0, 1], ["stayed", "busted", "stayed"])


class DeckHandlingScenarios(ScenarioCase):
    def test_out_ends_round_and_next_round_reshuffles_everything(self):  # [I-25, I-31, I-32, I-33]
        deck = Counter({"3": 1, "4": 1, "+2": 1})
        stream = ["3", "4", "+2", "OUT",
                  {"reshuffle": {"3": 1, "4": 1, "+2": 1}}, "4", "3", "+2"]
        decisions = [H(1, True), H(2, False), H(0, False), H(1, False)]
        game = self.play(3, stream, decisions, rounds=2, deck=deck)
        self.assertRound(game.rounds[0], [2, 3, 4], ["in"] * 3)
        self.assertRound(game.rounds[1], [3, 2, 4], ["stayed"] * 3)
        self.assertEqual(game.round_endings, ["out", "no_active"])
        self.assertEqual(game.winners, [2])

    def test_round_card_limit_ends_endless_round_with_out(self):  # [I-33]
        # Only a Second Chance and a second 5 are left to draw, and seat 1 holds
        # a 5. Seat 1 keeps hitting: Second Chance, 5 (both discarded), reshuffle,
        # and so on forever. The 376th card of the round (the deal's four
        # included) is a 5, which leaves the draw pile empty. The next card
        # needed is OUT, with no reshuffle marker first: the limit is checked
        # before reshuffling.
        deck = Counter({"5": 2, SECOND: 1, "7": 1, "8": 1, "9": 1})
        loop = {"reshuffle": {"5": 1, SECOND: 1}}
        stream = ["5", "7", "8", "9", SECOND]                # deal 1, 2, 3, 0; seat 1's first hit
        decisions = [H(1, True), H(2, False), H(3, False), H(0, False)]
        taken = 5
        while taken < 376:
            decisions.append(H(1, True))
            stream += ["5"] if taken % 2 else [loop, SECOND]
            taken += 1
        self.assertEqual(stream[-1], "5")
        decisions.append(H(1, True))
        stream.append("OUT")
        # Round 1 (dealer 1, deal 2, 3, 0, 1): the counter has restarted, so the
        # deal reshuffles and goes ahead normally.
        stream += [{"reshuffle": {"5": 2, SECOND: 1, "7": 1, "8": 1, "9": 1}}, "7", "8", "9", "5"]
        decisions += [H(2, False), H(3, False), H(0, False), H(1, False)]
        game = self.play(4, stream, decisions, rounds=2, deck=deck)
        self.assertRound(game.rounds[0], [9, 5, 7, 8], ["stayed", "in", "stayed", "stayed"])
        self.assertRound(game.rounds[1], [9, 5, 7, 8], ["stayed"] * 4)
        self.assertEqual(game.round_endings, ["card_limit", "no_active"])

        # One card fewer in the stream before OUT is a divergence, as is a card in its place.
        early = stream[:stream.index("OUT")]
        early[-1] = "OUT"
        with self.assertRaises(f7.Divergence) as caught:
            self.play(4, early, decisions, rounds=2, deck=deck)
        self.assertEqual(caught.exception.kind, "unexpected_out")
        late = list(stream)
        late[late.index("OUT")] = loop
        with self.assertRaises(f7.Divergence) as caught:
            self.play(4, late, decisions, rounds=2, deck=deck)
        self.assertEqual(caught.exception.kind, "missing_out")

    def test_round_card_limit_scales_with_decks(self):  # [I-33]
        for decks in (1, 2, 3):
            game = f7.Game(4, None, None, decks=decks)
            self.assertEqual(game.round_card_limit, 376 * decks)


# ------------------------------------------------------------------ checker

ROUND_TRIP_CONFIGS = [
    # players, decks, hit probability, target, max_rounds, games
    (3, 1, 0.6, 200, 1000, 60),
    (4, 1, 0.85, 200, 1000, 60),
    (5, 1, 0.3, 200, 1000, 40),
    (6, 1, 0.95, 200, 1000, 40),
    (8, 1, 0.7, 200, 1000, 30),
    (12, 1, 0.8, 200, 1000, 20),
    (18, 1, 0.9, 200, 1000, 10),
    (20, 2, 0.8, 200, 1000, 10),
    (7, 2, 0.9, 200, 1000, 20),
    (40, 1, 0.9, 200, 3, 15),       # more players than the deck can serve: OUT
    (4, 1, 0.6, 50, 4, 20),         # short games, some capped
    (1, 1, 0.8, 200, 1000, 10),     # solo: every action targets the only player
]


def random_traces():
    traces, games = [], []
    game_id = 0
    for players, decks, hit, target, max_rounds, count in ROUND_TRIP_CONFIGS:
        for _ in range(count):
            trace, game = f7.self_play(game_id, players, decks=decks, target=target,
                                       max_rounds=max_rounds, seed=7919 * game_id + 1,
                                       hit_probability=hit)
            traces.append(trace)
            games.append(game)
            game_id += 1
    return traces, games


class RoundTrip(unittest.TestCase):
    def test_random_games_round_trip(self):
        traces, games = random_traces()
        with tempfile.TemporaryDirectory() as tmp:
            trace_path = os.path.join(tmp, "trace.jsonl")
            report_path = os.path.join(tmp, "report.jsonl")
            with open(trace_path, "w", encoding="utf-8") as out:
                for trace in traces:
                    out.write(json.dumps(trace) + "\n")
            summary = f7.check_file(trace_path, report_path)
            with open(report_path, encoding="utf-8") as lines:
                reports = [json.loads(line) for line in lines]
        self.assertEqual(summary["checked"], len(traces))
        self.assertEqual(summary["matched"], len(traces), f7.format_summary(summary))
        self.assertEqual(len(reports), len(traces))
        for trace, report in zip(traces, reports):
            self.assertTrue(report["match"])
            self.assertEqual(report["rounds"], trace["rounds"])
            self.assertEqual(report["winners"], trace["winners"])

        # The random games must actually exercise the rare paths.
        items = [item for trace in traces for item in trace["stream"]]
        kinds = Counter(d["kind"] for trace in traces for d in trace["decisions"])
        endings = Counter(e for game in games for e in game.round_endings)
        self.assertGreater(sum(isinstance(item, dict) for item in items), 50, "reshuffles")
        self.assertGreater(items.count("OUT"), 5, "OUT")
        self.assertGreater(kinds["gift"], 20)
        self.assertGreater(kinds["target"], 1000)
        self.assertGreater(endings["flip7"], 20)
        self.assertTrue(any(trace["capped"] for trace in traces))


def find_trace(predicate, players=5, hit=0.85):
    for seed in range(1000):
        trace, _ = f7.self_play(seed, players, seed=seed, hit_probability=hit)
        if predicate(trace):
            return trace
    raise AssertionError("no suitable random trace found")


class CheckerDetectsDivergences(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        def rich(trace):
            kinds = {d["kind"] for d in trace["decisions"]}
            return ({"hit", "target", "gift"} <= kinds and len(trace["rounds"]) >= 3
                    and any(isinstance(item, dict) for item in trace["stream"]))
        cls.base = find_trace(rich)

    def mutated(self, change):
        trace = copy.deepcopy(self.base)
        change(trace)
        return f7.check_game(json.loads(json.dumps(trace)))

    def assertKind(self, change, kind, round_index=None):
        report = self.mutated(change)
        self.assertFalse(report["match"])
        self.assertEqual(report["divergence"]["kind"], kind, report["divergence"])
        if round_index is not None:
            self.assertEqual(report["divergence"]["round"], round_index)
        return report

    def first_index(self, items, predicate):
        return next(i for i, item in enumerate(items) if predicate(item))

    def test_unmodified_trace_matches(self):
        report = self.mutated(lambda t: None)
        self.assertTrue(report["match"], report["divergence"])

    def test_round_fields(self):
        def score(t):
            t["rounds"][0]["score"][1] += 1
        self.assertKind(score, "round_score", 0)

        def total(t):
            t["rounds"][-1]["total"][0] += 1
        self.assertKind(total, "round_total", len(self.base["rounds"]) - 1)

        def status(t):
            t["rounds"][1]["status"][2] = "frozen" if t["rounds"][1]["status"][2] != "frozen" else "stayed"
        self.assertKind(status, "round_status", 1)

        def dealer(t):
            t["rounds"][0]["dealer"] = 3
        self.assertKind(dealer, "round_dealer", 0)

    def test_round_count(self):
        self.assertKind(lambda t: t["rounds"].pop(), "round_count")
        self.assertKind(lambda t: t["rounds"].append(t["rounds"][-1]), "round_count")

    def test_winners_and_capped(self):
        def winners(t):
            t["winners"] = [w for w in range(5) if w not in t["winners"]][:1]
        self.assertKind(winners, "winners")

        def capped(t):
            t["capped"] = not t["capped"]
        self.assertKind(capped, "capped")

    def test_extra_items(self):
        self.assertKind(lambda t: t["stream"].append("5"), "extra_stream")
        self.assertKind(lambda t: t["decisions"].append(H(0, True)), "extra_decisions")

    def test_running_out(self):
        self.assertKind(lambda t: t["stream"].pop(), "stream_exhausted")
        self.assertKind(lambda t: t["decisions"].pop(), "decisions_exhausted")

    def test_stream_cards(self):
        def card_not_in_pile(t):
            t["stream"][0] = "1"
            t["stream"][1] = "1"       # one deck has a single 1
        report = self.assertKind(card_not_in_pile, "stream_card_not_in_pile", 0)
        self.assertEqual(report["divergence"]["stream_index"], 1)

        self.assertKind(lambda t: t["stream"].insert(0, {"reshuffle": {"5": 1}}), "unexpected_reshuffle")
        self.assertKind(lambda t: t["stream"].insert(0, "OUT"), "unexpected_out")
        self.assertKind(lambda t: t["stream"].insert(0, "7.5"), "stream_bad_item")

    def test_reshuffle_markers(self):
        where = self.first_index(self.base["stream"], lambda item: isinstance(item, dict))

        def composition(t):
            marker = t["stream"][where]["reshuffle"]
            card = next(iter(marker))
            marker[card] += 1
        report = self.assertKind(composition, "reshuffle_composition")
        self.assertEqual(report["divergence"]["stream_index"], where)

        self.assertKind(lambda t: t["stream"].pop(where), "missing_reshuffle")

    def test_decision_fields(self):
        decisions = self.base["decisions"]
        target = self.first_index(decisions, lambda d: d["kind"] == "target")
        first = decisions[0]

        def kind(t):
            t["decisions"][0]["kind"] = "gift" if first["kind"] != "gift" else "hit"
        report = self.assertKind(kind, "decision_kind")
        self.assertEqual(report["divergence"]["decision_index"], 0)

        def seat(t):
            t["decisions"][0]["seat"] = (first["seat"] + 1) % 5
        self.assertKind(seat, "decision_seat")

        def card(t):
            record = t["decisions"][target]
            record["card"] = FREEZE if record["card"] == FLIP3 else FLIP3
        self.assertKind(card, "decision_card")

        def options(t):
            t["decisions"][target]["options"] = t["decisions"][target]["options"][1:]
        self.assertKind(options, "decision_options")

        def choice(t):
            t["decisions"][target]["choice"] = 99
        self.assertKind(choice, "decision_bad_choice")

    def test_out_markers(self):
        trace = None
        for seed in range(200):     # 40 players share one deck, so the cards run out
            candidate, _ = f7.self_play("tiny", 40, max_rounds=3, seed=seed, hit_probability=0.9)
            if "OUT" in candidate["stream"]:
                trace = candidate
                break
        self.assertIsNotNone(trace)
        where = trace["stream"].index("OUT")
        broken = copy.deepcopy(trace)
        broken["stream"][where] = "5"
        self.assertEqual(f7.check_game(broken)["divergence"]["kind"], "missing_out")
        broken = copy.deepcopy(trace)
        broken["stream"].pop(where)
        self.assertEqual(f7.check_game(broken)["divergence"]["kind"], "missing_out")

    def test_bad_trace(self):
        self.assertEqual(f7.check_game({"game": 1})["divergence"]["kind"], "bad_trace")
        self.assertEqual(f7.check_game([1, 2])["divergence"]["kind"], "bad_trace")


class CommandLine(unittest.TestCase):
    def test_cli_summary_report_and_exit_status(self):
        good, _ = f7.self_play(1, 4, seed=3)
        bad = copy.deepcopy(good)
        bad["game"] = 2
        bad["rounds"][0]["score"][0] += 1
        with tempfile.TemporaryDirectory() as tmp:
            trace_path = os.path.join(tmp, "t.jsonl")
            report_path = os.path.join(tmp, "r.jsonl")
            with open(trace_path, "w", encoding="utf-8") as out:
                out.write(json.dumps(good) + "\n\n" + json.dumps(bad) + "\n" + "{not json\n")
            printed = io.StringIO()
            with contextlib.redirect_stdout(printed):
                status = f7.main([trace_path, "--report", report_path])
            with open(report_path, encoding="utf-8") as lines:
                reports = [json.loads(line) for line in lines]
        self.assertEqual(status, 1)
        self.assertIn("games checked:   3", printed.getvalue())
        self.assertIn("games matching:  1", printed.getvalue())
        self.assertIn("round_score", printed.getvalue())
        self.assertEqual([r["match"] for r in reports], [True, False, False])
        self.assertEqual(reports[1]["divergence"]["kind"], "round_score")
        self.assertEqual(reports[2]["divergence"]["kind"], "bad_trace")
        for key in ("kind", "round", "stream_index", "decision_index", "detail", "state"):
            self.assertIn(key, reports[1]["divergence"])


if __name__ == "__main__":
    unittest.main()
