"""A separate check of the one-round results for the full deck (Model R of the paper).

You draw alone from the full deck and want the most points. The state is the numbers you
hold, your modifiers, how many Second Chances have been drawn and whether you hold one.
As in the paper, a Freeze or Flip Three is played on someone else, so it does not change
your hand, and a duplicate cancelled by a Second Chance goes back into the deck.

This program shares no code with the Rust solver or the Lean proofs. It uses double
precision and needs only the standard library. It prints:

  * the number of states and the optimal value;
  * the value of the simple rules;
  * the cost of a forced Flip Three on hands without modifiers;
  * the hands on which the numbers-only rule is indifferent;
  * how often the look-ahead test goes from "stop" to "draw" after a safe card.

Run: python proofs/check_full_round.py   (about a minute)
"""

from array import array
from collections import defaultdict
from functools import lru_cache

HANDS = 1 << 13  # one bit for each number 0..12
COPIES = [1] + list(range(1, 13))  # one 0, n copies of n
PLUS = [2, 4, 6, 8, 10]  # modifier bits 0..4; bit 5 is x2
BLANKS = 6  # three Freeze and three Flip Three

bits = [[n for n in range(13) if m >> n & 1] for m in range(HANDS)]
count = [len(b) for b in bits]
total = [sum(b) for b in bits]
squares = [sum(n * n for n in b) for b in bits]
danger = [sum(COPIES[n] - 1 for n in b) for b in bits]
plus = [sum(p for j, p in enumerate(PLUS) if q >> j & 1) for q in range(64)]
mods_left = [6 - bin(q).count("1") for q in range(64)]


def score(m, q, bonus=15):
    s = total[m] * (2 if q >> 5 & 1 else 1) + plus[q]
    return s + (bonus if count[m] == 7 else 0)


ORDER = sorted((m for m in range(HANDS) if count[m] <= 7), key=lambda m: -count[m])


LOOK_AHEAD = "look-ahead"


def one_card(m, q, held, seen):
    """Expected score of one more card and then stopping, times the number of cards."""
    total_score = (3 - seen) * score(m, q)
    for n in range(13):
        if not m >> n & 1:
            total_score += COPIES[n] * score(m | 1 << n, q)
        elif held:
            total_score += (COPIES[n] - 1) * score(m, q)
    for j in range(6):
        if not q >> j & 1:
            total_score += score(m, q | 1 << j)
    return total_score


def solve(policy=None):
    """Values V[seen][held][q][m], optimal or for a fixed policy(m, q, held) -> draw?
    The policy LOOK_AHEAD draws if one more card and then stopping scores more than stopping."""
    value = [[[None] * 64 for _ in range(2)] for _ in range(4)]
    for seen in (3, 2, 1, 0):
        for held in (0, 1):
            if held and not seen:
                continue
            for q in range(63, -1, -1):
                a = array("d", [0.0]) * HANDS
                for m in ORDER:
                    if count[m] == 7:
                        a[m] = score(m, q)
                        continue
                    draw = 0.0
                    for n in range(13):
                        if not m >> n & 1:
                            draw += COPIES[n] * a[m | 1 << n]
                        elif held:
                            draw += (COPIES[n] - 1) * value[seen][0][q][m]
                    for j in range(6):
                        if not q >> j & 1:
                            draw += value[seen][held][q | 1 << j][m]
                    if seen < 3:
                        draw += (3 - seen) * value[seen + 1][1][q][m]
                    # A Freeze or Flip Three leaves the decision unchanged, so it can be left out.
                    cards = 79 - count[m] + mods_left[q] + 3 - seen
                    draw /= cards
                    if policy == LOOK_AHEAD:
                        a[m] = draw if one_card(m, q, held, seen) / cards > score(m, q) else score(m, q)
                    elif policy is None:
                        a[m] = max(score(m, q), draw)
                    else:
                        a[m] = draw if policy(m, q, held) else score(m, q)
                value[seen][held][q] = a
    return value


def thresholds(t):
    """Draw with fewer than two numbers or a Second Chance, else up to t[k-2] with k numbers."""
    return lambda m, q, held: held or count[m] < 2 or total[m] < t[count[m] - 2]


def numbers_only(m, q, held):
    k = count[m] - (m & 1)
    return held or total[m] * (total[m] - k) < 650 - squares[m]


def forced_costs(value):
    """Cost of three forced draws by number of cards held: average, largest, last cheap sum."""

    @lru_cache(None)
    def forced(r, m, q, seen, held, blanks):
        if count[m] == 7:
            return score(m, q)
        if r == 0:
            return value[seen][held][q][m]
        x = blanks * forced(r - 1, m, q, seen, held, blanks - 1) if blanks else 0.0
        for n in range(13):
            if not m >> n & 1:
                x += COPIES[n] * forced(r - 1, m | 1 << n, q, seen, held, blanks)
            elif held and COPIES[n] > 1:
                x += (COPIES[n] - 1) * forced(r - 1, m, q, seen, 0, blanks)
        for j in range(6):
            if not q >> j & 1:
                x += forced(r - 1, m, q | 1 << j, seen, held, blanks)
        if seen < 3:
            x += (3 - seen) * forced(r - 1, m, q, seen + 1, 1, blanks)
        return x / (79 - count[m] + mods_left[q] + 3 - seen + blanks)

    def cost(hand):
        m = sum(1 << n for n in hand)
        return value[0][0][0][m] - forced(3, m, 0, 0, 0, BLANKS)

    rows = []
    for k in range(7):
        by_sum = defaultdict(list)
        for m in range(HANDS):
            if count[m] == k:
                by_sum[total[m]].append(cost(bits[m]))
        costs = [c for v in by_sum.values() for c in v]
        cheap = max(s for s, v in by_sum.items() if sum(v) / len(v) < 0.5)
        rows.append((k, len(costs), sum(costs) / len(costs), max(costs), cheap))
    return rows, cost


def not_monotone(bonus):
    """Count pairs (hand, safe card) where the look-ahead test says stop, then draw again."""

    def stops(m, q):
        if count[m] == 7:
            return True
        s = score(m, q, bonus)
        gain = sum(COPIES[n] * (score(m | 1 << n, q, bonus) - s) for n in range(13) if not m >> n & 1)
        gain += sum(score(m, q | 1 << j, bonus) - s for j in range(6) if not q >> j & 1)
        return gain <= danger[m] * s

    table = [[stops(m, q) for m in range(HANDS) if count[m] <= 7] for q in range(64)]
    index = {m: i for i, m in enumerate(m for m in range(HANDS) if count[m] <= 7)}
    out = {"number": 0, "plus": 0, "x2": 0}
    for q in range(64):
        for m, i in index.items():
            if count[m] == 7 or not table[q][i]:
                continue
            out["number"] += sum(not table[q][index[m | 1 << n]] for n in range(13) if not m >> n & 1)
            for j in range(6):
                if not q >> j & 1 and not table[q | 1 << j][i]:
                    out["x2" if j == 5 else "plus"] += 1
    return out


def main():
    up_to_seven = sum(c <= 7 for c in count)
    print(f"states: {up_to_seven} hands x 64 modifier sets x 7 Second Chance histories = {up_to_seven * 64 * 7:,}")
    best = solve()
    optimum = best[0][0][0][0]
    print(f"optimal value {optimum:.8f}")
    rules = [("thresholds " + "/".join(map(str, t)), thresholds(t)) for t in (
        (23, 24, 25, 27, 35), (25, 25, 25, 25, 25), (25, 25, 25, 27, 36), (27, 27, 27, 27, 27), (25, 27, 29, 31, 40))]
    rules.append(("numbers-only rule", numbers_only))
    rules.append(("look one card ahead", LOOK_AHEAD))
    rules.append(("stop at 21 duplicates", lambda m, q, held: held or danger[m] < 21))
    rules.append(("stop at 25, no free draws", lambda m, q, held: total[m] < 25))
    for name, rule in rules:
        v = solve(rule)[0][0][0][0]
        print(f"  {name:<28} {v:.4f}  loss {optimum - v:.4f}")

    rows, cost = forced_costs(best)
    print("forced Flip Three: numbers held, hands, average cost, largest cost, average below 0.5 up to a sum of")
    for k, hands, mean, largest, cheap in rows:
        print(f"  {k} {hands:5} {mean:7.3f} {largest:7.3f} {cheap:4}")
    for hand in ((1, 2, 3, 4), (1, 2, 3, 4, 5, 6), (10, 12)):
        print(f"  {hand}: {cost(hand):.4f}")

    ties = [bits[m] for m in range(2, HANDS, 2) if count[m] <= 6
            and total[m] * (total[m] - count[m]) == 650 - squares[m]]
    print(f"numbers-only rule indifferent on {len(ties)} hands without the 0, such as {ties[0]}")
    print("monotonicity failures by kind of card, no bonus  ", not_monotone(0))
    print("monotonicity failures by kind of card, with bonus", not_monotone(15))


if __name__ == "__main__":
    main()
