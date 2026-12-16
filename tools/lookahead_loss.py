"""What does looking one card ahead lose, and which cards are to blame?

Solves the full round (a cancelled duplicate goes back into the deck, as in
proofs/check_full_round.py) and the rule "draw if and only if one more card raises the
expected score", for the whole deck and for decks with some of the special cards or the
bonus left out. Written separately from the other solvers, in double precision.

It also counts the hands at which an extra x2 turns "stop" into "draw", with and without an
additive modifier in front. If there are none the x2 card does no harm.

Run: python tools/lookahead_loss.py   (needs numpy, under a minute)
"""

import numpy as np

HANDS = 1 << 13
COUNT = np.array([bin(m).count("1") for m in range(HANDS)])
TOTAL = np.array([sum(n for n in range(13) if m >> n & 1) for m in range(HANDS)], float)
COPIES = np.array([1] + list(range(1, 13)), float)
HAS = np.array([[m >> n & 1 for m in range(HANDS)] for n in range(13)], bool)
DANGER = sum(np.where(HAS[n], COPIES[n] - 1, 0) for n in range(13))
PLUS = [2, 4, 6, 8, 10]  # modifier j < 5 adds PLUS[j], modifier 5 is x2
LAYERS = [np.where(COUNT == k)[0] for k in range(8)]


def points(q, bonus):
    s = TOTAL * (2 if q >> 5 & 1 else 1) + sum(p for j, p in enumerate(PLUS) if q >> j & 1)
    return s + np.where(COUNT == 7, bonus, 0.0)


def solve(plus=True, x2=True, second=3, bonus=15.0):
    """(optimal score, score of looking one card ahead)"""
    mods = [j for j in range(6) if (plus if j < 5 else x2)]
    sets = [q for q in range(64) if not q & ~sum(1 << j for j in mods)]
    stop = {q: points(q, bonus) for q in sets}
    best, ahead = {}, {}
    for seen in range(second, -1, -1):
        for held in (0, 1):
            if held and not seen:
                continue
            for q in sorted(sets, reverse=True):
                left = [j for j in mods if not q >> j & 1]
                cards = 79 - COUNT + len(left) + second - seen

                def others(value):
                    """draws that do not add a number: modifiers, Second Chances, cancelled duplicates"""
                    t = np.zeros(HANDS)
                    for j in left:
                        t += value(seen, held, q | 1 << j)
                    if seen < second:
                        t += (second - seen) * value(seen + 1, 1, q)
                    if held:
                        t += DANGER * value(seen, 0, q)
                    return t

                s, v, w = stop[q], stop[q].copy(), stop[q].copy()
                fv = others(lambda *x: best[x])
                fw = others(lambda *x: ahead[x])
                fs = others(lambda a, b, c: stop[c])
                for k in range(6, -1, -1):
                    m = LAYERS[k]
                    a, b, c = fv[m].copy(), fw[m].copy(), fs[m].copy()
                    for n in range(13):
                        free = ~HAS[n][m]
                        t = m[free] | 1 << n
                        a[free] += COPIES[n] * v[t]
                        b[free] += COPIES[n] * w[t]
                        c[free] += COPIES[n] * s[t]
                    a, b, c = a / cards[m], b / cards[m], c / cards[m]
                    v[m] = np.maximum(s[m], a)
                    w[m] = np.where(c > s[m] + 1e-12, b, s[m])
                best[seen, held, q], ahead[seen, held, q] = v, w
    return best[0, 0, 0][0], ahead[0, 0, 0][0]


def rule_stops(q):
    """hands at which looking one card ahead stops, with modifiers q, no bonus and no Second Chance"""
    s, gain = points(q, 0.0), np.zeros(HANDS)
    for n in range(13):
        m = np.where(~HAS[n])[0]
        gain[m] += COPIES[n] * (s[m | 1 << n] - s[m])
    for j in range(6):
        if not q >> j & 1:
            gain += points(q | 1 << j, 0.0) - s
    return gain <= DANGER * s + 1e-9


if __name__ == "__main__":
    for name, deck in [
        ("numbers only", dict(plus=False, x2=False, second=0, bonus=0)),
        ("numbers, additive modifiers", dict(x2=False, second=0, bonus=0)),
        ("numbers, x2", dict(plus=False, second=0, bonus=0)),
        ("numbers, all modifiers", dict(second=0, bonus=0)),
        ("numbers, Second Chances", dict(plus=False, x2=False, bonus=0)),
        ("numbers, bonus", dict(plus=False, x2=False, second=0)),
        ("all but the bonus", dict(bonus=0)),
        ("all but the Second Chances", dict(second=0)),
        ("all but x2", dict(x2=False)),
        ("full round", dict()),
    ]:
        v, w = solve(**deck)
        print(f"{name:28} optimal {v:.6f}  one card ahead {w:.6f}  loss {v - w:.6f}", flush=True)
    turned = [int((rule_stops(q) & ~rule_stops(q | 32) & (COUNT < 7)).sum()) for q in range(32)]
    print(f"hands at which an extra x2 turns stop into draw (no bonus): {turned[0]} without an additive modifier, "
          f"{sum(turned[1:])} with one or more")
