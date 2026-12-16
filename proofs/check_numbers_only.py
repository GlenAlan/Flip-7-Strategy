"""Exact check of the numbers-only round with rational arithmetic.

The deck holds only number cards: one 0 and n copies of each n from 1 to 12. You hold
a set S of distinct numbers; drawing a number you hold busts you (score 0). Seven
numbers end the round. This script solves the round by backward induction, with and
without the 15-point bonus for seven numbers, and compares the optimum with the
one-step look-ahead rule

    hit  iff  sum over safe n of c_n * (n + bonus)  >  s * D

where c_n is the number of copies of n left, s the sum held, D the number of cards
left that would bust you, and bonus = 15 when holding six numbers (else 0).

The Lean development (CardProofs/Numbers.lean) proves that without the bonus the
look-ahead rule is optimal for every deck, and that with the bonus the problem is not
monotone. This script is an independent numerical cross-check.

Run: python proofs/check_numbers_only.py
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations

COPIES = [max(n, 1) for n in range(13)]  # one 0, n copies of n


def left(S, n):
    return COPIES[n] - (1 if n in S else 0)


def solve(bonus):
    """Optimal value V, and the value H of hitting once then playing optimally."""
    V, H = {}, {}
    for k in range(7, -1, -1):
        for c in combinations(range(13), k):
            S = frozenset(c)
            if k == 7:
                V[S] = F(sum(S) + bonus)
                continue
            N = sum(left(S, n) for n in range(13))
            H[S] = sum(F(left(S, n)) * V[S | {n}] for n in range(13) if n not in S) / N
            V[S] = max(F(sum(S)), H[S])
    return V, H


def ola_hit(S, bonus):
    k, s = len(S), sum(S)
    b = bonus if k == 6 else 0
    D = sum(left(S, n) for n in S)
    gain = sum(left(S, n) * (n + b) for n in range(13) if n not in S)
    return k == 0 or gain > s * D


def closed_form(S):
    """s (s - k + z) < 650 - sum of squares: the look-ahead rule with no bonus term."""
    k, s, z = len(S), sum(S), (1 if 0 in S else 0)
    return k == 0 or s * (s - k + z) < 650 - sum(n * n for n in S)


def policy_value(hit, bonus):
    W = {}
    for k in range(7, -1, -1):
        for c in combinations(range(13), k):
            S = frozenset(c)
            if k == 7:
                W[S] = F(sum(S) + bonus)
                continue
            N = sum(left(S, n) for n in range(13))
            h = sum(F(left(S, n)) * W[S | {n}] for n in range(13) if n not in S) / N
            W[S] = h if hit(S) else F(sum(S))
    return W[frozenset()]


def report(bonus):
    V, H = solve(bonus)
    best = H[frozenset()]
    print(f"\n== bonus {bonus} for seven numbers ==")
    print(f"optimal value of a round: {float(best):.10f}  (= {best})")
    hands = [S for S in H if S]
    ties = sum(1 for S in hands if H[S] == sum(S))
    bad = [S for S in hands if (H[S] > sum(S)) != ola_hit(S, bonus) and H[S] != sum(S)]
    print(f"hands with 1-6 numbers: {len(hands)}, ties: {ties}, look-ahead disagrees with optimal: {len(bad)}")
    if bad:
        print("   by number of cards held:", dict(sorted(Counter(len(S) for S in bad).items())))
        sums = sorted(sum(S) for S in bad)
        print(f"   sums held: {sums[0]}..{sums[-1]}")
    for S in hands:
        if len(S) <= 5:
            assert closed_form(S) == ola_hit(S, bonus), S
    print("closed form s(s-k+z) < 650 - sum n^2 matches the look-ahead rule for 1-5 numbers: yes")
    # Monotonicity: does the look-ahead rule ever switch from stay to hit after a safe draw?
    viol = [(sorted(S), n) for S in hands for n in range(13)
            if n not in S and len(S) + 1 <= 6 and not ola_hit(S, bonus) and ola_hit(S | {n}, bonus)]
    print(f"stay -> hit after a safe draw (monotonicity failures): {len(viol)}")
    if viol:
        print("   by cards held before the draw:", dict(sorted(Counter(len(v[0]) for v in viol).items())))
        print("   example:", viol[0][0], "then draw", viol[0][1])
    if not bonus:
        # A tie (H = sum) is optimal either way.
        print("by number of non-zero cards held: drawing is optimal up to a sum of, stopping is optimal from a sum of")
        for k in range(1, 7):
            held = [S for S in hands if len(S - {0}) == k and len(S) <= 6]
            stop = [sum(S) for S in held if H[S] < sum(S)]
            draw = [sum(S) for S in held if H[S] > sum(S)]
            print(f"   {k}: {min(stop) - 1 if stop else 'all'}, {max(draw) + 1 if stop else 'never'}")
    ola = policy_value(lambda S: ola_hit(S, bonus), bonus)
    print(f"look-ahead value: {float(ola):.10f}, loss against optimal: {float(best - ola):.6f}")
    cf = policy_value(closed_form, bonus)
    print(f"closed form (no bonus term) value: {float(cf):.10f}, loss: {float(best - cf):.6f}")
    for t in (23, 24, 25, 26, 27):
        v = policy_value(lambda S, t=t: sum(S) < t, bonus)
        print(f"stay at {t}: value {float(v):.6f}, loss {float(best - v):.6f}")


if __name__ == "__main__":
    report(0)
    report(15)
