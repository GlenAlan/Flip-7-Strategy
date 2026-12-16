"""Exact distribution of the score of one round, as integers over one denominator.

Full round: the model of proofs/check_full_round.py (88 cards; a cancelled duplicate goes back).
Every probability is a product of (copies)/(88 - level), level = numbers + modifiers + Second
Chances drawn, and each level occurs at most twice (once before and once after a cancelled
duplicate). So with DEN = prod_{j<16} (88-j)^2 every reach probability times DEN is an integer.
Every division is asserted to be exact.

Numbers-only round: 79 number cards, same idea with DEN = prod_{j<7} (79-j).

The models are full (full round), numbers (number cards, 15-point bonus) and numbers0 (no bonus).

Run: python tools/race/dist.py   (about six minutes with six processes)
Output: target/race/dist.json  {model: {policy: {"den": str, "num": {score: str}}}}
"""
import json, os, sys, time
from multiprocessing import Pool

REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
OUT = os.path.join(REPO, "target", "race")
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(REPO, "proofs"))
from check_full_round import COPIES, HANDS, ORDER, count, mods_left, score, solve, total, squares, danger  # noqa

DRAW = 10**9
DEN = 1
for j in range(16):
    DEN *= (88 - j) ** 2
DEN_N = 1
for j in range(7):
    DEN_N *= 79 - j


def full_distribution(draws):
    reach = {(0, 0): {0: {0: DEN}}}
    out = {}
    up = list(reversed(ORDER))
    table = [[[None] * 64 for _ in range(2)] for _ in range(4)]
    table[0][0][0] = [0] * HANDS
    table[0][0][0][0] = DEN
    visited = 0
    for seen in range(4):
        for held in (1, 0):
            for q in range(64):
                here = table[seen][held][q]
                if here is None:
                    continue
                for m in up:
                    p = here[m]
                    if not p:
                        continue
                    visited += 1
                    if count[m] == 7 or not draws(m, q, held, seen):
                        s = score(m, q)
                        out[s] = out.get(s, 0) + p
                        continue
                    w, rem = divmod(p, 79 - count[m] + mods_left[q] + 3 - seen)
                    assert rem == 0
                    for n in range(13):
                        if not m >> n & 1:
                            here[m | 1 << n] += COPIES[n] * w
                        elif held:
                            t = table[seen][0][q]
                            if t is None:
                                t = table[seen][0][q] = [0] * HANDS
                            t[m] += (COPIES[n] - 1) * w
                        else:
                            out[0] = out.get(0, 0) + (COPIES[n] - 1) * w
                    for j in range(6):
                        if not q >> j & 1:
                            t = table[seen][held][q | 1 << j]
                            if t is None:
                                t = table[seen][held][q | 1 << j] = [0] * HANDS
                            t[m] += w
                    if seen < 3:
                        t = table[seen + 1][1][q]
                        if t is None:
                            t = table[seen + 1][1][q] = [0] * HANDS
                        t[m] += (3 - seen) * w
                table[seen][held][q] = None
    assert sum(out.values()) == DEN
    return {s: p for s, p in sorted(out.items()) if p}, visited


def numbers_distribution(draws, bonus=15):
    reach = [0] * HANDS
    reach[0] = DEN_N
    out = {}
    visited = 0
    for m in reversed(ORDER):
        p = reach[m]
        if not p:
            continue
        visited += 1
        if count[m] == 7 or not draws(m):
            s = total[m] + (bonus if count[m] == 7 else 0)
            out[s] = out.get(s, 0) + p
            continue
        w, rem = divmod(p, 79 - count[m])
        assert rem == 0
        for n in range(13):
            if not m >> n & 1:
                reach[m | 1 << n] += COPIES[n] * w
            else:
                out[0] = out.get(0, 0) + (COPIES[n] - 1) * w
    assert sum(out.values()) == DEN_N
    return {s: p for s, p in sorted(out.items()) if p}, visited


def numbers_optimal(bonus):
    """Exact optimal rule; ties (if any) are reported and resolved by stopping."""
    from fractions import Fraction as F
    v = [None] * HANDS
    hit = [False] * HANDS
    ties = 0
    for m in ORDER:
        if count[m] == 7:
            v[m] = F(total[m] + bonus)
            continue
        h = sum(COPIES[n] * v[m | 1 << n] for n in range(13) if not m >> n & 1) / (79 - count[m])
        ties += h == total[m]
        hit[m] = h > total[m] or m == 0
        v[m] = max(h, F(total[m]))
    return hit, v[0], ties


def rule(t):
    """Draw with fewer than two numbers or a Second Chance, else below t[k-2] with k numbers."""
    return lambda m, q, held, seen: held or count[m] < 2 or total[m] < t[count[m] - 2]


def rule_n(t):
    return lambda m: count[m] < 2 or total[m] < t[count[m] - 2]


NAMED = {"tau": (23, 24, 25, 27, 35), "tau'": (DRAW, 27, 29, 31, 40)}


def job(args):
    model, name, spec = args
    t0 = time.time()
    if model == "full":
        if spec == "opt":
            value = solve()
            margin = [1e9]

            def opt(m, q, held, seen):
                return count[m] == 0 or held or value[seen][held][q][m] > score(m, q)
            # How clear are the decisions? value = max(score, draw), so recompute draw.
            for seen in range(4):
                for q in range(64):
                    a = value[seen][0][q]
                    for m in ORDER:
                        if count[m] in (0, 7):
                            continue
                        d = sum(COPIES[n] * a[m | 1 << n] for n in range(13) if not m >> n & 1)
                        d += sum(value[seen][0][q | 1 << j][m] for j in range(6) if not q >> j & 1)
                        if seen < 3:
                            d += (3 - seen) * value[seen + 1][1][q][m]
                        d /= 79 - count[m] + mods_left[q] + 3 - seen
                        margin[0] = min(margin[0], abs(d - score(m, q)))
            dist, visited = full_distribution(opt)
            extra = f"smallest |draw - stop| where there is a choice: {margin[0]:.3e}"
        else:
            dist, visited = full_distribution(rule(spec))
            extra = ""
        den = DEN
    else:
        bonus = 15 if model == "numbers" else 0
        if spec == "opt":
            hit, v0, ties = numbers_optimal(bonus)
            dist, visited = numbers_distribution(lambda m: hit[m], bonus)
            extra = f"optimal value {float(v0):.10f}, ties {ties}"
        else:
            dist, visited = numbers_distribution(rule_n(spec), bonus)
            extra = ""
        den = DEN_N
    return model, name, den, dist, visited, time.time() - t0, extra


def main():
    jobs = []
    for model in ("numbers", "numbers0", "full"):
        jobs.append((model, "rho", "opt"))
        for name, t in NAMED.items():
            jobs.append((model, name, t))
        for x in range(15, 41):
            jobs.append((model, str(x), (x,) * 5))
    result = {}
    with Pool(6) as pool:
        for model, name, den, dist, visited, sec, extra in pool.imap(job, jobs):
            result.setdefault(model, {})[name] = {"den": str(den), "num": {str(s): str(p) for s, p in dist.items()}}
            mean = sum(s * p for s, p in dist.items()) / den
            sq = sum(s * s * p for s, p in dist.items()) / den
            print(f"{model:9}{name:5} mean {mean:.8f} sd {(sq - mean**2) ** .5:.5f} none {100 * dist.get(0, 0) / den:.4f}% "
                  f">=60 {100 * sum(p for s, p in dist.items() if s >= 60) / den:.4f}% max {max(dist)} "
                  f"states {visited} {sec:.0f}s {extra}", flush=True)
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, "dist.json"), "w") as f:
        json.dump(result, f)


if __name__ == "__main__":
    main()
