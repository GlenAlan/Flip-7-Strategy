"""Win shares in the race, with proved error bounds (interval arithmetic on integers).

f_r(t) = P(T_{r-1} < goal, T_r = t) for one player. Given that the race is still on after r-1
rounds, i.e. ALL totals are below the goal, the events of different players are independent, so

  share = sum_r sum_{t >= goal} f_r(t) * sum_j C(n-1, j) g_r(t)^j G_r(t)^(n-1-j) / (j+1),

with g_r the same function for an opponent and G_r(t) = sum_{u < t} g_r(u). All quantities are kept
as integers lo <= x * 2^BITS <= hi, rounded outward. The formula is increasing in f, g and G, so lower
bounds give a lower bound. The rounds after R add at most P(race still on after R rounds).

Run: python tools/race/shares.py full|numbers|numbers0 [goal]     after dist.py
Output: target/race/share_<model>_<goal>.json   {n: {field: {own: [lo, hi]}}} as decimal strings
"""
import json, os, sys
from math import comb
from multiprocessing import Pool

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "target", "race")
BITS = 128
ONE = 1 << BITS
PLAYERS = range(2, 9)


def down(x):
    return x >> BITS


def up(x):
    return -((-x) >> BITS)


def first_passage(dist, den, goal, rounds):
    """lists [(r, {t: (lo, hi)} over all t)] and the chance (hi) of being below goal after each round"""
    items = [(s, p * ONE // den, -(-p * ONE // den)) for s, p in dist.items()]
    lo, hi = {0: ONE}, {0: ONE}
    out = []
    for _ in range(rounds):
        a, b = {}, {}
        for t, p in lo.items():
            for s, x, _y in items:
                a[t + s] = a.get(t + s, 0) + p * x
        for t, p in hi.items():
            for s, _x, y in items:
                b[t + s] = b.get(t + s, 0) + p * y
        a = {t: down(p) for t, p in a.items()}
        b = {t: up(p) for t, p in b.items()}
        out.append((a, b))
        lo = {t: p for t, p in a.items() if t < goal}
        hi = {t: p for t, p in b.items() if t < goal}
    return out


def prepare(args):
    name, dist, den, goal, rounds = args
    return name, first_passage(dist, den, goal, rounds)


def kernel(side, n, goal):
    """h_r(t) = E[1/(1+ties); all n-1 opponents at most t and below goal a round earlier]."""
    top = max(side)
    low = sum(side.get(t, 0) for t in range(goal))
    h = {}
    for t in range(goal, top + 1):
        g = side.get(t, 0)
        s = 0
        # common factor: use lcm(1..8) = 840 to keep the division by j+1 exact
        for j in range(n):
            s += comb(n - 1, j) * (840 // (j + 1)) * g ** j * low ** (n - 1 - j)
        h[t] = s          # scaled by 840 * ONE^(n-1)
        low += g
    h["above"] = 840 * low ** (n - 1)
    return h


def field_job(args):
    field, passages_field, passages, goal, rounds = args
    res = {}
    for n in PLAYERS:
        scale = 840 * ONE ** (n - 1)
        ks = []
        for a, b in passages_field:
            ka, kb = kernel(a, n, goal), kernel(b, n, goal)
            ks.append(({t: v * ONE // scale for t, v in ka.items()}, {t: -(-v * ONE // scale) for t, v in kb.items()}))
        res[n] = {}
        for own, po in passages.items():
            lo = hi = 0
            for (a, b), (ka, kb) in zip(po, ks):
                lo += sum(p * ka.get(t, ka["above"]) for t, p in a.items() if t >= goal)
                hi += sum(p * kb.get(t, kb["above"]) for t, p in b.items() if t >= goal)
            # race still on after the last round: own and all opponents below goal
            rest = sum(p for t, p in po[-1][1].items() if t < goal)
            for _ in range(n - 1):
                rest = up(rest * sum(p for t, p in passages_field[-1][1].items() if t < goal))
            res[n][own] = (lo >> BITS, up(hi) + rest)
    return field, res


def dec(x, digits=24):
    s = str(x * 10 ** digits // ONE).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


def dec_up(x, digits=24):
    s = str(-(-x * 10 ** digits // ONE)).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


def main():
    model = sys.argv[1]
    goal = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    rounds = int(sys.argv[3]) if len(sys.argv) > 3 else (110 if model == "full" else 130)
    fields = sys.argv[4].split(",") if len(sys.argv) > 4 else None
    data = json.load(open(os.path.join(OUT, "dist.json")))[model]
    jobs = [(k, {int(s): int(p) for s, p in v["num"].items()}, int(v["den"]), goal, rounds) for k, v in data.items()]
    with Pool(6) as pool:
        passages = dict(pool.imap(prepare, jobs))
        res = {}
        for field, r in pool.imap(field_job, [(f, passages[f], passages, goal, rounds) for f in (fields or passages)]):
            for n in r:
                res.setdefault(n, {})[field] = {own: [dec(a), dec_up(b)] for own, (a, b) in r[n].items()}
    with open(os.path.join(OUT, f"share_{model}_{goal}.json"), "w") as f:
        json.dump(res, f)
    from fractions import Fraction as F
    worst = max(F(b) - F(a) for r in res.values() for f in r.values() for a, b in f.values())
    print(f"{model} goal {goal} rounds {rounds}: largest width of an interval {float(worst):.2e}")


if __name__ == "__main__":
    main()
