"""Why does a policy with fewer points per round win more? Fewer points, more spread, shape.

The opponents' scores A (mean a, standard deviation s) are changed into the own scores B step by step:
  points   A shifted to the mean of B
  spread   then stretched to the standard deviation of B
  shape    then replaced by B itself
and each step changes the win share. Shifted scores are handled exactly (totals are whole numbers plus
rounds * shift). Stretched scores are put on a grid of 1/64 point, a score between two grid points being
split between them so that the mean is exact.

Also: the share of --/27/29/31/40 against three round-optimal players when every round of it is given the
points that 23/24/25/27/35 scores more.

Run: python tools/race/why.py   after dist.py (about ten minutes)
"""
import json, os
from fractions import Fraction as F
from math import ceil, floor

import numpy as np

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "target", "race")
GOAL = 200


def load(model):
    """{policy: probabilities of the scores 0..171} and {policy: exact mean}"""
    dist, mean = {}, {}
    for k, v in json.load(open(os.path.join(OUT, "dist.json")))[model].items():
        den = int(v["den"])
        a = np.zeros(172)
        for s, p in v["num"].items():
            a[int(s)] = int(p) / den
        dist[k], mean[k] = a, F(sum(int(s) * int(p) for s, p in v["num"].items()), den)
    return dist, mean


def shifted(own, field, shift, n, rounds=80):
    """share of one player with scores own + shift (a fraction) against n-1 players with scores from field"""
    lo = 60
    below = np.zeros(GOAL + lo)
    below[lo] = 1.0  # index = whole-number part of the total + lo
    other = np.zeros(GOAL)
    other[0] = 1.0
    won = 0.0
    for r in range(1, rounds + 1):
        full, ff = np.convolve(below, own), np.convolve(other, field)
        cum = np.cumsum(ff)
        need = ceil(GOAL - r * shift)  # whole-number part needed to reach the goal
        assert need <= GOAL + lo
        for s in range(need, len(full) - lo):
            p, v = full[s + lo], s + r * shift
            if p == 0:
                continue
            if v.denominator == 1:
                t = int(v)
                w, g = cum[min(t - 1, len(cum) - 1)], ff[t] if t < len(ff) else 0.0
                won += p * sum((w + g) ** i * w ** (n - 1 - i) for i in range(n)) / n
            else:
                won += p * cum[min(floor(v), len(cum) - 1)] ** (n - 1)
        below = full[: need + lo].copy()
        other = ff[:GOAL]
    return won


def grid(values, probs, h):
    """distribution on the grid: array a, offset o: value (i + o) / h"""
    v = np.asarray(values) * h
    lo = np.floor(v + 1e-9).astype(int)
    fr = np.clip(v - lo, 0, 1)
    o = lo.min()
    a = np.zeros(lo.max() + 2 - o)
    np.add.at(a, lo - o, probs * (1 - fr))
    np.add.at(a, lo + 1 - o, probs * fr)
    return a, o


def passages(dist, h, rounds):
    """chances of the first totals at or above the goal, the best key (early round, high total) first"""
    a, o = dist
    g, low = GOAL * h, 400 * h  # totals may become slightly negative
    below = np.zeros(g + low)
    below[low] = 1.0
    size = 1 << int(np.ceil(np.log2(len(below) + len(a) + 4)))
    fa = np.fft.rfft(a, size)
    out = []
    for _ in range(rounds):
        nxt = np.maximum(np.fft.irfft(np.fft.rfft(below, size) * fa, size)[: len(below) + len(a) - 1], 0)
        full = np.zeros(g + low + 400 * h)
        idx = np.arange(len(nxt)) + o
        ok = (idx >= 0) & (idx < len(full))
        np.add.at(full, idx[ok], nxt[ok])
        out.append(full[g + low:][::-1].copy())
        below = full[: g + low].copy()
    return np.concatenate(out)


def share(own, field, n):
    f, o = field[::-1], own[::-1]
    rest = 1 - f.sum()
    hi = np.cumsum(f) + rest
    lo = np.concatenate([[rest], hi[:-1]])
    return float(sum((o * hi ** i * lo ** (n - 1 - i)).sum() for i in range(n)) / n)


def table(model, policies):
    d, mu = load(model)
    x = np.arange(172)
    a, m = d["rho"], float(mu["rho"])
    s = ((a * x * x).sum() - m ** 2) ** 0.5
    print(f"{model}, opponents round-optimal: 100 n (share - 1/n), in percent of an equal share")
    print("policy            n    points    spread     shape     total")
    for name in policies:
        b, mb = d[name], float(mu[name])
        sb = ((b * x * x).sum() - mb ** 2) ** 0.5
        stretched = passages(grid((x - m) * sb / s + mb, a, 64), 64, 60)
        plain = passages(grid(x, a, 64), 64, 60)
        own, field = passages(grid(x, b, 1), 1, 70), passages(grid(x, a, 1), 1, 70)
        for n in (2, 3, 4, 5, 6, 8):
            t1 = 100 * n * shifted(a, a, (mu[name] - mu["rho"]).limit_denominator(10 ** 9), n) - 100
            t2 = 100 * n * share(stretched, plain, n) - 100
            t3 = 100 * n * share(own, field, n) - 100
            print(f"{name:15} {n:3} {t1:9.3f} {t2 - t1:9.3f} {t3 - t2:9.3f} {t3:9.3f}", flush=True)
    return d, mu


if __name__ == "__main__":
    steep = "tau'"
    d, mu = table("full", ["25", "27", steep])
    gap = (mu["tau"] - mu[steep]).limit_denominator(10 ** 9)
    print(f"tau' with {float(gap):.6f} points added to every round, against three round-optimal players: "
          f"{100 * shifted(d[steep], d['rho'], gap, 4):.6f}%")
    table("numbers0", ["26"])
