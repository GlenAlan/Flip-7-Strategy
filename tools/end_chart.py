"""Where the best computer strategy stays near the end of the game, relative to the card.

Reads the Hit/Stay decisions recorded by `sim distil` (data.f32 and columns.txt in the
distil folder: the best strategy in one seat against three optimal-table players). Takes
the decisions near the end (someone's projected total, yours included, at least 150),
with 2 to 5 numbers and no modifiers or Second Chance. For each cell of (your banked
total, the best opponent's projected total) it finds the shift d of the card's stay point
(25/27/29/31 with 2/3/4/5 numbers) that best separates the decisions into "hit below the
card's stay point + d, stay from it", and reports d with the share of decisions it
matches. These are the starting values of the endgame chart in `sim levels --part chart`.

    python tools/end_chart.py [--dir sim-cache/distil/p4] [--near 150]
"""

import argparse
import os

import numpy as np

ROWS = [(0, 140), (140, 160), (160, 180), (180, 400)]
COLS = [(0, 150), (150, 170), (170, 190), (190, 200), (200, 1000)]
STAY = {2: 25, 3: 27, 4: 29, 5: 31}


def best_shift(rel, hit):
    """The d minimising wrong decisions for "hit iff rel < d", and the share matched."""
    best = None
    for d in range(-30, 31):
        wrong = np.count_nonzero(hit & (rel >= d)) + np.count_nonzero(~hit & (rel < d))
        if best is None or wrong < best[1]:
            best = (d, wrong)
    return best[0], 1 - best[1] / len(rel)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default="sim-cache/distil/p4")
    ap.add_argument("--near", type=int, default=150)
    ap.add_argument("--min", type=int, default=300, help="fewest decisions for a cell")
    a = ap.parse_args()

    names = open(os.path.join(a.dir, "columns.txt")).read().split()
    data = np.fromfile(os.path.join(a.dir, "data.f32"), dtype="<f4").reshape(-1, len(names))
    col = {n: data[:, i] for i, n in enumerate(names)}
    k = col["numbers"].astype(int)
    plain = (col["plus"] == 0) & (col["x2"] == 0) & (col["second_chance"] == 0)
    me = col["total"].astype(int)
    mine = col["projected"].astype(int)
    opp = (col["projected"] + col["behind_projected"]).astype(int)
    hit = col["best_hit"] > 0.5
    sel = plain & (k >= 2) & (k <= 5) & (np.maximum(mine, opp) >= a.near)
    stay = np.array([STAY.get(int(x), 0) for x in range(8)])
    rel = col["sum"].astype(int) - stay[np.minimum(k, 7)]
    print(f"{sel.sum()} decisions near the end (from {a.near}) with 2 to 5 numbers and no modifiers")
    print("Shift of the card's stay point, by your banked total (rows) and the best opponent's")
    print("projected total (columns); matched share and decisions in brackets.")
    print(f"{'':>10}" + "".join(f"{f'{lo}-{hi - 1}' if hi < 400 else f'{lo}+':>20}" for lo, hi in COLS))
    for lo, hi in ROWS:
        line = f"{f'{lo}-{hi - 1}' if hi < 400 else f'{lo}+':>10}"
        for clo, chi in COLS:
            m = sel & (me >= lo) & (me < hi) & (opp >= clo) & (opp < chi)
            if m.sum() < a.min:
                line += f"{'-':>20}"
                continue
            d, agree = best_shift(rel[m], hit[m])
            line += f"{f'{d:+d} ({100 * agree:.0f}%, {m.sum() / 1000:.0f}k)':>20}"
        print(line)


if __name__ == "__main__":
    main()
