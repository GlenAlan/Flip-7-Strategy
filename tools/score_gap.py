"""How the best computer strategy's stay point moves with the scores.

Reads the Hit/Stay decisions recorded by `sim distil` (data.f32 and columns.txt in the
distil folder: the best strategy in one seat against three optimal-table players). For
hands with k number cards and no modifiers or Second Chance, and for each cell of
(your banked total, best opponent's banked total), it finds the sum t that best
separates the decisions into "hit below t, stay from t" (fewest decisions on the wrong
side), and reports t with the share of decisions that rule matches.

    python tools/score_gap.py [--dir sim-cache/distil/p4] [--k 3] [--bin 20] [--dat FILE]
"""

import argparse
import os

import numpy as np


def threshold(sums, hits):
    """The t minimising wrong decisions for "hit iff sum < t", and the share matched."""
    lo, hi = int(sums.min()), int(sums.max()) + 2
    best_t, best_wrong = lo, None
    for t in range(lo, hi):
        wrong = np.count_nonzero(hits & (sums >= t)) + np.count_nonzero(~hits & (sums < t))
        if best_wrong is None or wrong < best_wrong:
            best_t, best_wrong = t, wrong
    return best_t, 1 - best_wrong / len(sums)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default="sim-cache/distil/p4")
    ap.add_argument("--k", type=int, nargs="+", default=[2, 3, 4])
    ap.add_argument("--bin", type=int, default=20)
    ap.add_argument("--min", type=int, default=300, help="fewest decisions for a cell")
    ap.add_argument("--dat", default=None, help="write the k=3 grid here for pgfplots")
    a = ap.parse_args()

    names = open(os.path.join(a.dir, "columns.txt")).read().split()
    data = np.fromfile(os.path.join(a.dir, "data.f32"), dtype="<f4").reshape(-1, len(names))
    col = {n: data[:, i] for i, n in enumerate(names)}
    plain = (col["plus"] == 0) & (col["x2"] == 0) & (col["second_chance"] == 0)
    total = col["total"].astype(int)
    opp = (col["total"] - col["lead"]).astype(int)
    print(f"{len(data)} decisions; {plain.sum()} with no modifiers or Second Chance")
    nb = (200 + a.bin - 1) // a.bin
    header = "".join(f"{f'{j * a.bin}-{min(j * a.bin + a.bin - 1, 199)}':>8}" for j in range(nb)) + "    200+"
    grids = {}
    for k in a.k:
        sel = plain & (col["numbers"] == k)
        s, h = col["sum"][sel].astype(int), col["best_hit"][sel] > 0.5
        t_all, agree_all = threshold(s, h)
        print(f"\n{k} numbers: {sel.sum()} decisions; one threshold for all scores: stay from {t_all} "
              f"(matches {100 * agree_all:.1f}%).")
        print(f"Stay from this sum, by your total (rows) and the best opponent's total (columns); '-' = under {a.min} decisions.")
        print(f"{'':>9}{header}")
        ti, oi = np.minimum(total[sel] // a.bin, nb - 1), np.minimum(opp[sel] // a.bin, nb)
        grid = np.full((nb, nb + 1), np.nan)
        matched, count = 0.0, 0
        for i in range(nb):
            cells = []
            for j in range(nb + 1):
                m = (ti == i) & (oi == j)
                if m.sum() < a.min:
                    cells.append(f"{'-':>8}")
                    continue
                t, agree = threshold(s[m], h[m])
                grid[i, j] = t
                matched += agree * m.sum()
                count += m.sum()
                cells.append(f"{t:>8}")
            print(f"{f'{i * a.bin}-{min(i * a.bin + a.bin - 1, 199)}':>9}" + "".join(cells))
        print(f"per-cell thresholds match {100 * matched / count:.1f}% of the decisions in the cells shown")
        grids[k] = grid
    if a.dat and 3 in grids:
        with open(a.dat, "w") as f:
            f.write("mine opp t\n")
            g = grids[3]
            for i in range(g.shape[0]):
                for j in range(g.shape[1]):
                    v = g[i, j]
                    f.write(f"{i * a.bin + a.bin / 2:g} {j * a.bin + a.bin / 2:g} {'nan' if np.isnan(v) else int(v)}\n")
                f.write("\n")


if __name__ == "__main__":
    main()
