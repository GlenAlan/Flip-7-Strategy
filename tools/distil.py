"""Fit small decision trees to the best computer strategy's Hit/Stay choices.

Reads the decisions recorded by `sim distil` (data.f32 and columns.txt in the distil
folder), fits weighted decision trees of several sizes on three sets of features, and
writes each tree for `sim trees` (`trees/NAME.tree`) with a readable copy (`NAME.txt`).

Each decision is weighted by how much it matters: the best strategy's margin between
hitting and staying, in win chance. A tree that gets a decision wrong loses about that
much, so the weighted error per game estimates how much win share a tree gives up
against the best strategy (before the change of play changes which positions come up).
Forced choices (no numbers held) are not recorded.

Feature sets:
  scratch  what you can see at the table, without card counting
  card     the same plus the strategy card's own answer, so a tree can learn exceptions
  count    the same plus card counting (how many cards left would bust you)

usage: python tools/distil.py [--dir sim-cache/distil/p4] [--test 0.2] [--seed 1]
"""

import argparse
import os

import numpy as np
from sklearn.tree import DecisionTreeClassifier

LEAVES = [2, 3, 4, 6, 8, 12, 16, 24, 32]
COUNTING = {"danger", "cards_left", "bust_chance"}


def feature_sets(names):
    scratch = [i for i, n in enumerate(names) if n != "card_hit" and n not in COUNTING]
    card = [i for i, n in enumerate(names) if n not in COUNTING]
    return {"scratch": scratch, "card": card, "count": list(range(len(names)))}


def prune(clf, cols):
    """The tree as nested tuples, with splits whose two sides decide the same merged."""
    t = clf.tree_
    hit_class = list(clf.classes_).index(1.0) if 1.0 in clf.classes_ else None

    def build(i):
        if t.children_left[i] == -1:
            return ("leaf", hit_class is not None and int(np.argmax(t.value[i][0])) == hit_class)
        lo, hi = build(t.children_left[i]), build(t.children_right[i])
        if lo[0] == "leaf" and hi[0] == "leaf" and lo[1] == hi[1]:
            return lo
        return ("split", cols[t.feature[i]], float(t.threshold[i]), lo, hi)

    return build(0)


def leaves(node):
    return 1 if node[0] == "leaf" else leaves(node[3]) + leaves(node[4])


def decide(node, x):
    while node[0] == "split":
        node = node[3] if x[node[1]] <= node[2] else node[4]
    return node[1]


def to_lines(node):
    """Pre-order node list in the `sim trees` format (children after their parent)."""
    lines = []

    def walk(n):
        i = len(lines)
        lines.append(None)
        if n[0] == "leaf":
            lines[i] = f"leaf {int(n[1])}"
        else:
            lo = walk(n[3])
            hi = walk(n[4])
            lines[i] = f"split {n[1]} {n[2]!r} {lo} {hi}"
        return i

    walk(node)
    return lines


def readable(node, names, depth=0):
    pad = "  " * depth
    if node[0] == "leaf":
        return [pad + ("HIT" if node[1] else "STAY")]
    name, t = names[node[1]], node[2]
    flag = name in ("x2", "second_chance", "banking_wins", "chase", "card_hit")
    if flag:
        cond_lo, cond_hi = f"not {name}", name
    else:
        cond_lo, cond_hi = f"{name} <= {t:g}", f"{name} > {t:g}"
    return ([pad + f"if {cond_lo}:"] + readable(node[3], names, depth + 1)
            + [pad + f"if {cond_hi}:"] + readable(node[4], names, depth + 1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default="sim-cache/distil/p4")
    ap.add_argument("--test", type=float, default=0.2)
    ap.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()

    names = open(os.path.join(a.dir, "columns.txt")).read().split()
    data = np.fromfile(os.path.join(a.dir, "data.f32"), dtype="<f4").reshape(-1, len(names))
    feats = names[:-2]
    X, y, margin = data[:, :-2], data[:, -2], data[:, -1].astype(np.float64)
    keep = np.isfinite(margin)
    X, y, w = X[keep], y[keep], np.abs(margin[keep])
    rng = np.random.default_rng(a.seed)
    test = rng.random(len(y)) < a.test
    games = int(open(os.path.join(a.dir, "games.txt")).read()) if os.path.exists(os.path.join(a.dir, "games.txt")) else None
    print(f"{len(y)} decisions with a margin ({(~keep).sum()} without), {test.sum()} held out for testing")

    def loss(pred, mask):
        """Weighted disagreement: share of the total margin, and win chance per game."""
        wrong = (pred != y[mask]) * w[mask]
        share = wrong.sum() / w[mask].sum()
        per_game = wrong.sum() / (mask.sum() / len(y)) / games if games else float("nan")
        return share, per_game

    card_col = feats.index("card_hit")
    s, g = loss(X[test, card_col], test)
    print(f"the card itself: weighted disagreement {100 * s:.2f}%, about {100 * g:.2f} points of win share per game\n")

    out = os.path.join(a.dir, "trees")
    os.makedirs(out, exist_ok=True)
    for old in os.listdir(out):
        if old.endswith(".tree") or old.endswith(".txt"):
            os.remove(os.path.join(out, old))
    print(f"{'tree':<14} {'leaves':>6} {'disagree':>9} {'per game':>9}")
    for set_name, cols in feature_sets(feats).items():
        for n_leaves in LEAVES:
            clf = DecisionTreeClassifier(max_leaf_nodes=n_leaves, min_weight_fraction_leaf=0.001, random_state=a.seed)
            clf.fit(X[~test][:, cols], y[~test], sample_weight=w[~test])
            tree = prune(clf, cols)
            pred = np.array([decide(tree, x) for x in X[test]], dtype=np.float32)
            s, g = loss(pred, test)
            name = f"{set_name}-{n_leaves:02d}"
            with open(os.path.join(out, name + ".tree"), "w") as f:
                f.write(f"# {set_name} features, at most {n_leaves} leaves, {leaves(tree)} after merging\n")
                f.write("\n".join(to_lines(tree)) + "\n")
            with open(os.path.join(out, name + ".txt"), "w") as f:
                f.write("\n".join(readable(tree, feats)) + "\n")
            print(f"{name:<14} {leaves(tree):>6} {100 * s:>8.2f}% {100 * g:>8.2f}")


if __name__ == "__main__":
    main()
