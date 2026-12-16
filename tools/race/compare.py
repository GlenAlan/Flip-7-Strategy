"""Compares the win shares of shares.py with those of the second program, `shares` in crates/races.

Run: python tools/race/compare.py FILE   FILE = the output of `shares`; after shares.py for all models
"""
import json, os, sys
from fractions import Fraction

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "target", "race")
first = {m: json.load(open(os.path.join(OUT, f"share_{m}_200.json"))) for m in ("full", "numbers", "numbers0")}
count, worst = {}, {}
data = open(sys.argv[1], "rb").read()
for line in data.decode("utf-16" if data[:2] == b"\xff\xfe" else "utf-8-sig").splitlines():  # PowerShell writes UTF-16
    w = line.split()
    if len(w) != 5 or w[0] not in first:
        continue
    model, n, field, own, share = w
    lo, hi = (Fraction(x) for x in first[model][n][field][own])
    x = Fraction(share)
    gap = float(max(lo - x, x - hi, 0))
    count[model] = count.get(model, 0) + 1
    worst[model] = max(worst.get(model, (0, "")), (gap, f"{n} players, {own} among {field}"))
for m in count:
    print(f"{m:10}{count[m]:7} shares, largest difference {worst[m][0]:.1e} ({worst[m][1]})")
expected = {m: sum(len(own) for field in d.values() for own in field.values()) for m, d in first.items()}
print("all shares compared" if count == expected else f"MISSING: expected {expected}")
