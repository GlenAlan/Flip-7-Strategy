"""Prints the win shares of shares.py (goal 200) as tables."""
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "target", "race")
names = {"rho": "round-optimal", "tau": "23/24/25/27/35", "tau'": "--/27/29/31/40"}
dist = json.load(open(os.path.join(OUT, "dist.json")))
for model, title in (("full", "FULL ROUND"), ("numbers", "NUMBERS ONLY, 15-POINT BONUS"), ("numbers0", "NUMBERS ONLY, NO BONUS")):
    d = json.load(open(os.path.join(OUT, f"share_{model}_200.json")))
    print(f"{title}: win share in percent of one player against n-1 round-optimal players (race to 200)")
    print(f"{'policy':16}{'mean':>10}{'sd':>8}" + "".join(f"{'n=' + str(n):>12}" for n in range(2, 9)))
    for o in d["2"]["rho"]:
        v = dist[model][o]; den = int(v["den"])
        m = sum(int(s) * int(p) for s, p in v["num"].items()) / den
        s2 = (sum(int(s) ** 2 * int(p) for s, p in v["num"].items()) / den - m * m) ** .5
        print(f"{names.get(o, 'threshold ' + o):16}{m:10.5f}{s2:8.3f}" + "".join(f"{100 * float(d[str(n)]['rho'][o][0]):12.8f}" for n in range(2, 9)))
    print()
