# Box list for one cert, read from the cert JSON: full s range, e [e_lo, e_lo+0.002] (top 0.0005 strip left to next slice).
import json, sys
from fractions import Fraction as Fr
from decimal import Decimal
t = sys.argv[1]; H = "/mnt/project-files/p46c2b-left-m9-2026-12-10"
r = json.load(open(f"{H}/certs/left_m9_{t}_L11.json"))
assert r["verdict"] == "EXCLUDED" and int(r["lambda"]) == 11
eh = Decimal(r["e_lo"]) + Decimal("0.0020")
assert Fr(str(eh)) <= Fr(r["e_hi"])
k = t[1:]
json.dump([[f"Bootstrap3DLeftM9T{k}", f"m9t{k}", f"left_m9_{t}_L11.json", r["s_lo"], r["s_hi"], r["e_lo"], f"{eh:.4f}", 2, 4]],
          open(f"boxes_{t}.json", "w"))
print(open(f"boxes_{t}.json").read())
