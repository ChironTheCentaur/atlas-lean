"""Check the leaf theorems of a re-emitted module cover its MANIFEST rect exactly.
Reads the bounds from each leaf's `*_excluded` theorem (the Lean text), not from the emitter.
args: module_dir s_lo s_hi e_lo e_hi (fractions)  -> prints PASS/FAIL"""
import sys, re
from fractions import Fraction as F
from pathlib import Path
d = Path(sys.argv[1]); S0, S1, E0, E1 = (F(x) for x in sys.argv[2:6])
mod = d.name
pat = re.compile(r"theorem (\S+)_excluded\.\{u, v\} \{ds de : ℝ\}\s*\(hs0 : \((\d+) : ℝ\) / (\d+) ≤ ds\) \(hs1 : ds ≤ \((\d+) : ℝ\) / (\d+)\)\s*"
                 r"\(he0 : \((\d+) : ℝ\) / (\d+) ≤ de\) \(he1 : de ≤ \((\d+) : ℝ\) / (\d+)\)", re.S)
boxes = []
for p in sorted(d.glob(f"{mod}*.lean")):
    if re.search(r"(Core|Cone\d*|Iso\d*|Even\d*|Odd\d*)$", p.stem): continue
    t = p.read_text(encoding="utf-8")
    ms = pat.findall(t)
    if len(ms) != 1 or "end StatMech" not in t[-80:]: print("FAIL bad leaf", p.name, len(ms)); sys.exit(1)
    m = ms[0]; b = (F(int(m[1]), int(m[2])), F(int(m[3]), int(m[4])), F(int(m[5]), int(m[6])), F(int(m[7]), int(m[8])))
    boxes.append((p.stem, b))
bad = []
for n, (a, b, c, e) in boxes:
    if not (S0 <= a < b <= S1 and E0 <= c < e <= E1): bad.append(("outside", n))
for i in range(len(boxes)):
    for j in range(i + 1, len(boxes)):
        (n1, (a1, b1, c1, e1)), (n2, (a2, b2, c2, e2)) = boxes[i], boxes[j]
        if min(b1, b2) > max(a1, a2) and min(e1, e2) > max(c1, c2): bad.append(("overlap", n1, n2))
area = sum((b - a) * (e - c) for _, (a, b, c, e) in boxes)
if area != (S1 - S0) * (E1 - E0): bad.append(("area", str(area), str((S1 - S0) * (E1 - E0))))
print(("PASS" if not bad and boxes else "FAIL"), mod, len(boxes), "leaves", bad[:5])
sys.exit(0 if not bad and boxes else 1)
