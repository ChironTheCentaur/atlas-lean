# Coverage check from the Lean text: collect every `theorem *_excluded` rect (hs0/hs1/he0/he1 bounds) in
# Bootstrap3DLeftM9T0[4-9]*.lean under DIR, and test that their union covers [s0,s1]x[e0,e1] exactly
# (grid of all breakpoints; each cell centre must lie in some rect). args: DIR s0 s1 e0 e1 [--plant]
import re, sys
from fractions import Fraction as F
from pathlib import Path
d, s0, s1, e0, e1 = sys.argv[1], *map(F, sys.argv[2:6])
pat = re.compile(r"theorem \S+_excluded[^\n]*\n\s*\(hs0 : \((\d+) : ℝ\) / (\d+) ≤ ds\) \(hs1 : ds ≤ \((\d+) : ℝ\) / (\d+)\)\s*\n"
                 r"\s*\(he0 : \((\d+) : ℝ\) / (\d+) ≤ de\) \(he1 : de ≤ \((\d+) : ℝ\) / (\d+)\)")
rects = []
for p in Path(d).glob("Bootstrap3DLeftM9T0[4-9]*.lean"):
    if re.search(r"(Core|Cone\d*|Even\d*|Odd\d*)\.lean$", p.name): continue
    for m in pat.finditer(p.read_text()):
        a = [int(x) for x in m.groups()]
        rects.append((F(a[0], a[1]), F(a[2], a[3]), F(a[4], a[5]), F(a[6], a[7]), p.stem))
if "--plant" in sys.argv:  # drop the rect containing the region's centre: must then report a hole
    c = ((s0 + s1) / 2, (e0 + e1) / 2)
    rects = [r for r in rects if not (r[0] <= c[0] <= r[1] and r[2] <= c[1] <= r[3])]
xs = sorted({s0, s1} | {x for r in rects for x in r[:2] if s0 < x < s1})
ys = sorted({e0, e1} | {y for r in rects for y in r[2:4] if e0 < y < e1})
holes = [(xs[i], xs[i+1], ys[j], ys[j+1]) for i in range(len(xs)-1) for j in range(len(ys)-1)
         if not any(r[0] <= (xs[i]+xs[i+1])/2 <= r[1] and r[2] <= (ys[j]+ys[j+1])/2 <= r[3] for r in rects)]
print(f"{len(rects)} leaf rects; region [{s0},{s1}]x[{e0},{e1}]; holes: {len(holes)}")
for h in holes[:10]: print("  HOLE", [str(float(x)) for x in h])
sys.exit(1 if holes else 0)
