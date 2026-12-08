#!/usr/bin/env python3
"""Exact rational 2D geometric coverage checker for P46-C2b-7 excluded theorems."""
import os
import re
from fractions import Fraction
from pathlib import Path

OUT_DIR = Path(
    os.environ.get(
        "ATLAS_OUT_DIR",
        "/home/antigravity/ci-worktree/PhyslibExt/CondensedMatter/IsingModel/Criticality",
    )
)

MIXED_RE = re.compile(
    r"theorem\s+(\w+_excluded)\.\{u,\s*v\}\s*\{ds\s+de\s*:\s*ℝ\}\s*"
    r"\(hs0\s*:\s*\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)\s*≤\s*ds\)\s*"
    r"\(hs1\s*:\s*ds\s*≤\s*\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)\)\s*"
    r"\(he0\s*:\s*\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)\s*≤\s*de\)\s*"
    r"\(he1\s*:\s*de\s*≤\s*\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)\)\s*:\s*"
    r"¬\s*isingMixedODE\.\{u,\s*v\}\s*(\d+)",
    re.S,
)

SINGLE_RE = re.compile(
    r"theorem\s+(\w+_excluded)\.\{u,\s*v\}\s*\{ds\s+de\s*:\s*ℝ\}\s*"
    r"\(hs0\s*:\s*\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)\s*≤\s*ds\)\s*"
    r"\(hs1\s*:\s*ds\s*≤\s*\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)\)\s*"
    r"\(he0\s*:\s*\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)\s*≤\s*de\)\s*:\s*"
    r"¬\s*isingMixedODE\.\{u,\s*v\}\s*(\d+)",
    re.S,
)

# Also capture legacy single-file theorems in Bootstrap3D*Slab* if any
TOP_MAX_E = Fraction(2, 1)


def collect_rects():
    rects = []
    for p in sorted(OUT_DIR.glob("Bootstrap3D*.lean")):
        name = p.stem
        if any(name.endswith(suf) for suf in ("Core", "Cone", "Iso", "Even")):
            continue
        if re.search(r"(Core|Cone\d+|Iso\d+|Even\d+|Odd\d+|Sp\d+)$", name):
            continue
        txt = p.read_text()
        for m in MIXED_RE.finditer(txt):
            thm = m.group(1)
            s0 = Fraction(int(m.group(2)), int(m.group(3)))
            s1 = Fraction(int(m.group(4)), int(m.group(5)))
            e0 = Fraction(int(m.group(6)), int(m.group(7)))
            e1 = Fraction(int(m.group(8)), int(m.group(9)))
            L = int(m.group(10))
            rects.append((name, thm, "mixed", L, s0, s1, e0, e1))
        for m in SINGLE_RE.finditer(txt):
            thm = m.group(1)
            s0 = Fraction(int(m.group(2)), int(m.group(3)))
            s1 = Fraction(int(m.group(4)), int(m.group(5)))
            e0 = Fraction(int(m.group(6)), int(m.group(7)))
            L = int(m.group(8))
            rects.append((name, thm, "single", L, s0, s1, e0, TOP_MAX_E))
    return rects


def check_region(label, rects, S0, S1, E0, E1, show_holes=True):
    # Filter overlapping rects
    rel = [r for r in rects if r[5] > S0 and r[4] < S1 and r[7] > E0 and r[6] < E1]
    xs = sorted({S0, S1} | {min(max(r[4], S0), S1) for r in rel} | {min(max(r[5], S0), S1) for r in rel})
    ys = sorted({E0, E1} | {min(max(r[6], E0), E1) for r in rel} | {min(max(r[7], E0), E1) for r in rel})
    total_area = (S1 - S0) * (E1 - E0)
    cov_area = Fraction(0)
    holes = []
    for i in range(len(xs) - 1):
        xa, xb = xs[i], xs[i + 1]
        for j in range(len(ys) - 1):
            ya, yb = ys[j], ys[j + 1]
            covered = any(r[4] <= xa and xb <= r[5] and r[6] <= ya and yb <= r[7] for r in rel)
            area = (xb - xa) * (yb - ya)
            if covered:
                cov_area += area
            else:
                holes.append((xa, xb, ya, yb))
    pct = float(cov_area / total_area) * 100.0
    print(f"{label:38s}: {pct:6.2f}% covered ({len(rel)} rects, {len(holes)} uncovered cells)")
    if show_holes and holes:
        # Merge adjacent y-intervals per x-strip
        by_x = {}
        for xa, xb, ya, yb in holes:
            by_x.setdefault((xa, xb), []).append((ya, yb))
        for (xa, xb), ylist in sorted(by_x.items()):
            ylist.sort()
            merged = []
            for ya, yb in ylist:
                if merged and merged[-1][1] == ya:
                    merged[-1] = (merged[-1][0], yb)
                else:
                    merged.append((ya, yb))
            y_str = ", ".join(f"[{float(ya):.5f},{float(yb):.5f}]" for ya, yb in merged)
            print(f"    HOLE s=[{float(xa):.6f},{float(xb):.6f}]: e in {y_str}")
    return len(holes) == 0


if __name__ == "__main__":
    rects = collect_rects()
    print(f"Total emitted/committed tile theorems parsed: {len(rects)}")
    check_region("Top Slab hT [0.5170,0.5184]x[1.425,1.46]", rects, Fraction(5170, 10000), Fraction(5184, 10000), Fraction(1425, 1000), Fraction(1460, 1000))
    check_region("Bottom Slab hB [0.5170,0.5184]x[0.5,1.4]", rects, Fraction(5170, 10000), Fraction(5184, 10000), Fraction(5, 10), Fraction(14, 10))
    check_region("Full Base [0.500,0.5184]x[0.50,0.90]", rects, Fraction(5000, 10000), Fraction(5184, 10000), Fraction(5, 10), Fraction(9, 10))
    check_region("Left Slab hL [0.500,0.517]x[0.50,1.46]", rects, Fraction(5000, 10000), Fraction(5170, 10000), Fraction(5, 10), Fraction(146, 100))
