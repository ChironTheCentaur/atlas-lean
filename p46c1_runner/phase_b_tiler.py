#!/usr/bin/env python3
"""
P46-C1 Phase B Adaptive 3-Slab Tiling Planner for the 3D Ising Closed 2D Island.

Proved Lambda=7 strip (#169):     [0.5000, 0.5184] x [0.5000, 1.4600]
Target island box (#105 / #169):  [0.5170, 0.5195] x [1.4000, 1.4250]
  (intersection with strip:       [0.5170, 0.5184] x [1.4000, 1.4250])

Three slabs to exclude for `isingIslandBoxPDE_enclosure`:
  - Left slab:   [0.5000, 0.5170] x [0.5000, 1.4600]
  - Bottom slab: [0.5170, 0.5184] x [0.5000, 1.4000]
  - Top slab:    [0.5170, 0.5184] x [1.4250, 1.4600]

This planner:
  1. Loads all completed EXCLUDED certificates from a results directory.
  2. Certifies each functional's maximal excluded rectangle (via certify_rect.py).
  3. Performs exact rational 2D rectangle subtraction against the 3 slabs.
  4. Assigns the minimal derivative order L in {5, 7, 9, 11, 15} to each uncovered
     sub-rectangle based on distance to the 3D Ising kink (0.51815, 1.412625).
  5. Outputs `phase_b_plan.json` with prioritized Phase B SDPB centers.
"""

import argparse
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
from typing import List, Tuple

D = Decimal
F = Fraction

Rect = Tuple[F, F, F, F]  # (sLo, sHi, eLo, eHi)

ISING_S = F(51815, 100000)
ISING_E = F(1412625, 1000000)

SLABS = {
    "left":   (F(1, 2),       F(517, 1000),  F(1, 2),      F(73, 50)),
    "bottom": (F(517, 1000),  F(5184, 10000), F(1, 2),     F(7, 5)),
    "top":    (F(517, 1000),  F(5184, 10000), F(57, 40),   F(73, 50)),
}


def rect_area(r: Rect) -> F:
    return max(F(0), r[1] - r[0]) * max(F(0), r[3] - r[2])


def rect_intersect(a: Rect, b: Rect) -> Rect:
    return (max(a[0], b[0]), min(a[1], b[1]), max(a[2], b[2]), min(a[3], b[3]))


def rect_subtract_one(r: Rect, cut: Rect) -> List[Rect]:
    r"""Exact subtraction r \ cut, returning up to 4 disjoint non-empty sub-rectangles."""
    ix = rect_intersect(r, cut)
    if ix[0] >= ix[1] or ix[2] >= ix[3]:
        return [r]
    out: List[Rect] = []
    # Left strip
    if r[0] < ix[0]:
        out.append((r[0], ix[0], r[2], r[3]))
    # Right strip
    if ix[1] < r[1]:
        out.append((ix[1], r[1], r[2], r[3]))
    # Bottom middle strip
    if r[2] < ix[2]:
        out.append((ix[0], ix[1], r[2], ix[2]))
    # Top middle strip
    if ix[3] < r[3]:
        out.append((ix[0], ix[1], ix[3], r[3]))
    return out


def subtract_rects(initial: List[Rect], cuts: List[Rect]) -> List[Rect]:
    rem = list(initial)
    for c in cuts:
        nxt: List[Rect] = []
        for r in rem:
            nxt.extend(rect_subtract_one(r, c))
        rem = nxt
    return rem


def dist_to_ising_kink(r: Rect) -> float:
    cs = (r[0] + r[1]) / 2
    ce = (r[2] + r[3]) / 2
    # Weighted distance matching typical island aspect ratio (d_s ~ 0.001, d_e ~ 0.01)
    ds = float(cs - ISING_S) / 0.0015
    de = float(ce - ISING_E) / 0.015
    return (ds * ds + de * de) ** 0.5


def recommend_lambda(r: Rect) -> int:
    """Choose the cheapest derivative order L expected to exclude the rectangle center."""
    d = dist_to_ising_kink(r)
    if d > 8.0:
        return 5
    if d > 4.0:
        return 7
    if d > 2.2:
        return 9
    if d > 1.4:
        return 11
    return 15


def fmt_rect(r: Rect) -> List[str]:
    return [f"{float(x):.6f}" for x in r]


def plan_phase_b(certified_rects: List[Rect]) -> dict:
    plan = {"slabs": {}, "next_points": []}
    for name, slab in SLABS.items():
        rem = subtract_rects([slab], certified_rects)
        total_a = rect_area(slab)
        rem_a = sum((rect_area(r) for r in rem), F(0))
        cov_pct = float((total_a - rem_a) / total_a * 100) if total_a > 0 else 100.0
        plan["slabs"][name] = {
            "slab": fmt_rect(slab),
            "covered_pct": round(cov_pct, 2),
            "uncovered_count": len(rem),
        }
        for idx, r in enumerate(rem):
            cs = (r[0] + r[1]) / 2
            ce = (r[2] + r[3]) / 2
            L_rec = recommend_lambda(r)
            plan["next_points"].append({
                "tag": f"phaseb_{name}_{idx}",
                "slab": name,
                "delta_sigma": f"{float(cs):.6f}",
                "delta_eps": f"{float(ce):.6f}",
                "recommended_lambda": L_rec,
                "kink_dist": round(dist_to_ising_kink(r), 3),
                "rect": fmt_rect(r),
            })
    # Prioritize cheapest Lambda first (fast early wins), then closest to kink
    plan["next_points"].sort(key=lambda p: (p["recommended_lambda"], p["kink_dist"]))
    return plan


def emit_phase_b_shell(plan: dict) -> str:
    """Emit a resumable POSIX sh script to execute the minimal uncovered Phase B points."""
    lines = [
        "#!/bin/sh",
        "set -eu",
        'CORES="${CORES:-12}"',
        'PRECISION="${PRECISION:-512}"',
        'SDPB_IMAGE="${SDPB_IMAGE:-bootstrapcollaboration/sdpb:3.1.0}"',
        'SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"',
        'WORK_DIR="${WORK_DIR:-$HOME/p46c1_work}"',
        "",
        'echo "=== P46-C1 Phase B Adaptive Slab Closure ==="',
    ]
    for pt in plan.get("next_points", []):
        tag = pt["tag"]
        ds = pt["delta_sigma"]
        de = pt["delta_eps"]
        L = pt["recommended_lambda"]
        lines.append(
            f'CERT_MODE=1 SKIP_SELF_TEST=1 LAMBDA={L} CORES="$CORES" PRECISION="$PRECISION" '
            f'WORK_DIR="$WORK_DIR" CUSTOM_POINT="{tag} {ds} {de}" "$SCRIPT_DIR/run_phase_a.sh"'
        )
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description="Plan adaptive Phase B tiling for 3D Ising slabs")
    ap.add_argument("--results-dir", type=Path, required=True, help="Directory with *_L*.json certs")
    ap.add_argument("--runner-dir", type=Path, default=None, help="Directory with p46c1_phase_a.py")
    ap.add_argument("--k-check", type=int, default=55, help="Radial truncation K for rect certification")
    ap.add_argument("--out", type=Path, default=Path("phase_b_plan.json"), help="Output plan JSON")
    ap.add_argument("--emit-sh", type=Path, default=None, help="Optional path to emit run_phase_b.sh")
    ap.add_argument("--emit-lean-dir", type=Path, default=None, help="Optional dir to emit Lean 4 snippets")
    args = ap.parse_args()

    import certify_rect as cr
    phase_a_mod = cr.load_phase_a_module(args.runner_dir)
    strip_bounds = (D("0.5000"), D("0.5184"), D("0.5000"), D("1.4600"))
    if args.emit_lean_dir:
        args.emit_lean_dir.mkdir(parents=True, exist_ok=True)

    cert_rects: List[Rect] = []
    cert_summaries = []
    for p in sorted(args.results_dir.glob("*_L*.json")):
        if p.name.startswith("phase_a_summary") or p.name.startswith("phase_b_summary"):
            continue
        rec = json.loads(p.read_text())
        if rec.get("verdict") != "EXCLUDED" or "alpha_rational_220bit" not in rec:
            continue
        alpha_dec = [D(int(n)) / D(int(d)) for n, d in rec["alpha_rational_220bit"]]
        res = cr.grow_certified_rect(
            alpha_dec, D(rec["delta_sigma"]), D(rec["delta_eps"]),
            int(rec["lambda"]), strip_bounds, phase_a_mod, K_check=args.k_check,
        )
        if res.get("ok"):
            r = tuple(F(x) for x in res["rect"])
            cert_rects.append(r)
            cert_summaries.append({"tag": rec["tag"], "lambda": rec["lambda"], **res})
            print(f"[cert] {rec['tag']} (L={rec['lambda']}): rect={res['rect']} id_lo={res['id_lo']:.3e}")
            if args.emit_lean_dir:
                lean_path = args.emit_lean_dir / f"{rec['tag']}_L{rec['lambda']}.lean"
                lean_path.write_text(
                    cr.emit_lean_cert_snippet(rec["tag"], int(rec["lambda"]), rec["alpha_rational_220bit"], res["rect"])
                )
                print(f"[lean] Wrote {lean_path}")

    plan = plan_phase_b(cert_rects)
    plan["certified_rects"] = cert_summaries
    args.out.write_text(json.dumps(plan, indent=2))
    if args.emit_sh:
        args.emit_sh.write_text(emit_phase_b_shell(plan))
        print(f"[sh] Wrote {args.emit_sh}")
    print(f"[plan] Wrote {args.out}: {len(plan['next_points'])} uncovered sub-rectangles remaining")
    for sname, info in plan["slabs"].items():
        print(f"  slab {sname:6s}: {info['covered_pct']:6.2f}% covered ({info['uncovered_count']} remaining)")


if __name__ == "__main__":
    main()
