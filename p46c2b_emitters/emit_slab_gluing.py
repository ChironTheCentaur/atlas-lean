#!/usr/bin/env python3
"""
Exact rational binary-tree SlabExcluded gluing emitter & planted-gap control harness
for P46-C2b-7 (`Bootstrap3DIslandCapstone`).

Given emitted `*_excluded` theorems in `Criticality/`, this script:
  1. Constructs an exact rational KD-tree (using only `slabExcluded_split_x`,
     `slabExcluded_split_y`, `slabExcluded_mono`, and `isingMixedODE_mono`) covering
     any target slab `[s_lo, s_hi] x [e_lo, e_hi]`.
  2. Emits a compact, fast-compiling Lean 4 slab module (zero `linarith` blowup!).
  3. Runs a planted-gap mutation control (`--planted-gap`): drops individual tiles
     one-by-one and asserts the geometric cover fails whenever a non-redundant tile
     is removed.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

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


@dataclass(frozen=True)
class Tile:
    mod: str
    thm: str
    L: int
    s0: Fraction
    s1: Fraction
    e0: Fraction
    e1: Fraction
    is_single: bool

    def covers(self, a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> bool:
        return self.s0 <= a and b <= self.s1 and self.e0 <= c and d <= self.e1

    def overlaps_interior(self, a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> bool:
        return self.s0 < b and a < self.s1 and self.e0 < d and c < self.e1


@dataclass
class LeafNode:
    tile: Tile
    a: Fraction
    b: Fraction
    c: Fraction
    d: Fraction


@dataclass
class SplitNode:
    axis: str  # "x" or "y"
    mid: Fraction
    lo: LeafNode | SplitNode
    hi: LeafNode | SplitNode


def load_tiles(out_dir: Path) -> list[Tile]:
    tiles: list[Tile] = []
    for p in sorted(out_dir.glob("Bootstrap3D*.lean")):
        txt = p.read_text(encoding="utf-8")
        for m in MIXED_RE.finditer(txt):
            thm, sn0, sd0, sn1, sd1, en0, ed0, en1, ed1, L = m.groups()
            tiles.append(
                Tile(
                    mod=p.stem,
                    thm=thm,
                    L=int(L),
                    s0=Fraction(int(sn0), int(sd0)),
                    s1=Fraction(int(sn1), int(sd1)),
                    e0=Fraction(int(en0), int(ed0)),
                    e1=Fraction(int(en1), int(ed1)),
                    is_single=False,
                )
            )
        for m in SINGLE_RE.finditer(txt):
            thm, sn0, sd0, sn1, sd1, en0, ed0, L = m.groups()
            tiles.append(
                Tile(
                    mod=p.stem,
                    thm=thm,
                    L=int(L),
                    s0=Fraction(int(sn0), int(sd0)),
                    s1=Fraction(int(sn1), int(sd1)),
                    e0=Fraction(int(en0), int(ed0)),
                    e1=Fraction(10, 1),
                    is_single=True,
                )
            )
    return tiles


def build_kd_cover(
    tiles: list[Tile], a: Fraction, b: Fraction, c: Fraction, d: Fraction
) -> LeafNode | SplitNode:
    """Build an exact rational binary KD-tree covering `[a, b] x [c, d]`."""
    rel = [t for t in tiles if t.overlaps_interior(a, b, c, d)]
    for t in rel:
        if t.covers(a, b, c, d):
            return LeafNode(tile=t, a=a, b=b, c=c, d=d)

    xs = sorted({x for t in rel for x in (t.s0, t.s1) if a < x < b})
    ys = sorted({y for t in rel for y in (t.e0, t.e1) if c < y < d})
    if not xs and not ys:
        raise ValueError(
            f"UNCOVERED CELL: [{float(a):.6f},{float(b):.6f}] x [{float(c):.6f},{float(d):.6f}]"
        )

    # Prefer splitting along an axis with a clean full-height or full-width cut (minimizes tree size)
    if xs and (len(xs) >= len(ys) or not ys):
        mid = xs[len(xs) // 2]
        return SplitNode(
            axis="x",
            mid=mid,
            lo=build_kd_cover(rel, a, mid, c, d),
            hi=build_kd_cover(rel, mid, b, c, d),
        )
    mid = ys[len(ys) // 2]
    return SplitNode(
        axis="y",
        mid=mid,
        lo=build_kd_cover(rel, a, b, c, mid),
        hi=build_kd_cover(rel, a, b, mid, d),
    )


def used_tiles(node: LeafNode | SplitNode) -> set[Tile]:
    if isinstance(node, LeafNode):
        return {node.tile}
    return used_tiles(node.lo) | used_tiles(node.hi)


def tree_stats(node: LeafNode | SplitNode) -> tuple[int, int]:
    """Return (leaf_count, depth)."""
    if isinstance(node, LeafNode):
        return (1, 1)
    l1, d1 = tree_stats(node.lo)
    l2, d2 = tree_stats(node.hi)
    return (l1 + l2, 1 + max(d1, d2))


SLABS = {
    "top": (Fraction(517, 1000), Fraction(5184, 10000), Fraction(57, 40), Fraction(73, 50)),
    "base": (Fraction(1, 2), Fraction(5184, 10000), Fraction(1, 2), Fraction(9, 10)),
    "bottom": (Fraction(517, 1000), Fraction(5184, 10000), Fraction(1, 2), Fraction(7, 5)),
    "left": (Fraction(1, 2), Fraction(517, 1000), Fraction(1, 2), Fraction(73, 50)),
}

PKG = "PhyslibExt.CondensedMatter.IsingModel.Criticality"

COPYRIGHT = """/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
"""


def _q_lean(f: Fraction) -> str:
    return f"({f.numerator} : ℝ) / {f.denominator}"


def _emit_kd_term(node: LeafNode | SplitNode, indent: int = 2, depth: int = 0) -> list[str]:
    sp = " " * indent
    if isinstance(node, LeafNode):
        t = node.tile
        call_args = ["(by linarith)", "(by linarith)", "(by linarith)"]
        if not t.is_single:
            call_args.append("(by linarith)")
        inner = f"{t.thm}.{{u, v}} " + " ".join(call_args)
        if t.L == 15:
            return [f"{sp}exact {inner} hM"]
        return [
            f"{sp}exact {inner}",
            f"{sp}  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)",
        ]
    var = "ds" if node.axis == "x" else "de"
    mid_s = _q_lean(node.mid)
    hn = f"h{depth}"
    lines = [f"{sp}rcases le_total {var} ({mid_s}) with {hn} | {hn}"]
    lines.append(f"{sp}·")
    lines.extend(_emit_kd_term(node.lo, indent + 2, depth + 1))
    lines.append(f"{sp}·")
    lines.extend(_emit_kd_term(node.hi, indent + 2, depth + 1))
    return lines


def emit_slab_lean(
    slab_name: str,
    thm_name: str,
    tree: LeafNode | SplitNode,
    a: Fraction,
    b: Fraction,
    c: Fraction,
    d: Fraction,
) -> str:
    used = sorted(used_tiles(tree), key=lambda t: t.mod)
    mods = sorted({t.mod for t in used})
    out = [
        COPYRIGHT,
        f"public import {PKG}.Bootstrap3DMixedIslandPDEBridge\n",
        f"public import {PKG}.Bootstrap3DFastDiagODECert\n",
    ]
    for m in mods:
        out.append(f"public import {PKG}.{m}\n")
    out.append(
        f"\n/-!\n# Exact 2D Rational Cover for `{slab_name}` Slab (`P46-C2b-7`)\n\n"
        f"Glues `{len(used)}` pure-kernel tile exclusions into `SlabExcluded` on\n"
        f"`[{a}, {b}] × [{c}, {d}]`.\n-/\n\n"
        "@[expose] public section\n\n"
        "namespace StatMech\nnamespace Ising\nnamespace Criticality\nnamespace Bootstrap3D\n\n"
        f"theorem {thm_name}.{{u, v}} :\n"
        f"    SlabExcluded (isingIslandSysPDE (isingMixedODE.{{u, v}} 15 (by decide)))\n"
        f"      ({_q_lean(a)}) ({_q_lean(b)}) ({_q_lean(c)}) ({_q_lean(d)}) := by\n"
        "  intro ds de hs0 hs1 he0 he1 hSys\n"
        "  have hM := hSys.2.2.2\n"
    )
    out.append("\n".join(_emit_kd_term(tree, indent=2)) + "\n")
    out.append(
        "\nend Bootstrap3D\nend Criticality\nend Ising\nend StatMech\n"
    )
    return "".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description="KD-tree slab cover & planted-gap harness")
    ap.add_argument("--slab", choices=list(SLABS.keys()), default="top")
    ap.add_argument("--out-dir", type=Path, default=OUT_DIR)
    ap.add_argument("--planted-gap", action="store_true", help="Drop each used tile and verify cover fails")
    ap.add_argument("--emit-lean", type=Path, default=None, help="Optional path to write Lean slab module")
    ap.add_argument("--thm-name", default=None, help="Theorem name for --emit-lean")
    args = ap.parse_args()

    tiles = load_tiles(args.out_dir)
    a, b, c, d = SLABS[args.slab]
    tree = build_kd_cover(tiles, a, b, c, d)
    used = sorted(used_tiles(tree), key=lambda t: (t.mod, t.thm))
    leaves, depth = tree_stats(tree)
    print(
        f"SLAB `{args.slab}` COVERED 100%: {len(used)} unique tiles, {leaves} KD-leaves, depth {depth}"
    )

    if args.emit_lean is not None:
        thm = args.thm_name or f"ising_{args.slab}_slab_excluded"
        code = emit_slab_lean(args.slab, thm, tree, a, b, c, d)
        args.emit_lean.write_text(code, encoding="utf-8")
        bad = [i + 1 for i, l in enumerate(code.splitlines()) if len(l) > 100]
        print(f"Wrote {args.emit_lean} ({len(code.splitlines())} lines, {len(bad)} lines > 100 chars)")

    if args.planted_gap:
        # Test dropping each used tile: must either fail OR be covered by another overlapping tile
        broken = 0
        redundant = 0
        for drop in used:
            sub = [t for t in tiles if t != drop]
            try:
                build_kd_cover(sub, a, b, c, d)
                redundant += 1
            except ValueError:
                broken += 1
        print(
            f"PLANTED-GAP CONTROL `{args.slab}`: {broken}/{len(used)} single-tile removals broke cover "
            f"({redundant} had overlapping backup tiles)."
        )
        if broken == 0:
            print("FAIL: planted-gap control detected 0 breaking removals!", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
