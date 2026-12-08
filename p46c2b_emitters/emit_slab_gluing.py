#!/usr/bin/env python3
"""
Exact rational binary-tree SlabExcluded gluing emitter & planted-gap control harness
for P46-C2b-7 (`Bootstrap3DIslandCapstone`).

Given emitted `*_excluded` theorems in `Criticality/`, this script:
  1. Constructs an exact rational KD-tree covering any target slab `[s_lo, s_hi] x [e_lo, e_hi]`.
  2. Automatically decomposes large trees (> `max_leaves` leaves) into compact `private theorem`
     sub-box lemmas (`<= max_leaves` leaves each) so every theorem stays tiny, fast-compiling,
     `<= 100` chars/line, and well below default `maxHeartbeats` / `maxRecDepth`.
  3. Runs a planted-gap mutation control (`--planted-gap`): drops individual tiles one-by-one and
     asserts the geometric cover fails whenever a non-redundant tile is removed.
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
    s0_raw: tuple[int, int]
    s1_raw: tuple[int, int]
    e0_raw: tuple[int, int]
    e1_raw: tuple[int, int]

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
    a: Fraction
    b: Fraction
    c: Fraction
    d: Fraction
    lo: LeafNode | SplitNode
    hi: LeafNode | SplitNode


@dataclass
class SubRefNode:
    sub_name: str
    a: Fraction
    b: Fraction
    c: Fraction
    d: Fraction


def load_tiles(out_dir: Path) -> list[Tile]:
    tiles: list[Tile] = []
    for p in sorted(out_dir.glob("Bootstrap3D*.lean")):
        stem = p.stem
        if any(stem.endswith(suf) for suf in ("Core", "Cone", "Iso", "Even")):
            continue
        if re.search(r"(Core|Cone\d+|Iso\d+|Even\d+|Odd\d+|Sp\d+)$", stem):
            continue
        txt = p.read_text(encoding="utf-8")
        for m in MIXED_RE.finditer(txt):
            thm, sn0, sd0, sn1, sd1, en0, ed0, en1, ed1, L = m.groups()
            tiles.append(
                Tile(
                    mod=stem,
                    thm=thm,
                    L=int(L),
                    s0=Fraction(int(sn0), int(sd0)),
                    s1=Fraction(int(sn1), int(sd1)),
                    e0=Fraction(int(en0), int(ed0)),
                    e1=Fraction(int(en1), int(ed1)),
                    is_single=False,
                    s0_raw=(int(sn0), int(sd0)),
                    s1_raw=(int(sn1), int(sd1)),
                    e0_raw=(int(en0), int(ed0)),
                    e1_raw=(int(en1), int(ed1)),
                )
            )
        for m in SINGLE_RE.finditer(txt):
            thm, sn0, sd0, sn1, sd1, en0, ed0, L = m.groups()
            tiles.append(
                Tile(
                    mod=stem,
                    thm=thm,
                    L=int(L),
                    s0=Fraction(int(sn0), int(sd0)),
                    s1=Fraction(int(sn1), int(sd1)),
                    e0=Fraction(int(en0), int(ed0)),
                    e1=Fraction(10, 1),
                    is_single=True,
                    s0_raw=(int(sn0), int(sd0)),
                    s1_raw=(int(sn1), int(sd1)),
                    e0_raw=(int(en0), int(ed0)),
                    e1_raw=(10, 1),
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

    if xs and (len(xs) >= len(ys) or not ys):
        mid = xs[len(xs) // 2]
        return SplitNode(
            axis="x",
            mid=mid,
            a=a,
            b=b,
            c=c,
            d=d,
            lo=build_kd_cover(rel, a, mid, c, d),
            hi=build_kd_cover(rel, mid, b, c, d),
        )
    mid = ys[len(ys) // 2]
    return SplitNode(
        axis="y",
        mid=mid,
        a=a,
        b=b,
        c=c,
        d=d,
        lo=build_kd_cover(rel, a, b, c, mid),
        hi=build_kd_cover(rel, a, b, mid, d),
    )


def used_tiles(node: LeafNode | SplitNode) -> set[Tile]:
    if isinstance(node, LeafNode):
        return {node.tile}
    return used_tiles(node.lo) | used_tiles(node.hi)


def tree_stats(node: LeafNode | SplitNode | SubRefNode) -> tuple[int, int]:
    """Return (leaf_count, depth)."""
    if isinstance(node, (LeafNode, SubRefNode)):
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


def _q_raw(r: tuple[int, int]) -> str:
    return f"({r[0]} : ℝ) / {r[1]}"


def _bound_lo(h: str, cur_raw: tuple[int, int], target_raw: tuple[int, int]) -> str:
    """Prove `(target_n : ℝ) / target_d ≤ x` from `h : (cur_n : ℝ) / cur_d ≤ x`."""
    if cur_raw == target_raw:
        return h
    return f"((by norm_num : {_q_raw(target_raw)} ≤ {_q_raw(cur_raw)}).trans {h})"


def _bound_hi(h: str, cur_raw: tuple[int, int], target_raw: tuple[int, int]) -> str:
    """Prove `x ≤ (target_n : ℝ) / target_d` from `h : x ≤ (cur_n : ℝ) / cur_d`."""
    if cur_raw == target_raw:
        return h
    return f"({h}.trans (by norm_num : {_q_raw(cur_raw)} ≤ {_q_raw(target_raw)}))"


def _emit_kd_term(
    node: LeafNode | SplitNode | SubRefNode,
    indent: int = 2,
    depth: int = 0,
    raw_bounds: tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]] | None = None,
) -> list[str]:
    sp = " " * indent
    if raw_bounds is None:
        raw_bounds = (
            (node.a.numerator, node.a.denominator),
            (node.b.numerator, node.b.denominator),
            (node.c.numerator, node.c.denominator),
            (node.d.numerator, node.d.denominator),
        )
    ra, rb, rc, rd = raw_bounds
    if isinstance(node, SubRefNode):
        a0 = _bound_lo("hs0", ra, (node.a.numerator, node.a.denominator))
        a1 = _bound_hi("hs1", rb, (node.b.numerator, node.b.denominator))
        a2 = _bound_lo("he0", rc, (node.c.numerator, node.c.denominator))
        a3 = _bound_hi("he1", rd, (node.d.numerator, node.d.denominator))
        lines = [f"{sp}exact {node.sub_name}.{{u, v}}"]
        for arg in (a0, a1, a2, a3, "hM"):
            lines.extend(_wrap_arg(sp + "  ", arg))
        return lines
    if isinstance(node, LeafNode):
        t = node.tile
        a0 = _bound_lo("hs0", ra, t.s0_raw)
        a1 = _bound_hi("hs1", rb, t.s1_raw)
        a2 = _bound_lo("he0", rc, t.e0_raw)
        lines = [f"{sp}exact {t.thm}.{{u, v}}"]
        for arg in (a0, a1, a2):
            lines.extend(_wrap_arg(sp + "  ", arg))
        if not t.is_single:
            a3 = _bound_hi("he1", rd, t.e1_raw)
            lines.extend(_wrap_arg(sp + "  ", a3))
        if t.L == 15:
            lines.append(f"{sp}  hM")
        else:
            lines.append(
                f"{sp}  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)"
            )
        return lines
    mid_s = _q_lean(node.mid)
    rm = (node.mid.numerator, node.mid.denominator)
    if node.axis == "x":
        lines = [f"{sp}rcases le_total ds ({mid_s}) with hs1 | hs0"]
        lines.append(f"{sp}·")
        lines.extend(_emit_kd_term(node.lo, indent + 2, depth + 1, (ra, rm, rc, rd)))
        lines.append(f"{sp}·")
        lines.extend(_emit_kd_term(node.hi, indent + 2, depth + 1, (rm, rb, rc, rd)))
    else:
        lines = [f"{sp}rcases le_total de ({mid_s}) with he1 | he0"]
        lines.append(f"{sp}·")
        lines.extend(_emit_kd_term(node.lo, indent + 2, depth + 1, (ra, rb, rc, rm)))
        lines.append(f"{sp}·")
        lines.extend(_emit_kd_term(node.hi, indent + 2, depth + 1, (ra, rb, rm, rd)))
    return lines


def _wrap_arg(prefix: str, arg: str) -> list[str]:
    line = f"{prefix}{arg}"
    if len(line) <= 100:
        return [line]
    for sep in (" ≤ ", ").trans ", ".trans ("):
        idx = arg.find(sep)
        if idx != -1:
            cut = idx + len(sep)
            p1 = f"{prefix}{arg[:cut].rstrip()}"
            p2 = f"{prefix}  {arg[cut:].lstrip()}"
            if len(p1) <= 100 and len(p2) <= 100:
                return [p1, p2]
    return [line]


def decompose_tree(
    node: LeafNode | SplitNode,
    thm_name: str,
    max_leaves: int,
    subs: list[tuple[str, LeafNode | SplitNode | SubRefNode]],
) -> LeafNode | SplitNode | SubRefNode:
    """Outline subtrees so no single theorem exceeds `max_leaves` leaves (or depth > 8)."""
    leaves, depth = tree_stats(node)
    if isinstance(node, LeafNode) or (leaves <= max_leaves and depth <= 8):
        return node
    lo_red = decompose_tree(node.lo, thm_name, max_leaves, subs)
    hi_red = decompose_tree(node.hi, thm_name, max_leaves, subs)
    cur = SplitNode(
        axis=node.axis, mid=node.mid, a=node.a, b=node.b, c=node.c, d=node.d, lo=lo_red, hi=hi_red
    )
    leaves2, depth2 = tree_stats(cur)
    if leaves2 <= max_leaves and depth2 <= 8:
        return cur
    if not isinstance(lo_red, (LeafNode, SubRefNode)):
        sname = f"{thm_name}_sub{len(subs)}"
        subs.append((sname, lo_red))
        lo_red = SubRefNode(sname, lo_red.a, lo_red.b, lo_red.c, lo_red.d)
    if not isinstance(hi_red, (LeafNode, SubRefNode)):
        sname = f"{thm_name}_sub{len(subs)}"
        subs.append((sname, hi_red))
        hi_red = SubRefNode(sname, hi_red.a, hi_red.b, hi_red.c, hi_red.d)
    return SplitNode(
        axis=node.axis, mid=node.mid, a=node.a, b=node.b, c=node.c, d=node.d, lo=lo_red, hi=hi_red
    )


SLAB_LEAN_BOUNDS = {
    "top": (
        "islandBoxSLo", "5184 / 10000", "islandBoxEHi", "73 / 50",
        [("islandBoxSLo", "hs0"), ("islandBoxEHi", "he0")],
        ((517, 1000), (5184, 10000), (57, 40), (73, 50)),
    ),
    "bottom": (
        "islandBoxSLo", "5184 / 10000", "1 / 2", "islandBoxELo",
        [("islandBoxSLo", "hs0"), ("islandBoxELo", "he1")],
        ((517, 1000), (5184, 10000), (1, 2), (7, 5)),
    ),
    "left": (
        "1 / 2", "islandBoxSLo", "1 / 2", "73 / 50",
        [("islandBoxSLo", "hs1")],
        ((1, 2), (517, 1000), (1, 2), (73, 50)),
    ),
    "base": (
        "1 / 2", "5184 / 10000", "1 / 2", "9 / 10",
        [],
        ((1, 2), (5184, 10000), (1, 2), (9, 10)),
    ),
}


def emit_slab_lean(
    slab_name: str,
    thm_name: str,
    tree: LeafNode | SplitNode,
    a: Fraction,
    b: Fraction,
    c: Fraction,
    d: Fraction,
    max_leaves: int = 24,
) -> str:
    used = sorted(used_tiles(tree), key=lambda t: t.mod)
    mods = sorted({t.mod for t in used})
    subs: list[tuple[str, LeafNode | SplitNode | SubRefNode]] = []
    root = decompose_tree(tree, thm_name, max_leaves, subs)
    sa, sb, sc, sd, unfolds, raw_root = SLAB_LEAN_BOUNDS[slab_name]

    out = [
        COPYRIGHT,
        f"public import {PKG}.Bootstrap3DMixedIslandPDEBridge\n",
        f"public import {PKG}.Bootstrap3DFastDiagODECert\n",
    ]
    for m in mods:
        out.append(f"public import {PKG}.{m}\n")
    out.append(
        f"\n/-!\n# Exact 2D Rational Cover for `{slab_name}` Slab (`P46-C2b-7`)\n\n"
        f"## 1. Overview\n\n"
        f"Glues `{len(used)}` pure-kernel tile exclusions into `SlabExcluded` on\n"
        f"`[{a}, {b}] × [{c}, {d}]` (`{len(subs)}` helper sub-boxes) for the unconditional\n"
        f"3D Ising island enclosure.\n-/\n\n"
        "@[expose] public section\n\n"
        "namespace StatMech\nnamespace Ising\nnamespace Criticality\nnamespace Bootstrap3D\n\n"
    )

    for sname, snode in subs:
        out.append(
            f"private lemma {sname}.{{u, v}} {{ds de : ℝ}}\n"
            f"    (hs0 : {_q_lean(snode.a)} ≤ ds) (hs1 : ds ≤ {_q_lean(snode.b)})\n"
            f"    (he0 : {_q_lean(snode.c)} ≤ de) (he1 : de ≤ {_q_lean(snode.d)})\n"
            f"    (hM : isingMixedODE.{{u, v}} 15 (by decide) ds de) : False := by\n"
        )
        out.append("\n".join(_emit_kd_term(snode, indent=2)) + "\n\n")

    unfold_lines = "".join(f"  unfold {name} at {hyp}\n" for name, hyp in unfolds)
    out.append(
        f"/-- Exact 2D rational tile exclusion of the `{slab_name}` slab `[{a}, {b}] × [{c}, {d}]`\n"
        f"for the `Λ = 15` PDE-route 3D Ising island system. -/\n"
        f"theorem {thm_name}.{{u, v}} :\n"
        f"    SlabExcluded (isingIslandSysPDE (isingMixedODE.{{u, v}} 15 (by decide)))\n"
        f"      ({sa}) ({sb}) ({sc}) ({sd}) := by\n"
        "  intro ds de hs0 hs1 he0 he1 hSys\n"
        + unfold_lines
        + "  have hM := hSys.2.2.2\n"
    )
    out.append("\n".join(_emit_kd_term(root, indent=2, raw_bounds=raw_root)) + "\n")
    out.append("\nend Bootstrap3D\nend Criticality\nend Ising\nend StatMech\n")
    return "".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description="KD-tree slab cover & planted-gap harness")
    ap.add_argument("--slab", choices=list(SLABS.keys()), default="top")
    ap.add_argument("--out-dir", type=Path, default=OUT_DIR)
    ap.add_argument("--max-leaves", type=int, default=24)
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
        code = emit_slab_lean(args.slab, thm, tree, a, b, c, d, max_leaves=args.max_leaves)
        args.emit_lean.write_text(code, encoding="utf-8")
        bad = [i + 1 for i, l in enumerate(code.splitlines()) if len(l) > 100]
        print(f"Wrote {args.emit_lean} ({len(code.splitlines())} lines, {len(bad)} lines > 100 chars)")
        if bad:
            print(f"  WARN lines > 100: {bad[:10]}", file=sys.stderr)

    if args.planted_gap:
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
