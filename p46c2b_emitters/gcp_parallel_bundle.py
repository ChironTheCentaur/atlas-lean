#!/usr/bin/env python3
"""
Portable multi-core pure-kernel Lean 4 certificate emitter for P46-C2b-7 (3D Ising Island).

Zero external dependencies (Python 3.10+ stdlib only). Designed to scale linearly across
44-64+ vCPU GCP VMs via ProcessPoolExecutor while emitting groups with ZERO overlap
against staging/p46c2b-emitted-batch{1,2a,2b,3a,3b} or the 2-core LeftTopS* worker.

Usage:
  python3 gcp_parallel_bundle.py --dry-run
  python3 gcp_parallel_bundle.py --group botb --workers $(nproc) --out-dir /path/to/Criticality
  python3 gcp_parallel_bundle.py --group all  --workers $(nproc) --out-dir /path/to/Criticality
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
from fractions import Fraction
import json
import os
from pathlib import Path
import pickle
import re
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

PKG_PREFIX = "PhyslibExt.CondensedMatter.IsingModel.Criticality."
FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*axiom\b", re.M)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("maxHeartbeats", re.compile(r"\bmaxHeartbeats\b")),
    ("maxRecDepth", re.compile(r"\bmaxRecDepth\b")),
]


@dataclass(frozen=True)
class BoxSpec:
    group: str
    mod_prefix: str
    name_prefix: str
    json_name: str
    s_lo: Fraction
    s_hi: Fraction
    e_lo: Fraction
    e_hi: Fraction
    n_s: int
    n_e: int
    eq_pkl: str
    scale_prefix: str
    tbl_prefix: str
    eq_mod: str
    p0: int
    pole_sig: bool = True
    max_odd_weight: int = 2000
    max_even_weight: int = 650


# Non-overlapping GCP manifest (9 ready Phase B mixed boxes, 203 initial tiles).
# ZERO overlap with batch1, batch2a, batch2b, batch3a, batch3b, or LeftTopS* single strips.
MANIFEST: list[BoxSpec] = [
    # Group `botb`: closes [0.5170, 0.5184] x [1.2000, 1.3750] (87.5% of remaining Bottom Slab)
    BoxSpec(
        group="botb",
        mod_prefix="Bootstrap3DBotB3A",
        name_prefix="b3a",
        json_name="bot_b3_a_L11.json",
        s_lo=Fraction(5170, 10000),
        s_hi=Fraction(5184, 10000),
        e_lo=Fraction(12000, 10000),
        e_hi=Fraction(12600, 10000),
        n_s=1,
        n_e=10,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    BoxSpec(
        group="botb",
        mod_prefix="Bootstrap3DBotB3B",
        name_prefix="b3b",
        json_name="bot_b3_b_L11.json",
        s_lo=Fraction(5170, 10000),
        s_hi=Fraction(5184, 10000),
        e_lo=Fraction(12600, 10000),
        e_hi=Fraction(13200, 10000),
        n_s=1,
        n_e=10,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    BoxSpec(
        group="botb",
        mod_prefix="Bootstrap3DBotB4",
        name_prefix="b4",
        json_name="bot_b4_L11.json",
        s_lo=Fraction(5170, 10000),
        s_hi=Fraction(5184, 10000),
        e_lo=Fraction(13200, 10000),
        e_hi=Fraction(13750, 10000),
        n_s=1,
        n_e=11,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    # Group `m5`: closes 100% of LeftM5 = [0.5090, 0.5120] x [1.1500, 1.3300]
    BoxSpec(
        group="m5",
        mod_prefix="Bootstrap3DLeftM5A",
        name_prefix="m5a",
        json_name="left_m5_a_L9.json",
        s_lo=Fraction(5090, 10000),
        s_hi=Fraction(5120, 10000),
        e_lo=Fraction(11500, 10000),
        e_hi=Fraction(12400, 10000),
        n_s=2,
        n_e=9,
        eq_pkl="eq9_s25.pkl",
        scale_prefix="s25",
        tbl_prefix="e9s25",
        eq_mod="Bootstrap3DEqTableL9S25",
        p0=40,
        pole_sig=True,
    ),
    BoxSpec(
        group="m5",
        mod_prefix="Bootstrap3DLeftM5B",
        name_prefix="m5b",
        json_name="left_m5_b_L11.json",
        s_lo=Fraction(5090, 10000),
        s_hi=Fraction(5120, 10000),
        e_lo=Fraction(12400, 10000),
        e_hi=Fraction(13300, 10000),
        n_s=2,
        n_e=18,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    # Group `m7`: closes [0.5120, 0.5150] x [1.2000, 1.3350]
    BoxSpec(
        group="m7",
        mod_prefix="Bootstrap3DLeftM7A",
        name_prefix="m7a",
        json_name="left_m7_a_L11.json",
        s_lo=Fraction(5120, 10000),
        s_hi=Fraction(5150, 10000),
        e_lo=Fraction(12000, 10000),
        e_hi=Fraction(12900, 10000),
        n_s=2,
        n_e=18,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    BoxSpec(
        group="m7",
        mod_prefix="Bootstrap3DLeftM7Ba",
        name_prefix="m7ba",
        json_name="left_m7_b_a_L11.json",
        s_lo=Fraction(5120, 10000),
        s_hi=Fraction(5150, 10000),
        e_lo=Fraction(12900, 10000),
        e_hi=Fraction(13350, 10000),
        n_s=2,
        n_e=9,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    # Group `m8`: closes 100% of LeftM8 = [0.5150, 0.5170] x [1.2000, 1.3600]
    BoxSpec(
        group="m8",
        mod_prefix="Bootstrap3DLeftM8A",
        name_prefix="m8a",
        json_name="left_m8_a_L11.json",
        s_lo=Fraction(5150, 10000),
        s_hi=Fraction(5170, 10000),
        e_lo=Fraction(12000, 10000),
        e_hi=Fraction(12800, 10000),
        n_s=2,
        n_e=16,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    BoxSpec(
        group="m8",
        mod_prefix="Bootstrap3DLeftM8B",
        name_prefix="m8b",
        json_name="left_m8_b_L11.json",
        s_lo=Fraction(5150, 10000),
        s_hi=Fraction(5170, 10000),
        e_lo=Fraction(12800, 10000),
        e_hi=Fraction(13600, 10000),
        n_s=2,
        n_e=16,
        eq_pkl="eq11_s35.pkl",
        scale_prefix="s35",
        tbl_prefix="e11s35",
        eq_mod="Bootstrap3DEqTableL11S35",
        p0=48,
        pole_sig=True,
    ),
    # Group `m4`: closes 100% of LeftM4 = [0.5060, 0.5090] x [1.1500, 1.2700] at L=9 s25
    # (verified 0.001x0.0075 on [1.150,1.255] and 0.0005x0.0075 on [1.255,1.270])
    BoxSpec(
        group="m4",
        mod_prefix="Bootstrap3DLeftM4Lo",
        name_prefix="m4lo",
        json_name="left_m4_L9.json",
        s_lo=Fraction(5060, 10000),
        s_hi=Fraction(5090, 10000),
        e_lo=Fraction(11500, 10000),
        e_hi=Fraction(12550, 10000),
        n_s=3,
        n_e=14,
        eq_pkl="eq9_s25.pkl",
        scale_prefix="s25",
        tbl_prefix="e9s25",
        eq_mod="Bootstrap3DEqTableL9S25",
        p0=40,
        pole_sig=False,
    ),
    BoxSpec(
        group="m4",
        mod_prefix="Bootstrap3DLeftM4Hi",
        name_prefix="m4hi",
        json_name="left_m4_L9.json",
        s_lo=Fraction(5060, 10000),
        s_hi=Fraction(5090, 10000),
        e_lo=Fraction(12550, 10000),
        e_hi=Fraction(12700, 10000),
        n_s=6,
        n_e=2,
        eq_pkl="eq9_s25.pkl",
        scale_prefix="s25",
        tbl_prefix="e9s25",
        eq_mod="Bootstrap3DEqTableL9S25",
        p0=40,
        pole_sig=False,
    ),
]

GROUP_ORDER = ["botb", "m4", "m5", "m7", "m8"]
ALL_VALID_GROUPS = GROUP_ORDER + ["wave1c"]

# Final 4 uncovered Wave 1C regions (6 clean sub-boxes), resolved dynamically from
# phase_b_dir depending on whether L=11 or L=15 passed the upfront SDPB margin gate.
WAVE1C_TEMPLATES: list[tuple[str, str, str, Fraction, Fraction, Fraction, Fraction, int, int]] = [
    ("Bootstrap3DLeftM7Bb", "m7bb", "left_m7_b_b", Fraction(5120, 10000), Fraction(5150, 10000),
     Fraction(13350, 10000), Fraction(13800, 10000), 2, 12),
    ("Bootstrap3DBotB5A", "b5a", "bot_b5_a", Fraction(5170, 10000), Fraction(5184, 10000),
     Fraction(13750, 10000), Fraction(13840, 10000), 2, 6),
    ("Bootstrap3DBotB5B", "b5b", "bot_b5_b", Fraction(5170, 10000), Fraction(5184, 10000),
     Fraction(13840, 10000), Fraction(13920, 10000), 2, 6),
    ("Bootstrap3DBotB6", "b6", "bot_b6", Fraction(5170, 10000), Fraction(5184, 10000),
     Fraction(13920, 10000), Fraction(14000, 10000), 2, 8),
    ("Bootstrap3DLeftM9A", "m9a", "left_m9_a", Fraction(5150, 10000), Fraction(5170, 10000),
     Fraction(13600, 10000), Fraction(13850, 10000), 2, 10),
    ("Bootstrap3DLeftM9B", "m9b", "left_m9_b", Fraction(5150, 10000), Fraction(5170, 10000),
     Fraction(13850, 10000), Fraction(14100, 10000), 2, 10),
]


# L=15 certs need tiles about 4x narrower per side than L=11 ones: the odd-channel Taylor remainders
# in the iso check are 300-900x larger at L=15 on the same tile and scale as width^3 (measured on
# left_m7_b_b_hi_b_a L=11 vs L=15, 2026-12-10). With the L=11 grid, 0 of 29 L=15 tiles emitted.
GRID_MULT_BY_L = {15: 4}


def iso_candidates_for(L: int, depth: int, max_depth: int):
    """Iso sub-grids tried before giving up on a tile at this depth (None = the full default list)."""
    if depth >= max_depth:
        return None
    base = [(1, 1), (1, 2), (2, 2), (1, 4), (2, 4)]
    # At L=15 the head-ODE remainder dominates until the iso grid is ~(4,8); trying it costs seconds.
    return base + [(4, 8)] if L >= 15 else base


def cert_p0(rec: dict) -> int:
    """The cone spin cutoff the cert was solved with; the emitter's cone check must use the same one."""
    return int(rec.get("cone_p0", 48))


def resolve_wave1c_specs(phase_b_dir: Path) -> list[BoxSpec]:
    """Build BoxSpecs for whichever Wave 1C JSONs (L=15 preferred over L=11 if both exist) are present."""
    specs: list[BoxSpec] = []
    for mod_prefix, name_prefix, tag, s_lo, s_hi, e_lo, e_hi, n_s, n_e in WAVE1C_TEMPLATES:
        for L, eq_pkl, eq_mod in [
            (15, "eq15_s35.pkl", "Bootstrap3DEqTableL15"),
            (11, "eq11_s35.pkl", "Bootstrap3DEqTableL11S35"),
        ]:
            jname = f"{tag}_L{L}.json"
            if (phase_b_dir / jname).is_file():
                with open(phase_b_dir / jname, "r", encoding="utf-8") as fh:
                    p0 = cert_p0(json.load(fh))
                mult = GRID_MULT_BY_L.get(L, 1)
                specs.append(
                    BoxSpec(
                        group="wave1c",
                        mod_prefix=mod_prefix,
                        name_prefix=name_prefix,
                        json_name=jname,
                        s_lo=s_lo,
                        s_hi=s_hi,
                        e_lo=e_lo,
                        e_hi=e_hi,
                        n_s=n_s * mult,
                        n_e=n_e * mult,
                        eq_pkl=eq_pkl,
                        scale_prefix="s35",
                        tbl_prefix=("eqL15" if L == 15 else f"e{L}s35"),  # Bootstrap3DEqTableL15 defines eqL15_*
                        eq_mod=eq_mod,
                        p0=p0,
                        pole_sig=True,
                    )
                )
                break
    return specs

# Per-worker caches (populated inside worker processes)
_EQ_CACHE: dict[str, dict] = {}
_JSON_CACHE: dict[str, dict] = {}


def _fmt_frac(x: Fraction) -> str:
    s = f"{float(x):.6f}".rstrip("0").rstrip(".")
    return s if s else "0"


def _rect_desc(s0: Fraction, s1: Fraction, e0: Fraction, e1: Fraction) -> str:
    return f"[{_fmt_frac(s0)},{_fmt_frac(s1)}]x[{_fmt_frac(e0)},{_fmt_frac(e1)}]"


def _is_complete_lean(path: Path) -> bool:
    if not path.is_file() or path.stat().st_size < 100:
        return False
    try:
        tail = path.read_text(encoding="utf-8")[-80:]
    except OSError:
        return False
    return "end StatMech" in tail


def _collect_existing_mods(out_dir: Path, mod_base: str, rem_depth: int = 3) -> list[str]:
    """Return existing emitted module names for `mod_base` (exact or recursively bisected)."""
    direct = out_dir / f"{mod_base}.lean"
    if _is_complete_lean(direct):
        mods = [p.stem for p in sorted(out_dir.glob(f"{mod_base}*.lean"))
                if p.stem == mod_base or re.fullmatch(
                    rf"{re.escape(mod_base)}(Core|Cone\d*|Iso\d*|Even\d*|Odd\d*)", p.stem
                )]
        return mods
    if rem_depth <= 0:
        return []
    child_a = _collect_existing_mods(out_dir, f"{mod_base}a", rem_depth - 1)
    if not child_a:
        return []
    child_b = _collect_existing_mods(out_dir, f"{mod_base}b", rem_depth - 1)
    if child_b:
        return child_a + child_b
    return []


def _cleanup_partial(out_dir: Path, mod_base: str) -> None:
    pat = re.compile(rf"^{re.escape(mod_base)}(Core|Cone\d*|Iso\d*|Even\d*|Odd\d*)?$")
    for p in out_dir.glob(f"{mod_base}*.lean"):
        if pat.match(p.stem):
            try:
                p.unlink()
            except OSError:
                pass


def _solve_and_emit_recursive(
    spec: BoxSpec,
    mod_base: str,
    name: str,
    s0: Fraction,
    s1: Fraction,
    e0: Fraction,
    e1: Fraction,
    depth: int,
    max_depth: int,
    out_dir: Path,
    plans_dir: Path,
    phase_b_dir: Path,
) -> tuple[list[str], int]:
    """Solve and emit a tile; bisect recursively on Taylor-model failure.

    Returns (emitted_module_names, num_leaf_tiles).
    """
    existing = _collect_existing_mods(out_dir, mod_base, max_depth - depth)
    if existing:
        leaf_count = sum(
            1 for m in existing
            if not re.search(r"(Core|Cone\d*|Iso\d*|Even\d*|Odd\d*)$", m)
        )
        return existing, max(1, leaf_count)

    os.environ["ATLAS_OUT_DIR"] = str(out_dir)
    import emit_bi_q2_lean as E
    import emit_fast_cert as F
    import emit_split_modules as S

    S.OUT_DIR = out_dir

    eq_key = str(plans_dir / spec.eq_pkl)
    if eq_key not in _EQ_CACHE:
        with open(eq_key, "rb") as fh:
            _EQ_CACHE[eq_key] = pickle.load(fh)
    eq_data = _EQ_CACHE[eq_key]

    j_key = str(phase_b_dir / spec.json_name)
    if j_key not in _JSON_CACHE:
        with open(j_key, "r", encoding="utf-8") as fh:
            _JSON_CACHE[j_key] = json.load(fh)
    rec = _JSON_CACHE[j_key]

    iso_cands = iso_candidates_for(int(eq_data["L"]), depth, max_depth)
    last_err: Exception | None = None
    plan = None
    pole_tries = [spec.pole_sig, not spec.pole_sig]
    for ps in pole_tries:
        try:
            plan = E.solve_mixed_rect(
                rec,
                eq_data,
                s0,
                s1,
                e0,
                e1,
                poleSig=ps,
                p0_override=spec.p0,
                iso_candidates=iso_cands,
            )
            break
        except RuntimeError as exc:
            last_err = exc
            if "iso" not in str(exc).lower():
                break

    if plan is not None:
        fplan = F.annotate_mixed_plan(plan, eq_data)
        mods = S.emit_mixed_split(
            fplan,
            mod_base=mod_base,
            name=name,
            rect_desc=_rect_desc(s0, s1, e0, e1),
            scale_prefix=spec.scale_prefix,
            tbl_prefix=spec.tbl_prefix,
            max_odd_weight=spec.max_odd_weight,
            max_even_weight=spec.max_even_weight,
            eq_mod=spec.eq_mod,
        )
        return mods, 1

    if depth >= max_depth:
        raise RuntimeError(
            f"Tile {mod_base} {_rect_desc(s0, s1, e0, e1)} failed at depth {depth}: {last_err}"
        )

    _cleanup_partial(out_dir, mod_base)
    ds = s1 - s0
    de = e1 - e0
    if de >= 2 * ds:
        e_mid = (e0 + e1) / 2
        boxes = [(s0, s1, e0, e_mid, "a"), (s0, s1, e_mid, e1, "b")]
    else:
        s_mid = (s0 + s1) / 2
        boxes = [(s0, s_mid, e0, e1, "a"), (s_mid, s1, e0, e1, "b")]

    all_mods: list[str] = []
    all_leaves = 0
    for cs0, cs1, ce0, ce1, suf in boxes:
        c_mods, c_leaves = _solve_and_emit_recursive(
            spec,
            f"{mod_base}{suf}",
            f"{name}{suf}",
            cs0,
            cs1,
            ce0,
            ce1,
            depth + 1,
            max_depth,
            out_dir,
            plans_dir,
            phase_b_dir,
        )
        all_mods.extend(c_mods)
        all_leaves += c_leaves
    return all_mods, all_leaves


def _worker_task(args: tuple) -> dict:
    (
        spec,
        tile_idx,
        s0,
        s1,
        e0,
        e1,
        max_depth,
        out_dir_s,
        plans_dir_s,
        phase_b_dir_s,
    ) = args
    mod_base = f"{spec.mod_prefix}{tile_idx:02d}"
    name = f"{spec.name_prefix}_{tile_idx:02d}"
    t0 = time.time()
    try:
        mods, leaves = _solve_and_emit_recursive(
            spec,
            mod_base,
            name,
            s0,
            s1,
            e0,
            e1,
            depth=0,
            max_depth=max_depth,
            out_dir=Path(out_dir_s),
            plans_dir=Path(plans_dir_s),
            phase_b_dir=Path(phase_b_dir_s),
        )
        return {
            "ok": True,
            "group": spec.group,
            "mod_base": mod_base,
            "rect": _rect_desc(s0, s1, e0, e1),
            "mods": mods,
            "leaves": leaves,
            "elapsed": time.time() - t0,
        }
    except Exception as exc:
        return {
            "ok": False,
            "group": spec.group,
            "mod_base": mod_base,
            "rect": _rect_desc(s0, s1, e0, e1),
            "error": f"{exc}\n{traceback.format_exc()}",
            "elapsed": time.time() - t0,
        }


def build_tile_jobs(specs: list[BoxSpec]) -> list[tuple[BoxSpec, int, Fraction, Fraction, Fraction, Fraction]]:
    jobs = []
    for spec in specs:
        ds = (spec.s_hi - spec.s_lo) / spec.n_s
        de = (spec.e_hi - spec.e_lo) / spec.n_e
        idx = 0
        for i in range(spec.n_s):
            s0 = spec.s_lo + i * ds
            s1 = spec.s_lo + (i + 1) * ds
            for j in range(spec.n_e):
                e0 = spec.e_lo + j * de
                e1 = spec.e_lo + (j + 1) * de
                jobs.append((spec, idx, s0, s1, e0, e1))
                idx += 1
    return jobs


def audit_modules(out_dir: Path, mod_names: list[str]) -> list[str]:
    """Verify <=100 chars, Meta copyright header, zero forbidden tokens, and present imports."""
    errors: list[str] = []
    import_re = re.compile(rf"^\s*(?:public\s+)?import\s+{re.escape(PKG_PREFIX)}(\w+)", re.M)
    for mod in sorted(set(mod_names)):
        p = out_dir / f"{mod}.lean"
        if not p.is_file():
            errors.append(f"MISSING: {p.name}")
            continue
        text = p.read_text(encoding="utf-8")
        if "Copyright (c) Meta Platforms, Inc. and affiliates." not in text[:300]:
            errors.append(f"COPYRIGHT: {p.name}")
        for ln, line in enumerate(text.splitlines(), 1):
            if len(line) > 100:
                errors.append(f"LINE>100: {p.name}:{ln} ({len(line)} chars)")
                break
        for label, pat in FORBIDDEN_PATTERNS:
            if pat.search(text):
                errors.append(f"FORBIDDEN({label}): {p.name}")
        for imp in import_re.findall(text):
            if not (out_dir / f"{imp}.lean").is_file():
                errors.append(f"MISSING_IMPORT: {p.name} -> {imp}.lean")
    return errors


def resolve_groups(group_arg: str) -> list[str]:
    if group_arg == "all":
        return list(GROUP_ORDER)
    groups = [g.strip() for g in group_arg.split(",") if g.strip()]
    bad = [g for g in groups if g not in ALL_VALID_GROUPS]
    if bad:
        raise SystemExit(f"Unknown group(s): {bad}. Valid: {ALL_VALID_GROUPS + ['all']}")
    return groups


def default_phase_b_dir() -> Path:
    env = os.environ.get("ATLAS_PHASE_B_DIR")
    if env:
        return Path(env)
    for cand in [
        HERE / "phase_b",
        HERE.parent / "p46c1_results" / "phase_b",
        Path.cwd() / "p46c1_results" / "phase_b",
    ]:
        if cand.is_dir():
            return cand
    return HERE / "phase_b"


def default_out_dir() -> Path:
    env = os.environ.get("ATLAS_OUT_DIR")
    if env:
        return Path(env)
    cand = Path.cwd() / "PhyslibExt" / "CondensedMatter" / "IsingModel" / "Criticality"
    if cand.is_dir():
        return cand
    return Path("/home/antigravity/ci-worktree/PhyslibExt/CondensedMatter/IsingModel/Criticality")


def main() -> int:
    ap = argparse.ArgumentParser(description="Multi-core P46-C2b-7 mixed-box Lean emitter for GCP")
    ap.add_argument("--group", default="all", help="Comma-separated groups from {botb,m4,m5,m7,m8,wave1c,all}")
    ap.add_argument("--workers", type=int, default=max(1, os.cpu_count() or 1), help="Worker processes")
    ap.add_argument("--out-dir", type=Path, default=default_out_dir(), help="Criticality/*.lean output dir")
    ap.add_argument("--plans-dir", type=Path, default=HERE / "plans", help="Directory containing eq*.pkl")
    ap.add_argument("--phase-b-dir", type=Path, default=default_phase_b_dir(), help="Directory containing Phase B *.json")
    ap.add_argument("--manifest-dir", type=Path, default=None, help="Where to write gcp_manifest_<group>.json")
    ap.add_argument("--max-bisect-depth", type=int, default=3, help="Recursive bisection depth on failure")
    ap.add_argument("--dry-run", action="store_true", help="Validate imports, pickles, and JSONs without emitting")
    ap.add_argument("--list-groups", action="store_true", help="Print group manifest and exit")
    args = ap.parse_args()

    groups = resolve_groups(args.group)
    all_specs = list(MANIFEST) + (resolve_wave1c_specs(args.phase_b_dir) if "wave1c" in groups else [])
    specs = [s for s in all_specs if s.group in groups]
    if "wave1c" in groups and not any(s.group == "wave1c" for s in specs):
        raise SystemExit(
            f"ERROR: --group wave1c requested but no Wave 1C JSONs found in {args.phase_b_dir}. "
            "Run wave1c_sdpb_dispatch.sh first."
        )
    jobs = build_tile_jobs(specs)

    if args.list_groups:
        for g in groups:
            gspecs = [s for s in specs if s.group == g]
            nt = sum(s.n_s * s.n_e for s in gspecs)
            print(f"[{g}] {len(gspecs)} boxes, {nt} initial tiles:")
            for s in gspecs:
                print(
                    f"  {s.mod_prefix:20s} {s.json_name:22s} "
                    f"{_rect_desc(s.s_lo, s.s_hi, s.e_lo, s.e_hi):32s} "
                    f"{s.n_s}x{s.n_e}={s.n_s*s.n_e:2d} ({s.eq_mod}, p0={s.p0})"
                )
        return 0

    print(
        f"GCP Parallel Bundle | groups={groups} | boxes={len(specs)} | "
        f"initial_tiles={len(jobs)} | workers={args.workers}",
        flush=True,
    )
    print(f"  out_dir     = {args.out_dir}", flush=True)
    print(f"  plans_dir   = {args.plans_dir}", flush=True)
    print(f"  phase_b_dir = {args.phase_b_dir}", flush=True)

    # Validate portable imports, eq pickles, and Phase B JSONs upfront
    os.environ["ATLAS_OUT_DIR"] = str(args.out_dir)
    import emit_bi_q2_lean as E  # noqa: F401
    import emit_fast_cert as F  # noqa: F401
    import emit_split_modules as S

    S.OUT_DIR = args.out_dir

    needed_pkls = sorted({s.eq_pkl for s in specs})
    for pkl in needed_pkls:
        pp = args.plans_dir / pkl
        if not pp.is_file():
            raise SystemExit(f"ERROR: missing eq table pickle: {pp}")
        with open(pp, "rb") as fh:
            d = pickle.load(fh)
        print(f"  [OK] loaded {pkl} (L={d['L']}, S_bits={d['S'].bit_length()-1})", flush=True)

    for s in specs:
        jp = args.phase_b_dir / s.json_name
        if not jp.is_file():
            raise SystemExit(f"ERROR: missing Phase B JSON: {jp}")
        rec = json.load(open(jp, "r", encoding="utf-8"))
        assert int(rec["lambda"]) in (9, 11, 15), f"Unexpected lambda in {jp}"
        if s.group == "wave1c" and s.p0 != cert_p0(rec):
            raise SystemExit(
                f"ERROR: {s.json_name} was solved with cone_p0={cert_p0(rec)} but the spec uses p0={s.p0}; "
                "the cone check would fail on every tile."
            )
        print(
            f"  [OK] parsed {s.json_name:22s} L={rec['lambda']} "
            f"cone_p0={rec.get('cone_p0')} -> {s.n_s}x{s.n_e} tiles",
            flush=True,
        )

    if args.dry_run:
        print(f"DRY RUN GREEN: all {len(specs)} boxes ({len(jobs)} initial tiles) validated!", flush=True)
        return 0

    args.out_dir.mkdir(parents=True, exist_ok=True)
    manifest_dir = args.manifest_dir or args.out_dir.parent
    manifest_dir.mkdir(parents=True, exist_ok=True)

    overall_fail = 0
    for g in groups:
        g_specs = [s for s in specs if s.group == g]
        g_jobs = build_tile_jobs(g_specs)
        t_g = time.time()
        print(f"\n=== GROUP `{g}`: {len(g_jobs)} initial tiles on {args.workers} workers ===", flush=True)

        work_items = [
            (
                spec,
                idx,
                s0,
                s1,
                e0,
                e1,
                args.max_bisect_depth,
                str(args.out_dir),
                str(args.plans_dir),
                str(args.phase_b_dir),
            )
            for (spec, idx, s0, s1, e0, e1) in g_jobs
        ]

        g_mods: list[str] = []
        g_leaves = 0
        g_failures: list[dict] = []
        done = 0

        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            futs = [pool.submit(_worker_task, item) for item in work_items]
            for fut in as_completed(futs):
                res = fut.result()
                done += 1
                if res["ok"]:
                    g_mods.extend(res["mods"])
                    g_leaves += res["leaves"]
                    print(
                        f"  [{g} {done:3d}/{len(work_items)}] OK {res['mod_base']} "
                        f"{res['rect']} -> {len(res['mods'])} mods ({res['leaves']} leaf) "
                        f"in {res['elapsed']:.1f}s",
                        flush=True,
                    )
                else:
                    g_failures.append(res)
                    print(
                        f"  [{g} {done:3d}/{len(work_items)}] FAIL {res['mod_base']} "
                        f"{res['rect']}: {res['error'].splitlines()[0]}",
                        flush=True,
                    )

        # Preserve deterministic ordering
        g_mods_unique = sorted(set(g_mods))
        audit_errs = audit_modules(args.out_dir, g_mods_unique)
        # Filter missing-import errors for shared EqTables only if running into an empty temp dir
        eq_mods = sorted({s.eq_mod for s in g_specs})

        elapsed_g = time.time() - t_g
        summary = {
            "group": g,
            "elapsed_seconds": round(elapsed_g, 2),
            "initial_tiles": len(work_items),
            "leaf_tiles": g_leaves,
            "modules_count": len(g_mods_unique),
            "eq_tables_required": eq_mods,
            "modules": g_mods_unique,
            "failures": g_failures,
            "audit_errors": audit_errs,
        }
        mpath = manifest_dir / f"gcp_manifest_{g}.json"
        mpath.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

        print(
            f"=== GROUP `{g}` DONE in {elapsed_g:.1f}s: {len(g_mods_unique)} mods "
            f"({g_leaves} leaves), {len(g_failures)} failures, {len(audit_errs)} audit errs -> {mpath} ===",
            flush=True,
        )
        if audit_errs:
            for e in audit_errs[:15]:
                print(f"  AUDIT: {e}", flush=True)
        if g_failures or audit_errs:
            overall_fail += len(g_failures) + len(audit_errs)

    return 1 if overall_fail else 0


if __name__ == "__main__":
    raise SystemExit(main())
