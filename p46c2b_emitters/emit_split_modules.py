#!/usr/bin/env python3
"""
Modular multi-file Lean 4 emitter for `Bootstrap3DFastKernelCert`.

Splits every mixed certificate into 2+ small modules (each compiling in ~2-4 min):
  - `<Mod>Core.lean`: tables, cone, iso, even continuum, and `theorem {name}_excluded_of_odd`
  - `<Mod>Odd0.lean`, ... (optional for large odd spin counts)
  - `<Mod>.lean`: final odd spins + `theorem {name}_excluded`

Splits every single-correlator strip into small modules (~350-450 boxes per chunk):
  - `<Mod>Core.lean`: m11, cone, id, scalar boxes, and `theorem {name}_excluded_of_spins`
  - `<Mod>Sp0.lean`, ...
  - `<Mod>.lean`: final spin chunk + `theorem {name}_excluded`
"""
import os
import sys
from pathlib import Path

HERE = str(Path(__file__).resolve().parent)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import emit_bi_q2_lean as E
import emit_fast_cert as F

PKG = "PhyslibExt.CondensedMatter.IsingModel.Criticality"
OUT_DIR = Path(
    os.environ.get(
        "ATLAS_OUT_DIR",
        "/home/antigravity/ci-worktree/PhyslibExt/CondensedMatter/IsingModel/Criticality",
    )
)

COPYRIGHT = """/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
"""

NS_OPEN = """
@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

"""

NS_CLOSE = """
end Bootstrap3D
end Criticality
end Ising
end StatMech
"""


def _write_checked(mod: str, text: str) -> Path:
    p = OUT_DIR / f"{mod}.lean"
    p.write_text(text)
    bad = [(i + 1, len(l), l) for i, l in enumerate(text.splitlines()) if len(l) > 100]
    if bad:
        raise RuntimeError(f"{mod}.lean has {len(bad)} lines > 100 chars! First: L{bad[0][0]} ({bad[0][1]}): {bad[0][2]}")
    return p


def _est_odd_weight(boxes) -> int:
    # Rough relative Lean kernel cost per odd box: mode 0/3 ~ 1, mode 1/4 ~ 4, mode 2/5 ~ 12
    w = 0
    for (_, _, _, _, kt, m, _) in boxes:
        if m in (0, 3):
            w += max(1, kt)
        elif m in (1, 4):
            w += 4 * max(2, kt)
        else:
            w += 12 * max(2, kt)
    return w


def _partition_spins(spin_lists, max_weight: int, weight_fn):
    chunks = []
    cur = []
    cw = 0
    for idx, bs in enumerate(spin_lists):
        w = weight_fn(bs)
        if cur and cw + w > max_weight:
            chunks.append(cur)
            cur = [idx]
            cw = w
        else:
            cur.append(idx)
            cw += w
    if cur:
        chunks.append(cur)
    return chunks


def _est_even_weight(boxes) -> int:
    w = 0
    for (_, _, _, _, kt, m) in boxes:
        w += (1 if m == 0 else (3 if m == 1 else 8)) * max(1, kt)
    return w


BOX_CHUNK = 60
BOX_CHUNK_THRESH = 80


def _emit_box_list_def(kw: str, list_name: str, box_type: str, items: list[str]) -> str:
    """Emit `def list_name : List box_type := ...`, chunking into `<=60`-element
    `_c0 ++ _c1 ++ ...` when `len(items) > 80` to stay well below Lean 4 `maxRecDepth`."""
    if len(items) <= BOX_CHUNK_THRESH:
        return (
            f"{kw} {list_name} : List {box_type} :=\n"
            + E.fmt_list_wrapped(items, indent=2) + "\n"
        )
    out = []
    cnames = []
    for ci, off in enumerate(range(0, len(items), BOX_CHUNK)):
        cn = f"{list_name}_c{ci}"
        cnames.append(cn)
        out.append(
            f"{kw} {cn} : List {box_type} :=\n"
            + E.fmt_list_wrapped(items[off:off + BOX_CHUNK], indent=2) + "\n"
        )
    lines = []
    cur = "  " + cnames[0]
    for cn in cnames[1:]:
        if len(cur) + 4 + len(cn) > 96:
            lines.append(cur + " ++")
            cur = "  " + cn
        else:
            cur += " ++ " + cn
    lines.append(cur)
    out.append(f"{kw} {list_name} : List {box_type} :=\n" + "\n".join(lines) + "\n")
    return "".join(out)


def _emit_box_chain_thm(
    vis: str,
    thm_name: str,
    check_prefix: str,
    start_n: int,
    start_d: int,
    list_name: str,
    box_type: str,
    boxes: list,
    b_names: list[str],
    cons_name: str,
    nil_name: str,
) -> str:
    """Emit `thm_name : <check_prefix> <start_n> <start_d> <list_name> = true := ...`.
    For `len(b_names) > 80`, emits `<=60`-box polymorphic `step_k` lemmas + `tail_last`
    so Lean 4 elaboration/kernel recursion depth stays O(60) for arbitrary box counts."""
    if len(b_names) <= BOX_CHUNK_THRESH:
        return (
            f"{vis}theorem {thm_name} :\n"
            f"    {check_prefix} {start_n} {start_d} {list_name} = true :=\n"
            + E._emit_box_chain(cons_name, nil_name, b_names, indent=2) + "\n\n"
        )
    out = []
    n_chunks = (len(b_names) + BOX_CHUNK - 1) // BOX_CHUNK
    cur_n, cur_d = start_n, start_d
    for ci in range(n_chunks):
        off = ci * BOX_CHUNK
        end = min(len(b_names), off + BOX_CHUNK)
        ch_names = b_names[off:end]
        cn = f"{list_name}_c{ci}"
        last_box = boxes[end - 1]
        hi_n, hi_d = last_box[1], last_box[2]
        if ci < n_chunks - 1:
            sn = f"{thm_name}_s{ci}"
            chain = "\n".join(f"  {cons_name} (by decide) (by decide) {bn} <|" for bn in ch_names)
            out.append(
                f"private theorem {sn} {{rest : List {box_type}}}\n"
                f"    (hr : {check_prefix}\n"
                f"      {hi_n} {hi_d} rest = true) :\n"
                f"    {check_prefix}\n"
                f"      {cur_n} {cur_d} ({cn} ++ rest) = true :=\n"
                f"{chain}\n"
                f"  hr\n"
            )
        else:
            tn = f"{thm_name}_last"
            out.append(
                f"private theorem {tn} :\n"
                f"    {check_prefix}\n"
                f"      {cur_n} {cur_d} {cn} = true :=\n"
                + E._emit_box_chain(cons_name, nil_name, ch_names, indent=2) + "\n"
            )
        cur_n, cur_d = hi_n, hi_d
    step_calls = [f"{thm_name}_s{ci}" for ci in range(n_chunks - 1)]
    chain_lines = [f"  {sc} <|" for sc in step_calls] + [f"  {thm_name}_last"]
    out.append(
        f"{vis}theorem {thm_name} :\n"
        f"    {check_prefix}\n"
        f"      {start_n} {start_d} {list_name} = true :=\n"
        + "\n".join(chain_lines) + "\n\n"
    )
    return "".join(out)


def emit_mixed_split(plan: dict, mod_base: str, name: str, rect_desc: str,
                     scale_prefix: str = "s20", tbl_prefix: str = "eqL7",
                     max_odd_weight: int = 2000,
                     max_even_weight: int = 650,
                     eq_mod: str | None = None) -> list[str]:
    """Emit `<mod_base>Core.lean`, optional `<mod_base>Even*.lean`, optional
    `<mod_base>Odd{k}.lean`, and `<mod_base>.lean`.
    Returns list of module names in build order."""
    S_ref = f"{scale_prefix}_scale"
    sq_ref = f"{scale_prefix}_sqrt2I"
    sq_mem = f"{scale_prefix}_sqrt2I_mem"
    rt_ref = f"{scale_prefix}_roots"
    rt_val = f"{scale_prefix}_roots_valid"
    eq_ref = f"{tbl_prefix}_eqTableW"
    eq_enc = f"{tbl_prefix}_eqTableW_encloses"
    rtay_ref = f"{tbl_prefix}_radTaylorW"
    rtay_enc = f"{tbl_prefix}_radTaylor_encloses"
    eq_mod = eq_mod or f"Bootstrap3DEqTableL{plan['L']}"

    L, M = plan["L"], plan["M"]
    sLoN, sHiN, eLoN, eHiN, Dr = plan["sLoN"], plan["sHiN"], plan["eLoN"], plan["eHiN"], plan["Dr"]
    wStart, wEnd, p0N, Dw, Dp = plan["wStart"], plan["wEnd"], plan["p0N"], plan["Dw"], plan["Dp"]
    ws = plan["ws"]
    Keps, Ksig, nS, nE = plan["Keps"], plan["Ksig"], plan["nS"], plan["nE"]
    poleEps, poleSig = plan["poleEps"], plan["poleSig"]
    free_split = bool(plan.get("freeScalarSplit", False))
    use_hp = (poleEps or poleSig) and not free_split
    pE_s = "true" if poleEps else "false"
    pS_s = "true" if poleSig else "false"

    total_ev_w = sum(_est_even_weight(bs) for bs in plan["even_fast_spins"])
    split_even = total_ev_w > min(350, max_even_weight)
    n_ws = len(ws) - 1
    split_cone = (n_ws >= 6) or (n_ws >= 4 and p0N >= 28)
    split_iso = free_split or (nS * nE >= 6) or (nS * nE * p0N >= 64)
    ev_priv = not split_even
    ev_kw = "private def" if ev_priv else "def"
    mat_priv = not (split_even or split_cone or split_iso)
    half_kw = "def" if (split_even or split_cone) else "private def"
    ws_kw = "def" if split_cone else "private def"
    iso_kw = "def" if split_iso else "private def"

    # ---- PART 1: Core module (defs + tables [+ cone/iso/even if small]) ----
    core_mod = f"{mod_base}Core"
    core_desc = f"Core definitions and table/matrix checks for `{name}` (`Λ = {L}`).\n"
    if free_split:
        cert_import = f"public import {PKG}.Bootstrap3DFreeScalarSplitCert\n"
    elif poleSig:
        cert_import = f"public import {PKG}.Bootstrap3DHalfPoleSchurCert\n"
    else:
        cert_import = f"public import {PKG}.Bootstrap3DFastKernelCert\n"
    out = [
        COPYRIGHT,
        f"public import {PKG}.{eq_mod}\n",
        cert_import,
        f"\n/-!\n# Mixed Core Certificate for `{rect_desc}` (`P46-C2b-7`)\n\n"
        + core_desc + "-/\n",
        NS_OPEN,
    ]

    for c in range(5):
        out.append(
            f"private def {name}_a{c} : List ℤ :=\n"
            + E.fmt_list_wrapped([str(x) for x in plan["alpha_int"][c]], indent=2) + "\n"
        )
    out.append(
        f"private def {name}_alpha : Fin 5 → List ℤ\n"
        f"  | ⟨0, _⟩ => {name}_a0\n"
        f"  | ⟨1, _⟩ => {name}_a1\n"
        f"  | ⟨2, _⟩ => {name}_a2\n"
        f"  | ⟨3, _⟩ => {name}_a3\n"
        f"  | ⟨4, _⟩ => {name}_a4\n"
    )
    out.append(f"private def {name}_rtayC3 : List WPolyC3 := {rtay_ref}.map WPolyC3.const\n")
    out.append(E._emit_table_c3(f"{name}_pmT", plan["pmTC3"], L, row0_expr=f"{name}_rtayC3"))
    strip_entries = []
    for m in range(L + 1):
        en = f"{name}_st_{m}"
        out.append(E.fmt_wpoly_c3_def(en, plan["stripC3"][m], priv=True))
        strip_entries.append(en)
    out.append(
        f"private def {name}_stripC3 : List WPolyC3 :=\n"
        + E.fmt_list_wrapped(strip_entries, indent=2) + "\n"
    )
    out.append(E._emit_table_c3(f"{name}_ddT", plan["ddTC3"], L, row0_expr=f"{name}_stripC3"))
    out.append(E._emit_table_c3(f"{name}_rpT", plan["rpTC3"], L, row0_expr=None))

    out.append(E.fmt_wpoly_c3_def(f"{name}_m11", plan["m11C3"], priv=mat_priv))
    out.append(E.fmt_wpoly_c3_def(f"{name}_m12", plan["m12C3"], priv=mat_priv))
    out.append(E.fmt_wpoly_c3_def(f"{name}_m22", plan["m22C3"], priv=mat_priv))
    # Public odd tables & collapsed odd tables (needed by Odd modules!)
    out.append(E.fmt_wpoly_q2_def(f"{name}_pPos", plan["pPosQ2"], priv=False))
    out.append(E.fmt_wpoly_q2_def(f"{name}_pNeg", plan["pNegQ2"], priv=False))

    out.append(E.fmt_wpoly_def(f"{name}_m11Col", plan["m11Col"], priv=ev_priv))
    out.append(E.fmt_wpoly_def(f"{name}_m12Col", plan["m12Col"], priv=ev_priv))
    out.append(E.fmt_wpoly_def(f"{name}_m22Col", plan["m22Col"], priv=ev_priv))
    out.append(E.fmt_wpoly_def(f"{name}_pPosCol", plan["pPosCol"], priv=False))
    out.append(E.fmt_wpoly_def(f"{name}_pNegCol", plan["pNegCol"], priv=False))

    out.append(
        f"{ws_kw} {name}_ws : List ℤ :=\n"
        + E.fmt_list_wrapped([str(x) for x in ws], indent=2) + "\n"
    )
    out.append(
        f"private def {name}_δ0I : SInterval :=\n"
        f"  SInterval.ofRat {S_ref} ({eLoN} + {eHiN} - ({sLoN} + {sHiN})) (2 * {Dr})\n"
        f"private def {name}_hδI : SInterval :=\n"
        f"  SInterval.ofRat {S_ref} ({eHiN} - {eLoN} + ({sHiN} - {sLoN})) (2 * {Dr})\n"
        f"{half_kw} {name}_hsI : SInterval := rectHalfI {S_ref} {sLoN} {sHiN} {Dr}\n"
        f"{half_kw} {name}_hσI : SInterval :=\n"
        f"  SInterval.ofRat {S_ref} ({sHiN} - {sLoN} + ({eHiN} - {eLoN})) (4 * {Dr})\n"
        f"{half_kw} {name}_heI : SInterval := rectHalfI {S_ref} {eLoN} {eHiN} {Dr}\n"
    )

    ev_defs = []
    for idx, boxes in enumerate(plan["even_fast_spins"]):
        ell = 2 * idx
        sn = f"{name}_ev{ell}_boxes"
        out.append(_emit_box_list_def(
            ev_kw, sn, "EvenFastBox",
            [f"⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩" for (a, b, d, k, kt, m) in boxes],
        ))
        ev_defs.append(sn)
    out.append(
        f"{ev_kw} {name}_evenSpins : List (List EvenFastBox) :=\n"
        + E.fmt_list_wrapped(ev_defs, indent=2) + "\n"
    )

    # Public odd box lists + oddSpins + odBoxOk (shared across Odd chunks)
    od_defs = []
    for ell, boxes in enumerate(plan["odd_fast_spins"]):
        sn = f"{name}_od{ell}_boxes"
        out.append(_emit_box_list_def(
            "def", sn, "OddFastBox",
            [f"⟨{a}, {b}, {d}, {k}, {kt}, {m}, {'true' if ip else 'false'}⟩"
             for (a, b, d, k, kt, m, ip) in boxes],
        ))
        od_defs.append(sn)
    out.append(
        f"def {name}_oddSpins : List (List OddFastBox) :=\n"
        + E.fmt_list_wrapped(od_defs, indent=2) + "\n"
    )
    out.append(
        f"{ev_kw} {name}_evBoxOk (ℓ : ℕ) (b : EvenFastBox) : Bool :=\n"
        f"  checkEvenBoxFast {S_ref} {L} {sq_ref}\n"
        f"    {name}_m11 {name}_m12 {name}_m22\n"
        f"    {name}_m11Col {name}_m12Col {name}_m22Col\n      {name}_hsI {name}_hσI {name}_heI\n"
        f"    ℓ {p0N} {Dp} b\n"
    )
    out.append(
        f"def {name}_odBoxOk (ℓ : ℕ) (b : OddFastBox) : Bool :=\n"
        f"  checkOddBoxFast {S_ref} {L} {sq_ref}\n"
        f"    {name}_pPos {name}_pNeg {name}_pPosCol {name}_pNegCol\n"
        f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr} ℓ {p0N} {Dp} b\n"
    )

    # Table & matrix checks
    out.append(
        f"private theorem {name}_pmT_ok :\n"
        f"    checkPmTableC3 {S_ref} {L} {name}_δ0I {name}_hδI\n"
        f"      {rtay_ref} {name}_pmT = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_strip_ok :\n"
        f"    checkStripC3 {S_ref} {L} {name}_δ0I {name}_hδI\n"
        f"      {rtay_ref} {name}_stripC3 = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_ddT_ok :\n"
        f"    checkDdTableC3 {S_ref} {L} {name}_δ0I {name}_hδI\n"
        f"      {name}_stripC3 {name}_ddT = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_rpT_ok :\n"
        f"    checkRpTableC3 {S_ref} {L} {name}_δ0I {name}_hδI\n"
        f"      {name}_ddT {name}_rpT = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_mat_ok :\n"
        f"    checkEvenMatC3 {S_ref} {L} {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
        f"      {name}_alpha {eq_ref}\n"
        f"      {name}_m11 {name}_m12 {name}_m22 = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_psi_ok :\n"
        f"    checkOddPsiQ2 {S_ref} {L} {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
        f"      {name}_alpha {name}_pmT {name}_rpT\n"
        f"      {name}_pPos {name}_pNeg = true := by\n"
        f"  decide +kernel\n"
    )
    for tag, expr in [
        ("m11Col", f"({name}_m11.collapse {S_ref} {L} {name}_hsI)"),
        ("m12Col", f"({name}_m12.collapse {S_ref} {L} {name}_hσI)"),
        ("m22Col", f"({name}_m22.collapse {S_ref} {L} {name}_heI)"),
        ("pPosCol", f"({name}_pPos.collapse {S_ref} {L}\n      {name}_hsI {name}_heI)"),
        ("pNegCol", f"({name}_pNeg.collapse {S_ref} {L}\n      {name}_hsI {name}_heI)"),
    ]:
        out.append(
            f"private theorem {name}_{tag}_ok :\n"
            f"    WPolyI.checkEncloses {L} {expr}\n"
            f"      {name}_{tag} = true := by decide +kernel\n"
        )
    out.append(
        f"private theorem {name}_id_ok :\n"
        f"    checkIdRectC3 {S_ref} {L} {name}_alpha\n"
        f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} = true := by\n"
        f"  decide +kernel\n"
    )

    # Cone slices (in Core if small, else in dedicated Cone chunk module(s))
    if not split_cone:
        ce_names, cp_names, cn_names = [], [], []
        for idx in range(n_ws):
            w0, w1 = ws[idx], ws[idx + 1]
            en, pn, nn = f"{name}_cE_{idx}", f"{name}_cP_{idx}", f"{name}_cN_{idx}"
            out.append(
                f"private theorem {en} :\n"
                f"    allPsdConeSliceC3 {S_ref} {L} {name}_hsI {name}_hσI {name}_heI\n"
                f"      {name}_m11 {name}_m12 {name}_m22\n"
                f"      ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by\n"
                f"  decide +kernel\n"
            )
            out.append(
                f"private theorem {pn} :\n"
                f"    allNonnegConeSliceQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
                f"      {name}_pPos ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by\n"
                f"  decide +kernel\n"
            )
            out.append(
                f"private theorem {nn} :\n"
                f"    allNonnegConeSliceQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
                f"      {name}_pNeg ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by\n"
                f"  decide +kernel\n"
            )
            ce_names.append(en); cp_names.append(pn); cn_names.append(nn)
        out.append(
            f"\nprivate theorem {name}_coneE_ok :\n"
            f"    allPsdConePartitionC3 {S_ref} {L} {name}_hsI {name}_hσI {name}_heI\n"
            f"      {name}_m11 {name}_m12 {name}_m22\n"
            f"      {p0N} {Dw} {Dp} {name}_ws = true :=\n"
            + E._emit_cone_chain("allPsdConePartitionC3_pair", "allPsdConePartitionC3_cons", ce_names) + "\n"
        )
        out.append(
            f"private theorem {name}_coneP_ok :\n"
            f"    allNonnegConePartitionQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
            f"      {name}_pPos {p0N} {Dw} {Dp} {name}_ws = true :=\n"
            + E._emit_cone_chain("allNonnegConePartitionQ2_pair", "allNonnegConePartitionQ2_cons", cp_names) + "\n"
        )
        out.append(
            f"private theorem {name}_coneN_ok :\n"
            f"    allNonnegConePartitionQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
            f"      {name}_pNeg {p0N} {Dw} {Dp} {name}_ws = true :=\n"
            + E._emit_cone_chain("allNonnegConePartitionQ2_pair", "allNonnegConePartitionQ2_cons", cn_names) + "\n"
        )

    # Iso cell def (always in Core) + optional Iso proofs (in Core if small)
    hp_cell = "checkIsoQuad2HalfPoleSchurCell" if poleSig else "checkIsoQuad2HalfPoleCell"
    hp_grid = "checkIsoQuad2HalfPoleSchurSubGrid" if poleSig else "checkIsoQuad2HalfPoleSubGrid"
    if free_split:
        out.append(
            f"{iso_kw} {name}_isoCellOk (i j : ℕ) : Bool :=\n"
            f"  checkIsoQuad2FreeScalarSplitCell {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"    {name}_m11 {name}_m12 {name}_m22\n      {name}_pPos {name}_pNeg\n"
            f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
            f"    (({sLoN} * ({nS} : ℤ) + (i : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({sLoN} * ({nS} : ℤ) + ((i + 1 : ℕ) : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + (j : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + ((j + 1 : ℕ) : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    ({Dr} * {nS} * {nE}) {p0N} {Dp} {Keps} {Ksig}\n"
        )
        iso_grid_expr = (
            f"checkIsoQuad2FreeScalarSplitSubGrid {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"      {name}_m11 {name}_m12 {name}_m22\n      {name}_pPos {name}_pNeg\n"
            f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {p0N} {Dp} {Keps} {Ksig} {nS} {nE}"
        )
        iso_grid_thm = "checkIsoQuad2FreeScalarSplitSubGrid_of_cells"
    elif use_hp:
        out.append(
            f"{iso_kw} {name}_isoCellOk (i j : ℕ) : Bool :=\n"
            f"  {hp_cell} {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"    {name}_m11 {name}_m12 {name}_m22\n      {name}_pPos {name}_pNeg\n"
            f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
            f"    (({sLoN} * ({nS} : ℤ) + (i : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({sLoN} * ({nS} : ℤ) + ((i + 1 : ℕ) : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + (j : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + ((j + 1 : ℕ) : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    ({Dr} * {nS} * {nE}) {p0N} {Dp} {Keps} {Ksig} {pE_s} {pS_s}\n"
        )
        iso_grid_expr = (
            f"{hp_grid} {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"      {name}_m11 {name}_m12 {name}_m22\n      {name}_pPos {name}_pNeg\n"
            f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {p0N} {Dp} {Keps} {Ksig} {nS} {nE}\n"
            f"      {pE_s} {pS_s}"
        )
        iso_grid_thm = f"{hp_grid}_of_cells"
    else:
        out.append(
            f"{iso_kw} {name}_isoCellOk (i j : ℕ) : Bool :=\n"
            f"  checkIsoQuad2Cell {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"    {name}_m11 {name}_m12 {name}_m22\n      {name}_pPos {name}_pNeg\n"
            f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
            f"    (({sLoN} * ({nS} : ℤ) + (i : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({sLoN} * ({nS} : ℤ) + ((i + 1 : ℕ) : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + (j : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + ((j + 1 : ℕ) : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    ({Dr} * {nS} * {nE}) {p0N} {Dp} {Keps} {Ksig}\n"
        )
        iso_grid_expr = (
            f"checkIsoQuad2SubGrid {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"      {name}_m11 {name}_m12 {name}_m22\n      {name}_pPos {name}_pNeg\n"
            f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {p0N} {Dp} {Keps} {Ksig} {nS} {nE}"
        )
        iso_grid_thm = "checkIsoQuad2SubGrid_of_cells"
    if not split_iso:
        for i in range(nS):
            for j in range(nE):
                out.append(
                    f"private theorem {name}_iso_{i}_{j} :\n"
                    f"    {name}_isoCellOk {i} {j} = true := by decide +kernel\n"
                )
        iso_hdr = (
            f"\nprivate theorem {name}_iso_ok :\n"
            f"    {iso_grid_expr} = true := by\n"
            f"  refine {iso_grid_thm} (by decide) (by decide)\n"
            f"    fun i hi j hj => ?_"
        )
        iso_body = [iso_hdr, "  match i with"]
        for i in range(nS):
            iso_body.append(f"  | {i} =>")
            iso_body.append("    match j with")
            for j in range(nE):
                iso_body.append(f"    | {j} => exact {name}_iso_{i}_{j}")
            iso_body.append(f"    | _ + {nE} => omega")
        iso_body.append(f"  | _ + {nS} => omega\n")
        out.append("\n".join(iso_body) + "\n")

    # Even continuum (in Core if small, else in dedicated Even chunk module(s))
    if not split_even:
        ev_spin_thms = []
        for idx, boxes in enumerate(plan["even_fast_spins"]):
            ell = 2 * idx
            dmin = 3 if ell == 0 else ell + 1
            b_names = []
            for j, (a, b, d, k, kt, m) in enumerate(boxes):
                bn = f"{name}_ev{ell}_{j}"
                out.append(
                    f"private theorem {bn} :\n"
                    f"    {name}_evBoxOk {ell} ⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩ = true := by\n"
                    f"  decide +kernel\n"
                )
                b_names.append(bn)
            st = f"{name}_ev{ell}_ok"
            ev_prefix = (
                f"checkEvenSpinBoxesFast {S_ref} {L} {sq_ref}\n"
                f"      {name}_m11 {name}_m12 {name}_m22\n"
                f"      {name}_m11Col {name}_m12Col {name}_m22Col\n"
                f"      {name}_hsI {name}_hσI {name}_heI\n"
                f"      {ell} {p0N} {Dp}"
            )
            out.append(_emit_box_chain_thm(
                "private ", st, ev_prefix, dmin, 1, f"{name}_ev{ell}_boxes",
                "EvenFastBox", boxes, b_names,
                "checkEvenSpinBoxesFast_cons", "checkEvenSpinBoxesFast_nil",
            ))
            ev_spin_thms.append(st)
        n_ev = len(ev_spin_thms)
        ev_match = [
            f"private theorem {name}_even_ok :",
            f"    checkEvenContinuumFast {S_ref} {L} {sq_ref}",
            f"      {name}_m11 {name}_m12 {name}_m22",
            f"      {name}_m11Col {name}_m12Col {name}_m22Col\n      {sLoN} {sHiN} {eLoN} {eHiN} {Dr}",
            f"      {p0N} {Dp} {name}_evenSpins = true := by",
            f"  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_",
            f"  match idx with",
        ]
        for idx, st in enumerate(ev_spin_thms):
            ev_match.append(f"  | {idx} => exact {st}")
        ev_match.append(f"  | _ + {n_ev} => simp [{name}_evenSpins] at hidx\n")
        out.append("\n".join(ev_match) + "\n")

    # Public bridge theorem
    if free_split:
        thm_name = "not_isingMixedODE_on_rect_bi_fast_freescalar_split"
    elif poleSig:
        thm_name = "not_isingMixedODE_on_rect_bi_fast_halfpole_schur"
    elif poleEps:
        thm_name = "not_isingMixedODE_on_rect_bi_fast_halfpole"
    else:
        thm_name = "not_isingMixedODE_on_rect_bi_fast"
    hp_args = f" {pE_s} {pS_s}" if use_hp else ""
    bridge_name = (
        f"{name}_excluded_of_parts" if (split_cone or split_iso)
        else (f"{name}_excluded_of_cont" if split_even else f"{name}_excluded_of_odd")
    )
    bridge_hyps = []
    if split_cone:
        bridge_hyps.append(
            f"    (hconeE : allPsdConePartitionC3 {S_ref} {L}\n"
            f"      {name}_hsI {name}_hσI {name}_heI\n"
            f"      {name}_m11 {name}_m12 {name}_m22\n"
            f"      {p0N} {Dw} {Dp} {name}_ws = true)\n"
            f"    (hconeP : allNonnegConePartitionQ2 {S_ref} {L}\n"
            f"      {name}_hsI {name}_heI\n"
            f"      {name}_pPos {p0N} {Dw} {Dp} {name}_ws = true)\n"
            f"    (hconeN : allNonnegConePartitionQ2 {S_ref} {L}\n"
            f"      {name}_hsI {name}_heI\n"
            f"      {name}_pNeg {p0N} {Dw} {Dp} {name}_ws = true)\n"
        )
    if split_iso:
        bridge_hyps.append(f"    (hiso : {iso_grid_expr} = true)\n")
    if split_even:
        bridge_hyps.append(
            f"    (heven : checkEvenContinuumFast {S_ref} {L} {sq_ref}\n"
            f"      {name}_m11 {name}_m12 {name}_m22\n"
            f"      {name}_m11Col {name}_m12Col {name}_m22Col\n      {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
            f"      {p0N} {Dp} {name}_evenSpins = true)\n"
        )
    bridge_hyps.append(
        f"    (hodd : checkOddContinuumFast {S_ref} {L} {sq_ref}\n"
        f"      {name}_pPos {name}_pNeg\n"
        f"      {name}_pPosCol {name}_pNegCol {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
        f"      {p0N} {Dp} {name}_oddSpins = true)\n"
    )
    bridge_sig = f"theorem {bridge_name}.{{u, v}} {{ds de : ℝ}}\n" + "".join(bridge_hyps)
    cE_arg = "hconeE" if split_cone else f"{name}_coneE_ok"
    cP_arg = "hconeP" if split_cone else f"{name}_coneP_ok"
    cN_arg = "hconeN" if split_cone else f"{name}_coneN_ok"
    iso_arg = "hiso" if split_iso else f"{name}_iso_ok"
    even_arg = "heven" if split_even else f"{name}_even_ok"
    out.append(
        bridge_sig
        + f"    (hs0 : ({sLoN} : ℝ) / {Dr} ≤ ds) (hs1 : ds ≤ ({sHiN} : ℝ) / {Dr})\n"
        f"    (he0 : ({eLoN} : ℝ) / {Dr} ≤ de) (he1 : de ≤ ({eHiN} : ℝ) / {Dr}) :\n"
        f"    ¬ isingMixedODE.{{u, v}} {L} (by decide) ds de := by\n"
        f"  have hδ0M : {name}_δ0I.Mem {S_ref}\n"
        f"      ((({eLoN} + {eHiN} - ({sLoN} + {sHiN}) : ℤ) : ℝ) / ((2 * {Dr} : ℕ) : ℝ)) :=\n"
        f"    SInterval.mem_ofRat (by decide) _ (by decide)\n"
        f"  have hhδM : {name}_hδI.Mem {S_ref}\n"
        f"      ((({eHiN} - {eLoN} + ({sHiN} - {sLoN}) : ℤ) : ℝ) / ((2 * {Dr} : ℕ) : ℝ)) :=\n"
        f"    SInterval.mem_ofRat (by decide) _ (by decide)\n"
        f"  have hpmT :=\n"
        f"    checkPmTableC3_encloses (by decide) hδ0M hhδM {rtay_enc} {name}_pmT_ok\n"
        f"  have hst :=\n"
        f"    checkStripC3_encloses (by decide) hδ0M hhδM {rtay_enc} {name}_strip_ok\n"
        f"  have hddT :=\n"
        f"    checkDdTableC3_encloses (by decide) hδ0M hhδM hst {name}_ddT_ok\n"
        f"  have hrpT :=\n"
        f"    checkRpTableC3_encloses (by decide) hδ0M hhδM hddT {name}_rpT_ok\n"
        f"  exact {thm_name} {S_ref} {L} {M} (by decide) (by decide)\n"
        f"    {sq_mem} {rt_val}\n"
        f"    {plan['D_alpha']} (by decide) {name}_alpha {eq_ref}\n"
        f"    {name}_pmT {name}_rpT\n"
        f"    {name}_m11 {name}_m12 {name}_m22\n      {name}_pPos {name}_pNeg\n"
        f"    {name}_m11Col {name}_m12Col {name}_m22Col\n"
        f"    {name}_pPosCol {name}_pNegCol\n"
        f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr} (by decide) (by decide) (by decide)\n"
        f"    ({wStart}) {wEnd} {p0N} {Dw} {Dp} {name}_ws\n"
        f"    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl\n"
        f"    {Keps} {Ksig} {nS} {nE}{hp_args} {name}_evenSpins {name}_oddSpins\n"
        f"    {eq_enc} hpmT hrpT {name}_mat_ok {name}_psi_ok\n"
        f"    {name}_m11Col_ok {name}_m12Col_ok {name}_m22Col_ok\n"
        f"    {name}_pPosCol_ok {name}_pNegCol_ok\n"
        f"    {cE_arg} {cP_arg} {cN_arg} {name}_id_ok\n"
        f"    {iso_arg} {even_arg} hodd\n"
        f"    (by push_cast; exact hs0) (by push_cast; exact hs1)\n"
        f"    (by push_cast; exact he0) (by push_cast; exact he1)\n"
    )
    out.append(NS_CLOSE)
    _write_checked(core_mod, "".join(out))
    mods = [core_mod]

    # ---- PART 1.2: Optional Cone chunk(s) + `<mod_base>Cone.lean` ----
    cone_final_mod = None
    if split_cone:
        max_cone_slices = 6
        c_chunks = [list(range(i, min(n_ws, i + max_cone_slices)))
                    for i in range(0, n_ws, max_cone_slices)]
        c_chunk_mods = []
        all_ce = [f"{name}_cE_{i}" for i in range(n_ws)]
        all_cp = [f"{name}_cP_{i}" for i in range(n_ws)]
        all_cn = [f"{name}_cN_{i}" for i in range(n_ws)]
        for cidx, idxs in enumerate(c_chunks):
            is_last_c = (cidx == len(c_chunks) - 1)
            cmname = f"{mod_base}Cone" if is_last_c else f"{mod_base}Cone{cidx}"
            co = [COPYRIGHT, f"public import {PKG}.{core_mod}\n"]
            if is_last_c:
                for pm in c_chunk_mods:
                    co.append(f"public import {PKG}.{pm}\n")
            co.append(
                f"\n/-!\n# Mixed Cone {'(Final) ' if is_last_c else f'Chunk {cidx} '}for "
                f"`{rect_desc}` (`P46-C2b-7`)\n\n"
                f"Cone slices `[{idxs[0]}..{idxs[-1]}]` for `{name}` (`Λ = {L}`).\n-/\n"
            )
            co.append(NS_OPEN)
            vis = "private " if is_last_c else ""
            for idx in idxs:
                w0, w1 = ws[idx], ws[idx + 1]
                co.append(
                    f"{vis}theorem {name}_cE_{idx} :\n"
                    f"    allPsdConeSliceC3 {S_ref} {L} {name}_hsI {name}_hσI {name}_heI\n"
                    f"      {name}_m11 {name}_m12 {name}_m22\n"
                    f"      ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by\n"
                    f"  decide +kernel\n"
                )
                co.append(
                    f"{vis}theorem {name}_cP_{idx} :\n"
                    f"    allNonnegConeSliceQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
                    f"      {name}_pPos ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by\n"
                    f"  decide +kernel\n"
                )
                co.append(
                    f"{vis}theorem {name}_cN_{idx} :\n"
                    f"    allNonnegConeSliceQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
                    f"      {name}_pNeg ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by\n"
                    f"  decide +kernel\n"
                )
            if is_last_c:
                co.append(
                    f"\ntheorem {name}_coneE_ok :\n"
                    f"    allPsdConePartitionC3 {S_ref} {L} {name}_hsI {name}_hσI {name}_heI\n"
                    f"      {name}_m11 {name}_m12 {name}_m22\n"
                    f"      {p0N} {Dw} {Dp} {name}_ws = true :=\n"
                    + E._emit_cone_chain("allPsdConePartitionC3_pair", "allPsdConePartitionC3_cons", all_ce) + "\n"
                )
                co.append(
                    f"theorem {name}_coneP_ok :\n"
                    f"    allNonnegConePartitionQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
                    f"      {name}_pPos {p0N} {Dw} {Dp} {name}_ws = true :=\n"
                    + E._emit_cone_chain("allNonnegConePartitionQ2_pair", "allNonnegConePartitionQ2_cons", all_cp) + "\n"
                )
                co.append(
                    f"theorem {name}_coneN_ok :\n"
                    f"    allNonnegConePartitionQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
                    f"      {name}_pNeg {p0N} {Dw} {Dp} {name}_ws = true :=\n"
                    + E._emit_cone_chain("allNonnegConePartitionQ2_pair", "allNonnegConePartitionQ2_cons", all_cn) + "\n"
                )
                cone_final_mod = cmname
            else:
                c_chunk_mods.append(cmname)
            co.append(NS_CLOSE)
            _write_checked(cmname, "".join(co))
            mods.append(cmname)

    # ---- PART 1.3: Optional Iso chunk(s) + `<mod_base>Iso.lean` ----
    iso_final_mod = None
    if split_iso:
        cells = [(i, j) for i in range(nS) for j in range(nE)]
        max_iso_cells = 1 if p0N >= 28 else (2 if p0N >= 16 else 4)
        i_chunks = [cells[k:k + max_iso_cells] for k in range(0, len(cells), max_iso_cells)]
        i_chunk_mods = []
        for cidx, clist in enumerate(i_chunks):
            is_last_i = (cidx == len(i_chunks) - 1)
            imname = f"{mod_base}Iso" if is_last_i else f"{mod_base}Iso{cidx}"
            io = [COPYRIGHT, f"public import {PKG}.{core_mod}\n"]
            if is_last_i:
                for pm in i_chunk_mods:
                    io.append(f"public import {PKG}.{pm}\n")
            io.append(
                f"\n/-!\n# Mixed Iso {'(Final) ' if is_last_i else f'Chunk {cidx} '}for "
                f"`{rect_desc}` (`P46-C2b-7`)\n\n"
                f"Iso cells `{clist[0]}..{clist[-1]}` for `{name}` (`Λ = {L}`).\n-/\n"
            )
            io.append(NS_OPEN)
            vis = "private " if is_last_i else ""
            for (i, j) in clist:
                io.append(
                    f"{vis}theorem {name}_iso_{i}_{j} :\n"
                    f"    {name}_isoCellOk {i} {j} = true := by decide +kernel\n"
                )
            if is_last_i:
                iso_hdr = (
                    f"\ntheorem {name}_iso_ok :\n"
                    f"    {iso_grid_expr} = true := by\n"
                    f"  refine {iso_grid_thm} (by decide) (by decide)\n"
                    f"    fun i hi j hj => ?_"
                )
                iso_body = [iso_hdr, "  match i with"]
                for i in range(nS):
                    iso_body.append(f"  | {i} =>")
                    iso_body.append("    match j with")
                    for j in range(nE):
                        iso_body.append(f"    | {j} => exact {name}_iso_{i}_{j}")
                    iso_body.append(f"    | _ + {nE} => omega")
                iso_body.append(f"  | _ + {nS} => omega\n")
                io.append("\n".join(iso_body) + "\n")
                iso_final_mod = imname
            else:
                i_chunk_mods.append(imname)
            io.append(NS_CLOSE)
            _write_checked(imname, "".join(io))
            mods.append(imname)

    # ---- PART 1.5: Optional Even spin chunk(s) + `<mod_base>Even.lean` ----
    even_final_mod = None
    if split_even:
        ev_chunks = _partition_spins(plan["even_fast_spins"], max_even_weight, _est_even_weight)
        ev_chunk_mods = []
        for cidx, idx_list in enumerate(ev_chunks):
            is_last_ev = (cidx == len(ev_chunks) - 1)
            emname = f"{mod_base}Even" if is_last_ev else f"{mod_base}Even{cidx}"
            eo = [COPYRIGHT, f"public import {PKG}.{core_mod}\n"]
            if is_last_ev:
                for pm in ev_chunk_mods:
                    eo.append(f"public import {PKG}.{pm}\n")
            ells = [2 * i for i in idx_list]
            eo.append(
                f"\n/-!\n# Mixed Even {'(Final) ' if is_last_ev else f'Chunk {cidx} '}for "
                f"`{rect_desc}` (`P46-C2b-7`)\n\n"
                f"Even spins `ℓ ∈ [{ells[0]}..{ells[-1]}]` for `{name}` (`Λ = {L}`).\n-/\n"
            )
            eo.append(NS_OPEN)
            for idx in idx_list:
                ell = 2 * idx
                boxes = plan["even_fast_spins"][idx]
                dmin = 3 if ell == 0 else ell + 1
                b_names = []
                for j, (a, b, d, k, kt, m) in enumerate(boxes):
                    bn = f"{name}_ev{ell}_{j}"
                    eo.append(
                        f"private theorem {bn} :\n"
                        f"    {name}_evBoxOk {ell} ⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩ = true := by\n"
                        f"  decide +kernel\n"
                    )
                    b_names.append(bn)
                vis = "private " if is_last_ev else ""
                st = f"{name}_ev{ell}_ok"
                ev_prefix = (
                    f"checkEvenSpinBoxesFast {S_ref} {L} {sq_ref}\n"
                    f"      {name}_m11 {name}_m12 {name}_m22\n"
                    f"      {name}_m11Col {name}_m12Col {name}_m22Col\n"
                    f"      {name}_hsI {name}_hσI {name}_heI\n"
                    f"      {ell} {p0N} {Dp}"
                )
                eo.append(_emit_box_chain_thm(
                    vis, st, ev_prefix, dmin, 1, f"{name}_ev{ell}_boxes",
                    "EvenFastBox", boxes, b_names,
                    "checkEvenSpinBoxesFast_cons", "checkEvenSpinBoxesFast_nil",
                ))
            if is_last_ev:
                n_ev = len(plan["even_fast_spins"])
                ev_match = [
                    f"theorem {name}_even_ok :",
                    f"    checkEvenContinuumFast {S_ref} {L} {sq_ref}",
                    f"      {name}_m11 {name}_m12 {name}_m22",
                    f"      {name}_m11Col {name}_m12Col {name}_m22Col\n      {sLoN} {sHiN} {eLoN} {eHiN} {Dr}",
                    f"      {p0N} {Dp} {name}_evenSpins = true := by",
                    f"  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_",
                    f"  match idx with",
                ]
                for idx in range(n_ev):
                    ev_match.append(f"  | {idx} => exact {name}_ev{2 * idx}_ok")
                ev_match.append(f"  | _ + {n_ev} => simp [{name}_evenSpins] at hidx\n")
                eo.append("\n".join(ev_match) + "\n")
                even_final_mod = emname
            else:
                ev_chunk_mods.append(emname)
            eo.append(NS_CLOSE)
            _write_checked(emname, "".join(eo))
            mods.append(emname)

    # ---- PART 2: Odd spin chunk(s) + final `<mod_base>.lean` ----
    chunks = _partition_spins(plan["odd_fast_spins"], max_odd_weight, _est_odd_weight)
    odd_chunk_mods = []
    for cidx, ell_list in enumerate(chunks):
        is_last = (cidx == len(chunks) - 1)
        mname = mod_base if is_last else f"{mod_base}Odd{cidx}"
        o = [COPYRIGHT, f"public import {PKG}.{core_mod}\n"]
        if is_last:
            if cone_final_mod is not None:
                o.append(f"public import {PKG}.{cone_final_mod}\n")
            if iso_final_mod is not None:
                o.append(f"public import {PKG}.{iso_final_mod}\n")
            if even_final_mod is not None:
                o.append(f"public import {PKG}.{even_final_mod}\n")
            for prev_m in odd_chunk_mods:
                o.append(f"public import {PKG}.{prev_m}\n")
        o.append(
            f"\n/-!\n# Mixed Odd {'(Final) ' if is_last else f'Chunk {cidx} '}for "
            f"`{rect_desc}` (`P46-C2b-7`)\n\n"
            f"Odd spins `ℓ ∈ [{ell_list[0]}..{ell_list[-1]}]` for `{name}` (`Λ = {L}`).\n-/\n"
        )
        o.append(NS_OPEN)
        for ell in ell_list:
            boxes = plan["odd_fast_spins"][ell]
            dmin = 3 if ell == 0 else ell + 1
            b_names = []
            for j, (a, b, d, k, kt, m, ip) in enumerate(boxes):
                bn = f"{name}_od{ell}_{j}"
                ips = "true" if ip else "false"
                o.append(
                    f"private theorem {bn} :\n"
                    f"    {name}_odBoxOk {ell}\n"
                    f"      ⟨{a}, {b}, {d}, {k}, {kt}, {m}, {ips}⟩ = true := by\n"
                    f"  decide +kernel\n"
                )
                b_names.append(bn)
            vis = "private " if is_last else ""
            st = f"{name}_od{ell}_ok"
            od_prefix = (
                f"checkOddSpinBoxesFast {S_ref} {L} {sq_ref}\n"
                f"      {name}_pPos {name}_pNeg {name}_pPosCol {name}_pNegCol\n"
                f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {ell}\n"
                f"      {p0N} {Dp}"
            )
            o.append(_emit_box_chain_thm(
                vis, st, od_prefix, dmin, 1, f"{name}_od{ell}_boxes",
                "OddFastBox", boxes, b_names,
                "checkOddSpinBoxesFast_cons", "checkOddSpinBoxesFast_nil",
            ))
        if is_last:
            n_od = len(plan["odd_fast_spins"])
            od_match = [
                f"private theorem {name}_odd_ok :",
                f"    checkOddContinuumFast {S_ref} {L} {sq_ref}",
                f"      {name}_pPos {name}_pNeg {name}_pPosCol {name}_pNegCol",
                f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr}",
                f"      {p0N} {Dp} {name}_oddSpins = true := by",
                f"  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_",
                f"  match ℓ with",
            ]
            for ell in range(n_od):
                od_match.append(f"  | {ell} => exact {name}_od{ell}_ok")
            od_match.append(f"  | _ + {n_od} => simp [{name}_oddSpins] at hℓ\n\n")
            o.append("\n".join(od_match))
            call_parts = []
            if split_cone:
                call_parts.append(f"    {name}_coneE_ok {name}_coneP_ok {name}_coneN_ok\n")
            if split_iso:
                call_parts.append(f"    {name}_iso_ok\n")
            if split_even:
                call_parts.append(f"    {name}_even_ok\n")
            call_parts.append(f"    {name}_odd_ok hs0 hs1 he0 he1\n")
            final_call = f"  {bridge_name}\n" + "".join(call_parts)
            o.append(
                f"theorem {name}_excluded.{{u, v}} {{ds de : ℝ}}\n"
                f"    (hs0 : ({sLoN} : ℝ) / {Dr} ≤ ds) (hs1 : ds ≤ ({sHiN} : ℝ) / {Dr})\n"
                f"    (he0 : ({eLoN} : ℝ) / {Dr} ≤ de) (he1 : de ≤ ({eHiN} : ℝ) / {Dr}) :\n"
                f"    ¬ isingMixedODE.{{u, v}} {L} (by decide) ds de :=\n"
                + final_call
            )
        else:
            odd_chunk_mods.append(mname)
        o.append(NS_CLOSE)
        _write_checked(mname, "".join(o))
        mods.append(mname)

    return mods


def _est_single_weight(boxes) -> int:
    w = 0
    for (_, _, _, _, kt, m) in boxes:
        w += (1 if m == 0 else (3 if m == 1 else 8)) * max(1, kt)
    return w


def emit_single_split(plan: dict, mod_base: str, name: str, strip_desc: str,
                      scale_prefix: str = "s35", tbl_prefix: str = "eqL15",
                      max_spin_weight: int = 1200,
                      eq_mod: str | None = None) -> list[str]:
    """Emit `<mod_base>Core.lean`, `<mod_base>Sp{k}.lean`, and `<mod_base>.lean`."""
    S_ref = f"{scale_prefix}_scale"
    sq_ref = f"{scale_prefix}_sqrt2I"
    sq_mem = f"{scale_prefix}_sqrt2I_mem"
    eq_ref = f"{tbl_prefix}_eqTableW"
    eq_enc = f"{tbl_prefix}_eqTableW_encloses"
    L = plan["L"]
    if eq_mod is None:
        eq_mod = f"Bootstrap3DEqTableL{L}"
    sLoN, sHiN, Dr = plan["sLoN"], plan["sHiN"], plan["Dr"]
    eCutN, De = plan["eCutN"], plan["De"]
    wStart, wEnd, p0N, Dw, Dp = plan["wStart"], plan["wEnd"], plan["p0N"], plan["Dw"], plan["Dp"]
    ws = plan["ws"]

    core_mod = f"{mod_base}Core"
    out = [
        COPYRIGHT,
        f"public import {PKG}.{eq_mod}\n",
        f"public import {PKG}.Bootstrap3DFastKernelCert\n",
        f"\n/-!\n# Single-Correlator Strip Core for `{strip_desc}` (`P46-C2b-7`)\n\n"
        f"Matrix, cone, identity, and scalar continuum for `{name}` (`Λ = {L}`).\n-/\n",
        NS_OPEN,
    ]
    out.append(
        f"private def {name}_alpha0 : List ℤ :=\n"
        + E.fmt_list_wrapped([str(x) for x in plan["alpha0"]], indent=2) + "\n"
    )
    out.append(E.fmt_wpoly_c3_def(f"{name}_m11", plan["m11C3"], priv=False))
    out.append(E.fmt_wpoly_def(f"{name}_m11Col", plan["m11Col"], priv=False))
    out.append(
        f"private def {name}_ws : List ℤ :=\n"
        + E.fmt_list_wrapped([str(x) for x in ws], indent=2) + "\n"
    )
    out.append(_emit_box_list_def(
        "private def", f"{name}_scBoxes", "EvenFastBox",
        [f"⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩" for (a, b, d, k, kt, m) in plan["scalar_fast_boxes"]],
    ))
    sp_defs = []
    for idx, boxes in enumerate(plan["spin_fast_boxes"]):
        ell = 2 * (idx + 1)
        sn = f"{name}_sp{ell}_boxes"
        out.append(_emit_box_list_def(
            "def", sn, "EvenFastBox",
            [f"⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩" for (a, b, d, k, kt, m) in boxes],
        ))
        sp_defs.append(sn)
    out.append(
        f"def {name}_spinSpins : List (List EvenFastBox) :=\n"
        + E.fmt_list_wrapped(sp_defs, indent=2) + "\n"
    )
    out.append(
        f"def {name}_hsI : SInterval := rectHalfI {S_ref} {sLoN} {sHiN} {Dr}\n"
        f"def {name}_boxOk (ℓ : ℕ) (b : EvenFastBox) : Bool :=\n"
        f"  checkSingleBoxFast {S_ref} {L} {sq_ref}\n"
        f"    {name}_m11 {name}_m11Col {name}_hsI ℓ {p0N} {Dp} b\n"
    )
    out.append(
        f"private theorem {name}_mat_ok :\n"
        f"    WPolyC3.checkEncloses {L}\n"
        f"      (channelPairC3 {S_ref} {L} (derivKeysOdd {L}) {name}_alpha0\n"
        f"        (rectMidI {S_ref} {sLoN} {sHiN} {Dr}) {name}_hsI {eq_ref})\n"
        f"      {name}_m11 = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_m11Col_ok :\n"
        f"    WPolyI.checkEncloses {L} ({name}_m11.collapse {S_ref} {L} {name}_hsI)\n"
        f"      {name}_m11Col = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_id_ok :\n"
        f"    checkSingleIdC3 {S_ref} {L} {name}_alpha0 {sLoN} {sHiN} {Dr} = true := by\n"
        f"  decide +kernel\n"
    )
    c_names = []
    for idx in range(len(ws) - 1):
        cn = f"{name}_c_{idx}"
        out.append(
            f"private theorem {cn} :\n"
            f"    allNonnegConeSliceC3 {S_ref} {L} {name}_hsI {name}_m11\n"
            f"      ({ws[idx]}) ({ws[idx + 1]}) {p0N} {Dw} {Dp} = true := by decide +kernel\n"
        )
        c_names.append(cn)
    out.append(
        f"private theorem {name}_cone_ok :\n"
        f"    allNonnegConePartitionC3 {S_ref} {L} {name}_hsI {name}_m11\n"
        f"      {p0N} {Dw} {Dp} {name}_ws = true :=\n"
        + E._emit_cone_chain("allNonnegConePartitionC3_pair", "allNonnegConePartitionC3_cons", c_names) + "\n"
    )
    sc_names = []
    for idx, (a, b, d, k, kt, m) in enumerate(plan["scalar_fast_boxes"]):
        bn = f"{name}_sc_{idx}"
        out.append(
            f"private theorem {bn} :\n"
            f"    {name}_boxOk 0 ⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩ = true := by decide +kernel\n"
        )
        sc_names.append(bn)
    sc_prefix = (
        f"checkSingleSpinBoxesFast {S_ref} {L} {sq_ref}\n"
        f"      {name}_m11 {name}_m11Col {name}_hsI 0\n"
        f"      {p0N} {Dp}"
    )
    out.append(_emit_box_chain_thm(
        "private ", f"{name}_sc_ok", sc_prefix, eCutN, De, f"{name}_scBoxes",
        "EvenFastBox", plan["scalar_fast_boxes"], sc_names,
        "checkSingleSpinBoxesFast_cons", "checkSingleSpinBoxesFast_nil",
    ))
    out.append(
        f"theorem {name}_excluded_of_spins.{{u, v}} {{ds de : ℝ}}\n"
        f"    (hsp : (List.range {name}_spinSpins.length).all (fun idx =>\n"
        f"      let ℓ := 2 * (idx + 1)\n"
        f"      checkSingleSpinBoxesFast {S_ref} {L} {sq_ref}\n"
        f"        {name}_m11 {name}_m11Col {name}_hsI\n"
        f"        ℓ {p0N} {Dp} ((ℓ + 1 : ℕ) : ℤ) 1 ({name}_spinSpins.getD idx [])) = true)\n"
        f"    (hs0 : ({sLoN} : ℝ) / {Dr} ≤ ds) (hs1 : ds ≤ ({sHiN} : ℝ) / {Dr})\n"
        f"    (he0 : ({eCutN} : ℝ) / {De} ≤ de) :\n"
        f"    ¬ isingMixedODE.{{u, v}} {L} (by decide) ds de :=\n"
        f"  not_isingMixedODE_on_strip_single_fast {S_ref} {L} (by decide) (by decide)\n"
        f"    {sq_mem}\n"
        f"    {plan['D_alpha']} (by decide) {name}_alpha0 {eq_ref}\n"
        f"    {name}_m11 {name}_m11Col\n"
        f"    {sLoN} {sHiN} {Dr} (by decide) (by decide)\n"
        f"    ({wStart}) {wEnd} {p0N} {Dw} {Dp} {name}_ws\n"
        f"    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl\n"
        f"    {eCutN} {De} (by decide) (by decide)\n"
        f"    {name}_scBoxes {name}_spinSpins\n"
        f"    {eq_enc} {name}_mat_ok {name}_m11Col_ok\n"
        f"    {name}_cone_ok {name}_id_ok\n"
        f"    {name}_sc_ok (by decide) hsp\n"
        f"    (by push_cast; exact hs0) (by push_cast; exact hs1) (by push_cast; exact he0)\n"
    )
    out.append(NS_CLOSE)
    _write_checked(core_mod, "".join(out))
    mods = [core_mod]

    chunks = _partition_spins(plan["spin_fast_boxes"], max_spin_weight, _est_single_weight)
    sp_chunk_mods = []
    for cidx, idx_list in enumerate(chunks):
        is_last = (cidx == len(chunks) - 1)
        mname = mod_base if is_last else f"{mod_base}Sp{cidx}"
        o = [COPYRIGHT, f"public import {PKG}.{core_mod}\n"]
        if is_last:
            for pm in sp_chunk_mods:
                o.append(f"public import {PKG}.{pm}\n")
        ells = [2 * (i + 1) for i in idx_list]
        o.append(
            f"\n/-!\n# Single Spin {'Final ' if is_last else f'Chunk {cidx} '}"
            f"for `{strip_desc}` (`P46-C2b-7`)\n\n"
            f"Even spins `ℓ ∈ [{ells[0]}..{ells[-1]}]` for `{name}` (`Λ = {L}`).\n-/\n"
        )
        o.append(NS_OPEN)
        for idx in idx_list:
            ell = 2 * (idx + 1)
            boxes = plan["spin_fast_boxes"][idx]
            b_names = []
            for j, (a, b, d, k, kt, m) in enumerate(boxes):
                bn = f"{name}_sp{ell}_{j}"
                o.append(
                    f"private theorem {bn} :\n"
                    f"    {name}_boxOk {ell} ⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩ = true := by\n"
                    f"  decide +kernel\n"
                )
                b_names.append(bn)
            vis = "private " if is_last else ""
            st = f"{name}_sp{ell}_ok"
            sp_prefix = (
                f"checkSingleSpinBoxesFast {S_ref} {L} {sq_ref}\n"
                f"      {name}_m11 {name}_m11Col {name}_hsI\n"
                f"      {ell} {p0N} {Dp}"
            )
            o.append(_emit_box_chain_thm(
                vis, st, sp_prefix, ell + 1, 1, f"{name}_sp{ell}_boxes",
                "EvenFastBox", boxes, b_names,
                "checkSingleSpinBoxesFast_cons", "checkSingleSpinBoxesFast_nil",
            ))
        if is_last:
            n_sp = len(plan["spin_fast_boxes"])
            sp_match = [
                f"private theorem {name}_sp_all_ok :",
                f"    (List.range {name}_spinSpins.length).all (fun idx =>",
                f"      let ℓ := 2 * (idx + 1)",
                f"      checkSingleSpinBoxesFast {S_ref} {L} {sq_ref}",
                f"        {name}_m11 {name}_m11Col {name}_hsI",
                f"        ℓ {p0N} {Dp} ((ℓ + 1 : ℕ) : ℤ) 1 ({name}_spinSpins.getD idx [])) = true := by",
                f"  simp only [List.all_eq_true, List.mem_range]",
                f"  intro idx hidx",
                f"  match idx with",
            ]
            for idx in range(n_sp):
                ell = 2 * (idx + 1)
                sp_match.append(f"  | {idx} => exact {name}_sp{ell}_ok")
            sp_match.append(f"  | _ + {n_sp} => simp [{name}_spinSpins] at hidx\n\n")
            o.append("\n".join(sp_match))
            o.append(
                f"theorem {name}_excluded.{{u, v}} {{ds de : ℝ}}\n"
                f"    (hs0 : ({sLoN} : ℝ) / {Dr} ≤ ds) (hs1 : ds ≤ ({sHiN} : ℝ) / {Dr})\n"
                f"    (he0 : ({eCutN} : ℝ) / {De} ≤ de) :\n"
                f"    ¬ isingMixedODE.{{u, v}} {L} (by decide) ds de :=\n"
                f"  {name}_excluded_of_spins {name}_sp_all_ok hs0 hs1 he0\n"
            )
        else:
            sp_chunk_mods.append(mname)
        o.append(NS_CLOSE)
        _write_checked(mname, "".join(o))
        mods.append(mname)

    return mods
