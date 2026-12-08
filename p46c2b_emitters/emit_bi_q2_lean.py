#!/usr/bin/env python3
"""
Production Python-to-Lean 4 pure-kernel certificate emitter for:
  1. Shared per-(S, L) equal-external Casimir tables (`eqTableW`, `radLogW`, `radDerivW`, `radTaylorW`, `sqrt2I`, `rootsM`)
  2. Single-correlator strip certificates (`not_isingMixedODE_on_strip_single_bi_c3`)
  3. Mixed 2D-rectangle certificates (`not_isingMixedODE_on_rect_bi_quad2` & `not_isingMixedODE_on_rect_bi_quad2_halfpole`)

All Lean proofs use kernel-splitting combinators (`*_cons`, `*_of_spins`, `*_of_cells`, per-row table checks)
so every `by decide +kernel` leaf stays well within default 200k heartbeats (zero `maxHeartbeats` / `native_decide` / `sorry`).
All emitted lines obey the <= 100 character line length rule.
"""
import json, math, sys, time
from fractions import Fraction
from pathlib import Path

HERE = str(Path(__file__).resolve().parent)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
_RUNNER = "/home/antigravity/p46c1-runner-wt/p46c1_runner"
if Path(_RUNNER).is_dir() and _RUNNER not in sys.path:
    sys.path.append(_RUNNER)

import emit_l15_fast_cert as ec
import emit_c3_cert as c3
import test_all_centered_l15 as t
import verify_bi_q2_l15 as vbq
import p46c1_phase_a as pa

SI, TM2, Quad2, SPoly3 = ec.SI, ec.TM2, t.Quad2, c3.SPoly3


# ---------------------------------------------------------------------------
# Formatting helpers (strict <= 100 char lines)
# ---------------------------------------------------------------------------

def fmt_si(iv: SI) -> str:
    return f"⟨{iv.lo}, {iv.hi}⟩"


def _split_long_tok(tok: str, prefix: str, cont_pad: str, max_col: int):
    """Return list of lines placing `tok` after `prefix`, splitting `⟨lo, hi⟩...` if needed."""
    if len(prefix) + len(tok) <= max_col:
        return [prefix + tok]
    if tok.startswith("⟨") and ", " in tok:
        a, b = tok.split(", ", 1)
        if len(prefix) + len(a) + 1 <= max_col:
            return [prefix + a + ",", cont_pad + " " + b]
        return [prefix.rstrip(), cont_pad + a + ",", cont_pad + " " + b]
    return [prefix + tok]


def fmt_list_wrapped(items, indent=2, max_col=98, open_ch="[", close_ch="]"):
    if not items:
        return " " * indent + open_ch + close_ch
    pad = " " * indent
    cont_pad = pad + "  "
    lines = []
    cur = pad + open_ch
    for idx, it in enumerate(items):
        sep = "," if idx + 1 < len(items) else close_ch
        piece = it + sep
        if cur == pad + open_ch:
            if len(cur) + len(piece) <= max_col:
                cur += piece
            else:
                wrapped = _split_long_tok(piece, cur, cont_pad, max_col)
                lines.extend(wrapped[:-1])
                cur = wrapped[-1]
        else:
            if len(cur) + 1 + len(piece) <= max_col:
                cur += " " + piece
            else:
                lines.append(cur)
                wrapped = _split_long_tok(piece, pad + " ", cont_pad, max_col)
                lines.extend(wrapped[:-1])
                cur = wrapped[-1]
    lines.append(cur)
    return "\n".join(lines)


def fmt_wpoly_lines(wp, indent=2, max_col=98):
    """Format a WPolyI (List (List SInterval)) with every line <= max_col."""
    if not wp:
        return " " * indent + "[]"
    pad = " " * indent
    cont_pad = pad + "  "
    out = []
    for r_idx, row in enumerate(wp):
        r_open = "[" if r_idx == 0 else " "
        r_close = "]," if r_idx + 1 < len(wp) else "]]"
        row_items = [fmt_si(iv) for iv in row]
        if not row_items:
            out.append(f"{pad}{r_open}[]{r_close[1:]}")
            continue
        cur = f"{pad}{r_open}["
        for c_idx, it in enumerate(row_items):
            sep = "," if c_idx + 1 < len(row_items) else r_close
            tok = it + sep
            if cur.endswith("["):
                if len(cur) + len(tok) <= max_col:
                    cur += tok
                else:
                    wrapped = _split_long_tok(tok, cur, cont_pad, max_col)
                    out.extend(wrapped[:-1])
                    cur = wrapped[-1]
            elif len(cur) + 1 + len(tok) <= max_col:
                cur += " " + tok
            else:
                out.append(cur)
                wrapped = _split_long_tok(tok, cont_pad, cont_pad, max_col)
                out.extend(wrapped[:-1])
                cur = wrapped[-1]
        out.append(cur)
    return "\n".join(out)


def fmt_wpoly_def(name: str, wp, priv: bool = True) -> str:
    kw = "private def" if priv else "def"
    return f"{kw} {name} : WPolyI :=\n{fmt_wpoly_lines(wp, indent=2)}\n"


def fmt_wpoly_c3_def(name: str, W, priv: bool = True) -> str:
    kw = "private def" if priv else "def"
    parts = []
    for idx, suffix in enumerate(["w0", "w1", "w2", "wr"]):
        parts.append(f"{kw} {name}_{suffix} : WPolyI :=\n{fmt_wpoly_lines(W[idx], indent=2)}")
    parts.append(
        f"{kw} {name} : WPolyC3 :=\n"
        f"  ⟨{name}_w0, {name}_w1,\n"
        f"   {name}_w2, {name}_wr⟩"
    )
    return "\n\n".join(parts) + "\n"


def fmt_wpoly_q2_def(name: str, Q, priv: bool = True) -> str:
    kw = "private def" if priv else "def"
    suffixes = ["w00", "ws", "we", "wss", "wse", "wee", "wr"]
    parts = []
    for idx, suffix in enumerate(suffixes):
        parts.append(f"{kw} {name}_{suffix} : WPolyI :=\n{fmt_wpoly_lines(Q[idx], indent=2)}")
    parts.append(
        f"{kw} {name} : WPolyQ2 :=\n"
        f"  ⟨{name}_w00, {name}_ws, {name}_we,\n"
        f"   {name}_wss, {name}_wse,\n"
        f"   {name}_wee, {name}_wr⟩"
    )
    return "\n\n".join(parts) + "\n"


# ---------------------------------------------------------------------------
# Half-pole Quad2 ODE mirrors (exact mirrors of Bootstrap3DHalfPoleIsoCert.lean)
# ---------------------------------------------------------------------------

def r0_q2(S, hs, he, r, twoC2):
    r1 = r.sub(Quad2.of_int(S, 1))
    r2 = r.sub(Quad2.of_int(S, 2))
    r3 = r.sub(Quad2.of_int(S, 3))
    r12 = r1.mul(S, hs, he, r2)
    return r.mul(S, hs, he, r3).mul(S, hs, he, r12).sub(twoC2.mul(S, hs, he, r12))


def r2_q2(S, hs, he, r, twoC2):
    u = r.mul(S, hs, he, r.sub(Quad2.of_int(S, 1)))
    t1 = u.mul(S, hs, he, u.add(Quad2.of_int(S, 2))).smul_int(-3)
    t2 = twoC2.mul(S, hs, he, u.smul_int(3).add(Quad2.of_int(S, 2)))
    return t1.add(t2)


def piv_q2(S, hs, he, dQ, n):
    f2 = dQ.smul_int(2).add(Quad2.of_int(S, n - 3))
    f3 = dQ.add(Quad2.of_int(S, n - 2))
    f4 = dQ.add(Quad2.of_int(S, n - 1))
    return f2.mul(S, hs, he, f3).mul(S, hs, he, f4).smul_int(n)


def diag_ode_even_q2_halfpole(S, hs, he, dQ, twoC2, K):
    if K == 0:
        return [], True
    u0 = dQ.smul_int(2).sub(Quad2.of_int(S, 1))
    if K == 1:
        return [u0], True
    r2_0 = r2_q2(S, hs, he, dQ, twoC2)
    piv1 = dQ.mul(S, hs, he, dQ.add(Quad2.of_int(S, 1))).smul_int(2)
    inv1 = piv1.inv(S, hs, he)
    if inv1 is None:
        return [], False
    u1 = r2_0.neg().mul(S, hs, he, inv1)
    cs = [u0, u1]
    for cur in range(2, K):
        n = 2 * cur
        r1 = dQ.add(Quad2.of_int(S, n - 2))
        t1 = r2_q2(S, hs, he, r1, twoC2).mul(S, hs, he, cs[-1])
        r2n = dQ.add(Quad2.of_int(S, n - 4)).neg()
        t2 = r2_q2(S, hs, he, r2n, twoC2).neg().mul(S, hs, he, cs[-2])
        if cur >= 3:
            r3n = dQ.add(Quad2.of_int(S, n - 6)).neg()
            t3 = r0_q2(S, hs, he, r3n, twoC2).neg().mul(S, hs, he, cs[-3])
        else:
            t3 = Quad2.zero()
        rhs = t1.add(t2).add(t3)
        invP = piv_q2(S, hs, he, dQ, n).inv(S, hs, he)
        if invP is None:
            return [], False
        cs.append(rhs.neg().mul(S, hs, he, invP))
    return cs, True


def diag_ode_odd_q2_halfpole(S, hs, he, dQ, twoC2, PQ, K):
    if K == 0:
        return [], True
    u0 = dQ.smul_int(2).sub(Quad2.of_int(S, 1))
    if K == 1:
        return [u0], True
    invD = dQ.inv(S, hs, he)
    if invD is None:
        return [], False
    c1 = PQ.smul_int(-8).mul(S, hs, he, invD)
    u1 = u0.mul(S, hs, he, c1)
    if K == 2:
        return [u0, u1], True
    # n = 2 with c1, c0 = 1
    r1 = dQ.add(Quad2.of_int(S, 1))
    r1m1 = r1.sub(Quad2.of_int(S, 1))
    t1 = r0_q2(S, hs, he, r1, twoC2).neg().add(
        PQ.smul_int(16).mul(S, hs, he, r1m1.mul(S, hs, he, r1m1))).mul(S, hs, he, c1)
    t2 = r2_q2(S, hs, he, dQ, twoC2).add(
        PQ.smul_int(16).mul(S, hs, he, dQ.mul(S, hs, he, dQ).sub(Quad2.of_int(S, 1))))
    piv2 = dQ.mul(S, hs, he, dQ.add(Quad2.of_int(S, 1))).smul_int(2)
    inv2 = piv2.inv(S, hs, he)
    if inv2 is None:
        return [], False
    u2 = t1.add(t2).neg().mul(S, hs, he, inv2)
    cs = [u0, u1, u2]
    for n in range(3, K):
        r1 = dQ.add(Quad2.of_int(S, n - 1))
        r1m1 = r1.sub(Quad2.of_int(S, 1))
        acc = r0_q2(S, hs, he, r1, twoC2).neg().add(
            PQ.smul_int(16).mul(S, hs, he, r1m1.mul(S, hs, he, r1m1))).mul(S, hs, he, cs[-1])
        r2 = dQ.add(Quad2.of_int(S, n - 2))
        acc = acc.add(r2_q2(S, hs, he, r2, twoC2).add(
            PQ.smul_int(16).mul(S, hs, he, r2.mul(S, hs, he, r2).sub(Quad2.of_int(S, 1)))).mul(S, hs, he, cs[-2]))
        r3 = dQ.add(Quad2.of_int(S, n - 3))
        q3 = r3.mul(S, hs, he, r3).sub(r3).add(Quad2.of_int(S, 2))
        acc = acc.add(r2_q2(S, hs, he, r3, twoC2).neg().sub(PQ.smul_int(32).mul(S, hs, he, q3)).mul(S, hs, he, cs[-3]))
        if n >= 4:
            r4 = dQ.add(Quad2.of_int(S, n - 4))
            q4 = r4.mul(S, hs, he, r4).add(r4).add(Quad2.of_int(S, 2))
            acc = acc.add(r2_q2(S, hs, he, r4.neg(), twoC2).neg().sub(
                PQ.smul_int(32).mul(S, hs, he, q4)).mul(S, hs, he, cs[-4]))
        if n >= 5:
            r5 = dQ.add(Quad2.of_int(S, n - 5))
            q5 = r5.mul(S, hs, he, r5).sub(Quad2.of_int(S, 1))
            acc = acc.add(r2_q2(S, hs, he, r5.neg(), twoC2).add(
                PQ.smul_int(16).mul(S, hs, he, q5)).mul(S, hs, he, cs[-5]))
        if n >= 6:
            r6 = dQ.add(Quad2.of_int(S, n - 6))
            r6p1 = r6.add(Quad2.of_int(S, 1))
            q6 = r6p1.mul(S, hs, he, r6p1)
            acc = acc.add(r0_q2(S, hs, he, r6.neg(), twoC2).neg().add(
                PQ.smul_int(16).mul(S, hs, he, q6)).mul(S, hs, he, cs[-6]))
        if n >= 7:
            r7 = dQ.add(Quad2.of_int(S, n - 7))
            acc = acc.add(r0_q2(S, hs, he, r7.neg(), twoC2).mul(S, hs, he, cs[-7]))
        invP = piv_q2(S, hs, he, dQ, n).inv(S, hs, he)
        if invP is None:
            return [], False
        cs.append(acc.neg().mul(S, hs, he, invP))
    return cs, True


def diag_ode_odd_q2_split(S, hs, he, dsQ, deQ, twoC2, PQ, K):
    """Exact regular+residue split of scalar (ell=0) odd diagonal ODE around ds = 1/2."""
    one = Quad2.of_int(S, 1)
    zero = Quad2.zero()
    if K == 0:
        return [], [], True
    if K == 1:
        return [one], [zero], True
    invD = dsQ.inv(S, hs, he)
    if invD is None:
        return [], [], False
    c1 = PQ.smul_int(-8).mul(S, hs, he, invD)
    if K == 2:
        return [one, c1], [zero, zero], True
    ssp1 = dsQ.mul(S, hs, he, dsQ.add(one))
    invSSp1 = ssp1.inv(S, hs, he)
    if invSSp1 is None:
        return [], [], False
    e2 = deQ.mul(S, hs, he, deQ)
    em1 = deQ.sub(one)
    s2 = dsQ.mul(S, hs, he, dsQ)
    s3 = s2.mul(S, hs, he, dsQ)
    s4 = s2.mul(S, hs, he, s2)
    r2Q = (e2.mul(S, hs, he, em1.mul(S, hs, he, em1)).smul_int(2)
           .sub(dsQ.mul(S, hs, he, e2).mul(S, hs, he, em1).smul_int(8))
           .add(s2.mul(S, hs, he, e2.smul_int(12).sub(deQ.smul_int(8)).add(one)))
           .add(s3.mul(S, hs, he, Quad2.of_int(S, 3).sub(deQ.smul_int(8))))
           .add(s4.smul_int(2)))
    c2_reg = r2Q.mul(S, hs, he, invSSp1)
    c2_res = one.mul(S, hs, he, invSSp1)
    cs_reg = [one, c1, c2_reg]
    cs_res = [zero, zero, c2_res]
    for n in range(3, K):
        invP = piv_q2(S, hs, he, dsQ, n).inv(S, hs, he)
        if invP is None:
            return [], [], False
        r1 = dsQ.add(Quad2.of_int(S, n - 1))
        r1m1 = r1.sub(one)
        k1 = r0_q2(S, hs, he, r1, twoC2).neg().add(PQ.smul_int(16).mul(S, hs, he, r1m1.mul(S, hs, he, r1m1)))
        r2 = dsQ.add(Quad2.of_int(S, n - 2))
        k2 = r2_q2(S, hs, he, r2, twoC2).add(PQ.smul_int(16).mul(S, hs, he, r2.mul(S, hs, he, r2).sub(one)))
        r3 = dsQ.add(Quad2.of_int(S, n - 3))
        q3 = r3.mul(S, hs, he, r3).sub(r3).add(Quad2.of_int(S, 2))
        k3 = r2_q2(S, hs, he, r3, twoC2).neg().sub(PQ.smul_int(32).mul(S, hs, he, q3))
        ks = [k1, k2, k3]
        if n >= 4:
            r4 = dsQ.add(Quad2.of_int(S, n - 4))
            q4 = r4.mul(S, hs, he, r4).add(r4).add(Quad2.of_int(S, 2))
            ks.append(r2_q2(S, hs, he, r4.neg(), twoC2).neg().sub(PQ.smul_int(32).mul(S, hs, he, q4)))
        if n >= 5:
            r5 = dsQ.add(Quad2.of_int(S, n - 5))
            q5 = r5.mul(S, hs, he, r5).sub(one)
            ks.append(r2_q2(S, hs, he, r5.neg(), twoC2).add(PQ.smul_int(16).mul(S, hs, he, q5)))
        if n >= 6:
            r6 = dsQ.add(Quad2.of_int(S, n - 6))
            r6p1 = r6.add(one)
            q6 = r6p1.mul(S, hs, he, r6p1)
            ks.append(r0_q2(S, hs, he, r6.neg(), twoC2).neg().add(PQ.smul_int(16).mul(S, hs, he, q6)))
        if n >= 7:
            r7 = dsQ.add(Quad2.of_int(S, n - 7))
            ks.append(r0_q2(S, hs, he, r7.neg(), twoC2))
        for cs in (cs_reg, cs_res):
            acc = Quad2.zero()
            for j, kj in enumerate(ks):
                acc = acc.add(kj.mul(S, hs, he, cs[-1 - j]))
            cs.append(acc.neg().mul(S, hs, he, invP))
    return cs_reg, cs_res, True



# ---------------------------------------------------------------------------
# Shared (S, L) table builder & emitter
# ---------------------------------------------------------------------------

def build_shared_eq_data(S: int, L: int, M: int = 40):
    sqrt2I = ec.isqrt_interval(2, S)
    roots = c3.build_dyadic_roots(S, M, sqrt2I)
    rlog = [sqrt2I.smul(2), sqrt2I.smul(-2)]
    for n in range(L - 1):
        rlog.append(rlog[n + 1].neg().add(rlog[n].smul(4 * (n + 1) ** 2 + 2 * (n + 1))))
    rderiv = [[[SI(0, 0) for _ in range(k + 1)]] for k in range(L + 1)]
    rderiv[0][0][0] = SI.of_int(S, 1)
    for n in range(L):
        for j in range(n + 1):
            cI = rlog[j].smul(math.comb(n, j))
            for p_deg in range(n - j + 1):
                rderiv[n + 1][0][p_deg + 1] = rderiv[n + 1][0][p_deg + 1].add(
                    cI.mul(S, rderiv[n - j][0][p_deg]))
    rtay = [[[iv.div_nat(math.factorial(k)) for iv in rderiv[k][0]]] for k in range(L + 1)]
    rows = [rtay]
    sp1I = SI.of_int(S, 1)
    for q1 in range(L // 2):
        M_ = L - 2 * (q1 + 1)
        row1 = rows[q1]
        row2 = rows[q1 - 1] if q1 > 0 else []
        yy1, twoq1, twoq2, piv = 2 * q1 * (2 * q1 - 1), 2 * q1, (2 * (q1 - 1) if q1 > 0 else 0), (q1 + 1) ** 2
        cur_row = []
        for m in range(M_ + 1):
            deg_m = 2 * (q1 + 1) + m
            wp = ec.wpoly_zero(deg_m)
            p1_m1 = row1[m - 1] if m >= 1 else []
            p1_m = row1[m] if m < len(row1) else []
            p1_p1 = row1[m + 1] if m + 1 < len(row1) else []
            p1_p2 = row1[m + 2] if m + 2 < len(row1) else []
            p2_p1 = row2[m + 1] if m + 1 < len(row2) else []
            p2_p2 = row2[m + 2] if m + 2 < len(row2) else []
            for i in range(deg_m // 2 + 1):
                for j in range(deg_m + 1 - 2 * i):
                    c1_m1 = ec.wp_coeff(p1_m1, i, j) if m >= 1 else SI(0, 0)
                    c1_m = ec.wp_coeff(p1_m, i, j)
                    c1_mC = ec.wp_coeff(p1_m, i - 1, j) if i > 0 else SI(0, 0)
                    c1_p1 = ec.wp_coeff(p1_p1, i, j)
                    c1_p2 = ec.wp_coeff(p1_p2, i, j)
                    c2_p1 = ec.wp_coeff(p2_p1, i, j)
                    c2_p2 = ec.wp_coeff(p2_p2, i, j)
                    d2_10 = c1_p2.smul((m + 2) * (m + 1))
                    d2_11 = c1_p1.smul((m + 1) * m) if m >= 1 else SI(0, 0)
                    d2_12 = c1_m.smul(m * (m - 1)) if m >= 2 else SI(0, 0)
                    d2_13 = c1_m1.smul((m - 1) * (m - 2)) if m >= 3 else SI(0, 0)
                    d2_20 = c2_p2.smul((m + 2) * (m + 1))
                    d2_21 = c2_p1.smul((m + 1) * m) if m >= 1 else SI(0, 0)
                    d1_10 = c1_p1.smul(m + 1)
                    d1_11 = c1_m.smul(m) if m >= 1 else SI(0, 0)
                    d1_12 = c1_m1.smul(m - 1) if m >= 2 else SI(0, 0)
                    t1_ = d2_10.div_nat(4).add(d2_11.div_nat(2).sub(d2_12).sub(d2_13.smul(2)))
                    t2_ = d2_20.neg().sub(d2_21.smul(6))
                    t3_ = c1_m.neg().sub(c1_m1.smul(6)).smul(yy1)
                    t4_ = d1_10.sub(d1_11.smul(4)).sub(d1_12.smul(12)).smul(twoq1)
                    t5_ = sp1I.smul(-8 * twoq1).mul(S, c1_m.div_nat(2).add(c1_m1))
                    t6_ = c1_m.div_nat(2).sub(c1_m1).smul(-2 * twoq1)
                    t7_ = c2_p1.smul(-4 * twoq2 * (m + 1))
                    t8_ = sp1I.smul(-4).sub(SI.of_int(S, 2)).mul(S, d1_10.div_nat(4).add(d1_11).add(d1_12))
                    t9_ = sp1I.smul(-4).add(SI.of_int(S, 2)).smul(m + 1).mul(S, c2_p1)
                    t10_ = c1_mC.smul(-2)
                    v = t1_.add(t2_).add(t3_.add(t4_)).add(t5_.add(t6_).add(t7_)).add(t8_.add(t9_).add(t10_)).neg().div_nat(piv)
                    if m >= 1: v = v.sub(ec.wp_coeff(cur_row[m - 1], i, j).smul(2))
                    if m >= 2: v = v.add(ec.wp_coeff(cur_row[m - 2], i, j).smul(4))
                    if m >= 3: v = v.add(ec.wp_coeff(cur_row[m - 3], i, j).smul(8))
                    wp[i][j] = v
            cur_row.append(wp)
        rows.append(cur_row)
    return {
        "S": S, "L": L, "M": M, "sqrt2I": sqrt2I, "roots": roots,
        "radLogW": rlog, "radDerivW": rderiv, "radTaylorW": rtay, "eqTableW": rows,
    }


def emit_shared_scale_defs(S: int, M: int, sqrt2I: SI, roots, prefix: str = "s35") -> str:
    lines = []
    lines.append(f"def {prefix}_scale : ℕ := {S}\n")
    sq_line = f"def {prefix}_sqrt2I : SInterval := {fmt_si(sqrt2I)}"
    if len(sq_line) <= 98:
        lines.append(sq_line + "\n")
    else:
        lines.append(f"def {prefix}_sqrt2I : SInterval :=\n  ⟨{sqrt2I.lo},\n   {sqrt2I.hi}⟩\n")
    lines.append(
        f"theorem {prefix}_sqrt2I_mem : {prefix}_sqrt2I.Mem {prefix}_scale (Real.sqrt 2) :=\n"
        f"  SInterval.mem_sqrt2 (by decide) (by decide) (by decide) (by decide) (by decide)\n"
    )
    lines.append(
        f"def {prefix}_roots : List SInterval :=\n"
        + fmt_list_wrapped([fmt_si(iv) for iv in roots], indent=2) + "\n"
    )
    lines.append(
        f"theorem {prefix}_roots_valid :\n"
        f"    checkDyadicRoots {prefix}_scale {M} {prefix}_sqrt2I {prefix}_roots = true := by\n"
        f"  decide +kernel\n"
    )
    return "\n".join(lines)


def emit_shared_eq_table(data: dict, scale_prefix: str = "s35", tbl_prefix: str = "eqL7") -> str:
    L = data["L"]
    S_ref = f"{scale_prefix}_scale"
    sq_ref = f"{scale_prefix}_sqrt2I"
    sq_mem = f"{scale_prefix}_sqrt2I_mem"
    lines = []
    lines.append(
        f"def {tbl_prefix}_radLogW : List SInterval :=\n"
        + fmt_list_wrapped([fmt_si(iv) for iv in data["radLogW"]], indent=2) + "\n"
    )
    for k, wp in enumerate(data["radDerivW"]):
        lines.append(fmt_wpoly_def(f"{tbl_prefix}_rd_{k}", wp, priv=True))
    lines.append(
        f"def {tbl_prefix}_radDerivW : List WPolyI :=\n"
        + fmt_list_wrapped([f"{tbl_prefix}_rd_{k}" for k in range(L + 1)], indent=2) + "\n"
    )
    for k, wp in enumerate(data["radTaylorW"]):
        lines.append(fmt_wpoly_def(f"{tbl_prefix}_rt_{k}", wp, priv=True))
    lines.append(
        f"def {tbl_prefix}_radTaylorW : List WPolyI :=\n"
        + fmt_list_wrapped([f"{tbl_prefix}_rt_{k}" for k in range(L + 1)], indent=2) + "\n"
    )
    # Row 0 of eqTableW is radTaylorW! Rows 1..(L//2) emitted cleanly.
    row_names = [f"{tbl_prefix}_radTaylorW"]
    for n in range(1, L // 2 + 1):
        row = data["eqTableW"][n]
        entry_names = []
        for m, wp in enumerate(row):
            en = f"{tbl_prefix}_r{n}_{m}"
            lines.append(fmt_wpoly_def(en, wp, priv=True))
            entry_names.append(en)
        rn = f"{tbl_prefix}_row{n}"
        lines.append(
            f"private def {rn} : List WPolyI :=\n"
            + fmt_list_wrapped(entry_names, indent=2) + "\n"
        )
        row_names.append(rn)
    lines.append(
        f"def {tbl_prefix}_eqTableW : List (List WPolyI) :=\n"
        + fmt_list_wrapped(row_names, indent=2) + "\n"
    )
    # Proofs: radLogW, radDerivW, radTaylorW
    lines.append(
        f"private theorem {tbl_prefix}_radLog_ok :\n"
        f"    checkRadLogW {sq_ref} {L} {tbl_prefix}_radLogW = true := by decide +kernel\n"
    )
    lines.append(
        f"private theorem {tbl_prefix}_radDeriv_ok :\n"
        f"    checkRadDerivW {S_ref} {L} {tbl_prefix}_radLogW {tbl_prefix}_radDerivW = true := by\n"
        f"  decide +kernel\n"
    )
    lines.append(
        f"private theorem {tbl_prefix}_radTaylor_ok :\n"
        f"    checkRadTaylorW {L} {tbl_prefix}_radDerivW {tbl_prefix}_radTaylorW = true := by\n"
        f"  decide +kernel\n"
    )
    lines.append(
        f"theorem {tbl_prefix}_radTaylor_encloses :\n"
        f"    ∀ k ≤ {L}, WPolyEncloses {S_ref} k ({tbl_prefix}_radTaylorW.getD k WPolyI.zero)\n"
        f"      (fun _ p => radialPowTaylorRec k p) :=\n"
        f"  checkRadTaylorW_encloses (by decide : 0 < {S_ref})\n"
        f"    (checkRadDerivW_encloses (by decide : 0 < {S_ref})\n"
        f"      (checkRadLogW_mem (by decide : 0 < {S_ref}) {sq_mem} {tbl_prefix}_radLog_ok)\n"
        f"      {tbl_prefix}_radDeriv_ok)\n"
        f"    {tbl_prefix}_radTaylor_ok\n"
    )
    # Per-row checkCasimirRowStepW proofs
    for q1 in range(L // 2):
        r1 = row_names[q1]
        r2 = "[]" if q1 == 0 else row_names[q1 - 1]
        rout = row_names[q1 + 1]
        lines.append(
            f"private theorem {tbl_prefix}_step{q1}_ok :\n"
            f"    checkCasimirRowStepW {S_ref} {L} SInterval.zero SInterval.zero {q1}\n"
            f"      {r1} {r2} {rout} = true := by decide +kernel\n"
        )
    # Stitch eqTableW_encloses
    n_rows = L // 2 + 1
    stitch = []
    stitch.append(
        f"theorem {tbl_prefix}_eqTableW_encloses :\n"
        f"    ∀ n m, 2 * n + m ≤ {L} →\n"
        f"      WPolyEncloses {S_ref} (2 * n + m) (({tbl_prefix}_eqTableW.getD n []).getD m WPolyI.zero)\n"
        f"        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m) := by"
    )
    stitch.append(
        f"  have hrow0 : ∀ m, 2 * 0 + m ≤ {L} →\n"
        f"      WPolyEncloses {S_ref} (2 * 0 + m) ({row_names[0]}.getD m WPolyI.zero)\n"
        f"        (fun C p => (casimirTransversePair C 0 0 (fun k => radialPowTaylorRec k p) 0).1 m) := by\n"
        f"    intro m hm\n"
        f"    simpa [casimirTransversePair] using {tbl_prefix}_radTaylor_encloses m (by omega)"
    )
    for q1 in range(L // 2):
        r1 = row_names[q1]
        r2 = "[]" if q1 == 0 else row_names[q1 - 1]
        rout = row_names[q1 + 1]
        if q1 == 0:
            h2_arg = f"(fun _ _ => by simpa [casimirTransversePair] using WPolyEncloses.zero {S_ref} _)"
        else:
            h2_arg = f"(fun m hm => by simpa [casimirTransversePair] using hrow{q1 - 1} m (by omega))"
        stitch.append(
            f"  have hrow{q1 + 1} := checkCasimirRowStepW_encloses (S := {S_ref}) (L := {L}) (q1 := {q1})\n"
            f"    (by decide) (SInterval.mem_zero {S_ref}) (SInterval.mem_zero {S_ref})\n"
            f"    (row1 := {r1}) (row2 := {r2}) (rowOut := {rout}) hrow{q1}\n"
            f"    {h2_arg}\n"
            f"    {tbl_prefix}_step{q1}_ok"
        )
    stitch.append("  intro n m hnm")
    stitch.append("  match n with")
    for k in range(n_rows):
        stitch.append(f"  | {k} => exact hrow{k} m hnm")
    stitch.append(f"  | _ + {n_rows} => omega\n")
    lines.append("\n".join(stitch))
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Single-correlator strip solver + emitter (`not_isingMixedODE_on_strip_single_bi_c3`)
# ---------------------------------------------------------------------------

def solve_single_strip(rec: dict, eq_data: dict, sLoF: Fraction, sHiF: Fraction,
                       D_exp: int = 25, p0_override: int = None, Dw: int = 3200):
    S, L = eq_data["S"], eq_data["L"]
    assert int(rec["lambda"]) == L
    p0 = p0_override if p0_override is not None else int(rec["cone_p0"])
    D_alpha = 10 ** D_exp
    e_cut_f = Fraction(rec["e_cut"])
    alpha_rats = [Fraction(int(n), int(d)) for n, d in rec["alpha_single_rational_220bit"]]
    alpha0 = [round(r * D_alpha) for r in alpha_rats]
    odd_keys, _ = pa.deriv_basis_keys(L)
    keysO = [(y // 2, m) for (m, y) in odd_keys]
    eqT, sqrt2I = eq_data["eqTableW"], eq_data["sqrt2I"]

    Dr = math.lcm(sLoF.denominator, sHiF.denominator)
    sLoN, sHiN = int(sLoF * Dr), int(sHiF * Dr)
    De = e_cut_f.denominator
    eCutN = e_cut_f.numerator

    sMid, hsI = c3.rect_mid_i(S, sLoN, sHiN, Dr), c3.rect_half_i(S, sLoN, sHiN, Dr)
    symH, sqH = c3.si_sym_half(hsI), c3.si_sq_half(S, hsI)

    # [1] ID
    vp = c3.v_pow_table_c3(S, L, sMid, hsI)
    acc = c3.SPoly3.zero()
    for j, (n, m) in enumerate(keysO):
        c = alpha0[j] * math.factorial(m) * math.factorial(2 * n)
        if c != 0:
            acc = acc.add(vp[n][m].smul_int(c))
    id_iv = acc.eval_bound(S, hsI)
    if id_iv.lo <= 0:
        raise RuntimeError(f"Single strip ID failed: {id_iv.lo}")

    # [2] m11C3
    m11C3 = c3.channel_pair_c3(S, L, keysO, alpha0, sMid, hsI, eqT)

    # [3] Cone (C3-grid)
    w_start = -math.ceil(9 * Dw / (8 * p0 * p0))
    ws = [w_start]
    cur = w_start
    while cur < Dw:
        step = Dw - cur
        while True:
            grid = t.cone_grid_c3(S, L, hsI, m11C3, cur, cur + step, p0, Dw, 1)
            if all(grid[r][s].lo >= 0 for r in range(L // 2 + 1) for s in range(L + 1)):
                break
            step //= 2
            if step == 0:
                raise RuntimeError(f"Single strip C3 cone failed at w={cur}/{Dw}")
        cur += step
        ws.append(cur)

    # [4] Scalar + Spin continuum boxes (3-pt Bernstein `isNonnegBern3TM2` mirror!)
    rhoI = SI.of_int(S, 3).sub(sqrt2I.smul(2))
    rho2I = rhoI.mul(S, rhoI)
    rho2_pows = [SI.of_int(S, 1)]
    for _ in range(p0 // 2 + 5):
        rho2_pows.append(rho2_pows[-1].mul(S, rho2I))

    def is_nonneg_bern3_tm2(hI: SI, a0: TM2, a1: TM2, a2: TM2, rem: TM2) -> bool:
        c0r = a0.add(rem)
        ah = a1.smul_i(S, hsI)
        a2h = a2.smul_i(S, hsI.mul(S, hsI))
        v_neg = c0r.sub(ah).add(a2h)
        v_mid = c0r.sub(a2h)
        v_pos = c0r.add(ah).add(a2h)
        return v_neg.is_nonneg(S, hI) and v_mid.is_nonneg(S, hI) and v_pos.is_nonneg(S, hI)

    def check_box(ell, loN, hiN, Dd, K):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2):
            cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = ec.diag_ode_even_tm2(S, hI, dTM, cTM, c4TM, ell, K)
        if not ok:
            return False
        vals = [c3.even_head_scalar_go(S, hI, dTM, c3.collapse_with_cpows(S, L, hI, m11C3[k], cPows), rho2_pows, cs, K)
                for k in range(4)]
        return is_nonneg_bern3_tm2(hI, vals[0], vals[1], vals[2], vals[3])

    scalar_boxes = []
    cur_d = e_cut_f
    w = Fraction(1, 8)
    while cur_d < p0:
        K = math.ceil((p0 - cur_d) / 2)
        w_max = Fraction(4) if cur_d >= e_cut_f + 4 else Fraction(1)
        w = min(Fraction(p0) - cur_d, min(w * 2, w_max))
        while True:
            hi = min(Fraction(p0), cur_d + w)
            den = math.lcm(cur_d.denominator, hi.denominator)
            loN, hiN = int(cur_d * den), int(hi * den)
            if check_box(0, loN, hiN, den, K):
                scalar_boxes.append((loN, hiN, den, K))
                cur_d = hi
                break
            w /= 2
            if w < Fraction(1, 32768):
                raise RuntimeError(f"Single strip scalar failed at Delta={float(cur_d):.6f}")

    spin_boxes = []
    for ell in range(2, p0, 2):
        boxes_ell = []
        cur_d = Fraction(ell + 1)
        w = Fraction(2)
        while cur_d < p0:
            K = math.ceil((p0 - cur_d) / 2)
            w = min(Fraction(p0) - cur_d, min(w * 2, Fraction(8)))
            while True:
                hi = min(Fraction(p0), cur_d + w)
                den = math.lcm(cur_d.denominator, hi.denominator)
                loN, hiN = int(cur_d * den), int(hi * den)
                if check_box(ell, loN, hiN, den, K):
                    boxes_ell.append((loN, hiN, den, K))
                    cur_d = hi
                    break
                w /= 2
                if w < Fraction(1, 32768):
                    raise RuntimeError(f"Single strip spin ell={ell} failed at Delta={float(cur_d):.6f}")
        spin_boxes.append(boxes_ell)

    return {
        "L": L, "S": S, "D_alpha": D_alpha, "alpha0": alpha0, "m11C3": m11C3,
        "sLoN": sLoN, "sHiN": sHiN, "Dr": Dr, "eCutN": eCutN, "De": De,
        "wStart": w_start, "wEnd": Dw, "p0N": p0, "Dw": Dw, "Dp": 1, "ws": ws,
        "scalar_boxes": scalar_boxes, "spin_boxes": spin_boxes,
    }


def _emit_cone_chain(comb_pair: str, comb_cons: str, lemma_names, indent=2) -> str:
    n = len(lemma_names)
    assert n >= 1
    pad = " " * indent
    if n == 1:
        return f"{pad}{comb_pair} (by decide) {lemma_names[0]}"
    lines = [f"{pad}{comb_cons} (by decide) {nm} <|" for nm in lemma_names[:-1]]
    lines.append(f"{pad}{comb_pair} (by decide) {lemma_names[-1]}")
    return "\n".join(lines)


def _emit_box_chain(cons_name: str, nil_name: str, lemma_names, indent=4) -> str:
    pad = " " * indent
    if not lemma_names:
        return f"{pad}{nil_name} (by decide)"
    lines = [f"{pad}{cons_name} (by decide) (by decide) {nm} <|" for nm in lemma_names]
    lines.append(f"{pad}{nil_name} (by decide)")
    return "\n".join(lines)


def emit_single_strip_cert(plan: dict, name: str, scale_prefix: str = "s35", tbl_prefix: str = "eqL15") -> str:
    S_ref = f"{scale_prefix}_scale"
    sq_ref = f"{scale_prefix}_sqrt2I"
    sq_mem = f"{scale_prefix}_sqrt2I_mem"
    eq_ref = f"{tbl_prefix}_eqTableW"
    eq_enc = f"{tbl_prefix}_eqTableW_encloses"
    L = plan["L"]
    sLoN, sHiN, Dr = plan["sLoN"], plan["sHiN"], plan["Dr"]
    eCutN, De = plan["eCutN"], plan["De"]
    wStart, wEnd, p0N, Dw, Dp = plan["wStart"], plan["wEnd"], plan["p0N"], plan["Dw"], plan["Dp"]
    ws = plan["ws"]

    out = []
    out.append(
        f"private def {name}_alpha0 : List ℤ :=\n"
        + fmt_list_wrapped([str(x) for x in plan["alpha0"]], indent=2) + "\n"
    )
    out.append(fmt_wpoly_c3_def(f"{name}_m11", plan["m11C3"], priv=True))
    out.append(f"private def {name}_ws : List ℤ := {ws}\n")
    out.append(
        f"private def {name}_scBoxes : List EvenHeadBox :=\n"
        + fmt_list_wrapped([f"⟨{a}, {b}, {d}, {k}⟩" for (a, b, d, k) in plan["scalar_boxes"]], indent=2) + "\n"
    )
    sp_defs = []
    for idx, boxes in enumerate(plan["spin_boxes"]):
        ell = 2 * (idx + 1)
        sn = f"{name}_sp{ell}_boxes"
        out.append(
            f"private def {sn} : List EvenHeadBox :=\n"
            + fmt_list_wrapped([f"⟨{a}, {b}, {d}, {k}⟩" for (a, b, d, k) in boxes], indent=2) + "\n"
        )
        sp_defs.append(sn)
    out.append(
        f"private def {name}_spinSpins : List (List EvenHeadBox) :=\n"
        + fmt_list_wrapped(sp_defs, indent=2) + "\n"
    )

    # Helper defs
    out.append(
        f"private def {name}_hsI : SInterval := rectHalfI {S_ref} {sLoN} {sHiN} {Dr}\n"
        f"private def {name}_boxOk (ℓ : ℕ) (b : EvenHeadBox) : Bool :=\n"
        f"  checkSingleBoxBiC3 {S_ref} {L} {sq_ref} {name}_m11 {name}_hsI ℓ {p0N} {Dp} b\n"
    )

    # [1] hmat, hid
    out.append(
        f"private theorem {name}_mat_ok :\n"
        f"    WPolyC3.checkEncloses {L}\n"
        f"      (channelPairC3 {S_ref} {L} (derivKeysOdd {L}) {name}_alpha0\n"
        f"        (rectMidI {S_ref} {sLoN} {sHiN} {Dr}) {name}_hsI {eq_ref})\n"
        f"      {name}_m11 = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_id_ok :\n"
        f"    checkSingleIdC3 {S_ref} {L} {name}_alpha0 {sLoN} {sHiN} {Dr} = true := by\n"
        f"  decide +kernel\n"
    )

    # [2] Cone slices
    c_names = []
    for idx in range(len(ws) - 1):
        cn = f"{name}_cone_{idx}"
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
        + _emit_cone_chain("allNonnegConePartitionC3_pair", "allNonnegConePartitionC3_cons", c_names) + "\n"
    )

    # [3] Scalar boxes
    sc_names = []
    for idx, (a, b, d, k) in enumerate(plan["scalar_boxes"]):
        bn = f"{name}_sc_{idx}"
        out.append(
            f"private theorem {bn} :\n"
            f"    {name}_boxOk 0 ⟨{a}, {b}, {d}, {k}⟩ = true := by decide +kernel"
        )
        sc_names.append(bn)
    out.append(
        f"\nprivate theorem {name}_sc_ok :\n"
        f"    checkSingleSpinBoxesBiC3 {S_ref} {L} {sq_ref} {name}_m11 {name}_hsI\n"
        f"      0 {p0N} {Dp} {eCutN} {De} {name}_scBoxes = true :=\n"
        + _emit_box_chain("checkSingleSpinBoxesBiC3_cons", "checkSingleSpinBoxesBiC3_nil", sc_names, indent=2) + "\n"
    )

    # [4] Spinning boxes
    spin_thms = []
    for idx, boxes in enumerate(plan["spin_boxes"]):
        ell = 2 * (idx + 1)
        b_names = []
        for j, (a, b, d, k) in enumerate(boxes):
            bn = f"{name}_sp{ell}_{j}"
            out.append(
                f"private theorem {bn} :\n"
                f"    {name}_boxOk {ell} ⟨{a}, {b}, {d}, {k}⟩ = true := by decide +kernel"
            )
            b_names.append(bn)
        st = f"{name}_sp{ell}_ok"
        out.append(
            f"private theorem {st} :\n"
            f"    checkSingleSpinBoxesBiC3 {S_ref} {L} {sq_ref} {name}_m11 {name}_hsI\n"
            f"      {ell} {p0N} {Dp} {ell + 1} 1 {name}_sp{ell}_boxes = true :=\n"
            + _emit_box_chain("checkSingleSpinBoxesBiC3_cons", "checkSingleSpinBoxesBiC3_nil", b_names, indent=2) + "\n"
        )
        spin_thms.append(st)

    n_sp = len(spin_thms)
    sp_match = [
        f"private theorem {name}_sp_all_ok :",
        f"    (List.range {name}_spinSpins.length).all (fun idx =>",
        f"      let ℓ := 2 * (idx + 1)",
        f"      checkSingleSpinBoxesBiC3 {S_ref} {L} {sq_ref} {name}_m11 {name}_hsI ℓ {p0N} {Dp}",
        f"        ((ℓ + 1 : ℕ) : ℤ) 1 ({name}_spinSpins.getD idx [])) = true := by",
        f"  simp only [List.all_eq_true, List.mem_range]",
        f"  intro idx hidx",
        f"  match idx with",
    ]
    for idx, st in enumerate(spin_thms):
        sp_match.append(f"  | {idx} => exact {st}")
    sp_match.append(f"  | _ + {n_sp} => simp [{name}_spinSpins] at hidx\n")
    out.append("\n".join(sp_match))

    # [5] Master theorem
    out.append(
        f"theorem {name}_excluded.{{u, v}} {{ds de : ℝ}}\n"
        f"    (hs0 : ({sLoN} : ℝ) / {Dr} ≤ ds) (hs1 : ds ≤ ({sHiN} : ℝ) / {Dr})\n"
        f"    (he0 : ({eCutN} : ℝ) / {De} ≤ de) :\n"
        f"    ¬ isingMixedODE.{{u, v}} {L} (by decide) ds de :=\n"
        f"  not_isingMixedODE_on_strip_single_bi_c3 {S_ref} {L} (by decide) (by decide)\n"
        f"    {sq_mem}\n"
        f"    {plan['D_alpha']} (by decide) {name}_alpha0 {eq_ref} {name}_m11\n"
        f"    {sLoN} {sHiN} {Dr} (by decide) (by decide)\n"
        f"    {eCutN} {De} (by decide) (by decide)\n"
        f"    ({wStart}) {wEnd} {p0N} {Dw} {Dp} {name}_ws\n"
        f"    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl\n"
        f"    {name}_scBoxes {name}_spinSpins\n"
        f"    {eq_enc} {name}_mat_ok {name}_cone_ok {name}_id_ok {name}_sc_ok\n"
        f"    (by decide) {name}_sp_all_ok\n"
        f"    (by push_cast; exact hs0) (by push_cast; exact hs1) (by push_cast; exact he0)\n"
    )
    return "\n".join(out)


# ---------------------------------------------------------------------------
# Mixed 2D-rectangle solver + emitter (`bi_quad2` and `bi_quad2_halfpole`)
# ---------------------------------------------------------------------------

def sp3_smul_lean(S: int, hI: SI, A: SPoly3, B: SPoly3) -> SPoly3:
    """Exact bit-for-bit mirror of Lean's WPolyC3.smulSPoly3 coefficient formula."""
    symH = c3.si_sym_half(hI)
    h2 = hI.mul(S, hI)
    sqH = SI(0, h2.hi)
    h3 = h2.mul(S, hI)
    cubH = SI(-h3.hi, h3.hi)
    h4 = h2.mul(S, h2)
    q4H = SI(0, h4.hi)
    rA = A.c0.add(A.c1.mul(S, symH).add(A.c2.mul(S, sqH)))
    c1k = A.c2.mul(S, cubH).add(A.rem.mul(S, symH))
    c2k = A.c1.mul(S, cubH).add(A.c2.mul(S, q4H)).add(A.rem.mul(S, sqH))
    w0 = A.c0.mul(S, B.c0)
    w1 = A.c0.mul(S, B.c1).add(A.c1.mul(S, B.c0))
    w2 = A.c0.mul(S, B.c2).add(A.c1.mul(S, B.c1)).add(A.c2.mul(S, B.c0))
    wr = (A.rem.mul(S, B.c0)
          .add(c1k.mul(S, B.c1))
          .add(c2k.mul(S, B.c2))
          .add(rA.add(A.rem).mul(S, B.rem)))
    return SPoly3(w0, w1, w2, wr)


def cas_table_c3_lean(S: int, L: int, hI: SI, sC3: SPoly3, pC3: SPoly3, diagC3):
    """Exact bit-for-bit mirror of Lean's fused casimirRowExpectedC3."""
    rows = [diagC3]
    sp1 = sC3.add(SPoly3.of_int(S, 1))
    u2c = sp1.smul_int(-4).sub(SPoly3.of_int(S, 2))
    r2c_base = sp1.smul_int(-4).add(SPoly3.of_int(S, 2))
    for q1 in range(L // 2):
        M_ = L - 2 * (q1 + 1)
        row1 = rows[q1]
        row2 = rows[q1 - 1] if q1 > 0 else []
        yy1 = 2 * q1 * (2 * q1 - 1)
        twoq1 = 2 * q1
        twoq2 = 2 * (q1 - 1) if q1 > 0 else 0
        piv = (q1 + 1) ** 2
        cur_row = []
        for m in range(M_ + 1):
            deg_m = 2 * (q1 + 1) + m
            wp = t.wpoly_c3_zero(deg_m)
            p1_m1 = row1[m - 1] if m >= 1 else None
            p1_m = row1[m] if m < len(row1) else None
            p1_p1 = row1[m + 1] if m + 1 < len(row1) else None
            p1_p2 = row1[m + 2] if m + 2 < len(row1) else None
            p2_p1 = row2[m + 1] if m + 1 < len(row2) else None
            p2_p2 = row2[m + 2] if m + 2 < len(row2) else None
            d1_0 = m + 1
            d1_1 = m if m >= 1 else 0
            d1_2 = (m - 1) if m >= 2 else 0
            d2_0 = (m + 2) * (m + 1)
            d2_1 = (m + 1) * m if m >= 1 else 0
            d2_2 = m * (m - 1) if m >= 2 else 0
            d2_3 = (m - 1) * (m - 2) if m >= 3 else 0
            sp_r10 = sp1.smul_int(-16 * twoq1).add(pC3.smul_int(-16))
            sp_r11 = sp1.smul_int(-32 * twoq1).add(pC3.smul_int(-32))
            sp_d10 = u2c.smul_int(d1_0)
            sp_d11 = u2c.smul_int(4 * d1_1)
            sp_d12 = u2c.smul_int(4 * d1_2)
            sp_r2 = r2c_base.smul_int(m + 1).smul_int(4)
            for i in range(deg_m // 2 + 1):
                for j in range(deg_m + 1 - 2 * i):
                    c1_m1 = t.wp_c3_coeff(p1_m1, i, j) if p1_m1 is not None else SPoly3.zero()
                    c1_m = t.wp_c3_coeff(p1_m, i, j) if p1_m is not None else SPoly3.zero()
                    c1_mC = t.wp_c3_coeff(p1_m, i - 1, j) if (p1_m is not None and i > 0) else SPoly3.zero()
                    c1_p1 = t.wp_c3_coeff(p1_p1, i, j) if p1_p1 is not None else SPoly3.zero()
                    c1_p2 = t.wp_c3_coeff(p1_p2, i, j) if p1_p2 is not None else SPoly3.zero()
                    c2_p1 = t.wp_c3_coeff(p2_p1, i, j) if p2_p1 is not None else SPoly3.zero()
                    c2_p2 = t.wp_c3_coeff(p2_p2, i, j) if p2_p2 is not None else SPoly3.zero()
                    sl1_1_1 = c1_m if m >= 1 else SPoly3.zero()
                    sl1_2_1 = c1_m1 if m >= 2 else SPoly3.zero()
                    sl1_1_2 = c1_p1 if m >= 1 else SPoly3.zero()
                    sl1_2_2 = c1_m if m >= 2 else SPoly3.zero()
                    sl1_3_2 = c1_m1 if m >= 3 else SPoly3.zero()
                    sl2_1_2 = c2_p1 if m >= 1 else SPoly3.zero()

                    int_terms = [
                        (-4 * yy1 - 4 * twoq1, c1_m),
                        (-24 * yy1 + 8 * twoq1, c1_m1),
                        (4 * twoq1 * d1_0, c1_p1),
                        (-16 * twoq1 * d1_1, sl1_1_1),
                        (-48 * twoq1 * d1_2, sl1_2_1),
                        (d2_0, c1_p2),
                        (2 * d2_1, sl1_1_2),
                        (-4 * d2_2, sl1_2_2),
                        (-8 * d2_3, sl1_3_2),
                        (-4 * d2_0, c2_p2),
                        (-24 * d2_1, sl2_1_2),
                        (-16 * twoq2 * (m + 1), c2_p1),
                        (-8, c1_mC),
                    ]
                    int_sum = SPoly3.zero()
                    for k_int, cv in int_terms:
                        if k_int != 0:
                            int_sum = int_sum.add(cv.smul_int(k_int))
                    sp_terms = [
                        (sp_r10, c1_m),
                        (sp_r11, c1_m1),
                        (sp_d10, c1_p1),
                        (sp_d11, sl1_1_1),
                        (sp_d12, sl1_2_1),
                        (sp_r2, c2_p1),
                    ]
                    sp_sum = SPoly3.zero()
                    for sp_c, cv in sp_terms:
                        sp_sum = sp_sum.add(sp3_smul_lean(S, hI, sp_c, cv))
                    rhs = int_sum.add(sp_sum).div_nat(4)
                    v = rhs.smul_int(-1).div_nat(piv)
                    if m >= 1: v = v.sub(t.wp_c3_coeff(cur_row[m - 1], i, j).smul_int(2))
                    if m >= 2: v = v.add(t.wp_c3_coeff(cur_row[m - 2], i, j).smul_int(4))
                    if m >= 3: v = v.add(t.wp_c3_coeff(cur_row[m - 3], i, j).smul_int(8))
                    wp[0][i][j], wp[1][i][j], wp[2][i][j], wp[3][i][j] = v.c0, v.c1, v.c2, v.rem
            cur_row.append(wp)
        rows.append(cur_row)
    return rows


def build_pm_strip_dd_rp_c3(S: int, L: int, rtay, delMid: SI, hDel: SI):
    rtayC3 = [(w, ec.wpoly_zero(k), ec.wpoly_zero(k), ec.wpoly_zero(k)) for k, w in enumerate(rtay)]
    delC3 = SPoly3.var(S, delMid, 1)
    p_dd = delC3.mul(S, hDel, delC3).div_nat(4)
    pmT = cas_table_c3_lean(S, L, hDel, SPoly3.zero(), p_dd.smul_int(-1), rtayC3)
    v_neg0 = t.v_pow_table_c3_of(S, L, hDel, delC3.smul_int(-1).div_nat(2))[0]
    stripC3 = []
    for m in range(L + 1):
        wp = t.wpoly_c3_zero(m)
        for j in range(m + 1):
            c = v_neg0[j]
            R = rtay[m - j]
            for i in range(m // 2 + 1):
                for p in range(m + 1 - 2 * i):
                    r = ec.wp_coeff(R, i, p)
                    wp[0][i][p] = wp[0][i][p].add(c.c0.mul(S, r))
                    wp[1][i][p] = wp[1][i][p].add(c.c1.mul(S, r))
                    wp[2][i][p] = wp[2][i][p].add(c.c2.mul(S, r))
                    wp[3][i][p] = wp[3][i][p].add(c.rem.mul(S, r))
        stripC3.append(wp)
    ddT = cas_table_c3_lean(S, L, hDel, delC3, p_dd, stripC3)
    v_half = t.v_pow_table_c3_of(S, L, hDel, delC3.div_nat(2))
    rpT = []
    for n in range(L // 2 + 1):
        row = []
        for m in range(L - 2 * n + 1):
            deg = 2 * n + m
            wp = t.wpoly_c3_zero(deg)
            for n1 in range(n + 1):
                for m1 in range(m + 1):
                    c = v_half[n1][m1]
                    G = ddT[n - n1][m - m1]
                    for i in range(deg // 2 + 1):
                        for p in range(deg + 1 - 2 * i):
                            prod = sp3_smul_lean(S, hDel, c, t.wp_c3_coeff(G, i, p))
                            wp[0][i][p] = wp[0][i][p].add(prod.c0)
                            wp[1][i][p] = wp[1][i][p].add(prod.c1)
                            wp[2][i][p] = wp[2][i][p].add(prod.c2)
                            wp[3][i][p] = wp[3][i][p].add(prod.rem)
            row.append(wp)
        rpT.append(row)
    return pmT, stripC3, ddT, rpT


def solve_mixed_rect(rec: dict, eq_data: dict, sLoF: Fraction, sHiF: Fraction,
                     eLoF: Fraction, eHiF: Fraction,
                     poleEps: bool = False, poleSig: bool = False,
                     free_scalar_split: bool = False,
                     D_exp: int = 25, p0_override: int = None, Dw: int = 3200,
                     iso_candidates=None):
    S, L, M = eq_data["S"], eq_data["L"], eq_data["M"]
    assert int(rec["lambda"]) == L
    p0 = p0_override if p0_override is not None else int(rec["cone_p0"])
    D_alpha = 10 ** D_exp
    Dr = math.lcm(sLoF.denominator, sHiF.denominator, eLoF.denominator, eHiF.denominator)
    sLoN, sHiN = int(sLoF * Dr), int(sHiF * Dr)
    eLoN, eHiN = int(eLoF * Dr), int(eHiF * Dr)
    if 2 * eLoN == Dr:
        poleEps = True
    if 2 * sLoN == Dr:
        poleSig = True

    alpha_rats = [Fraction(int(n), int(d)) for n, d in rec["alpha_rational_220bit"]]
    n_comp = len(alpha_rats) // 5
    alpha_int = [[round(alpha_rats[c * n_comp + j] * D_alpha) for j in range(n_comp)] for c in range(5)]
    odd_keys, even_keys = pa.deriv_basis_keys(L)
    keysO = [(y // 2, m) for (m, y) in odd_keys]
    keysE = [(y // 2, m) for (m, y) in even_keys]
    eqT, rtay, sqrt2I, roots = eq_data["eqTableW"], eq_data["radTaylorW"], eq_data["sqrt2I"], eq_data["roots"]

    # [1] ID
    idI = c3.check_id_rect_c3(S, L, keysO, keysE, alpha_int, sLoN, sHiN, eLoN, eHiN, Dr)
    if idI.lo <= 0:
        raise RuntimeError(f"Mixed rect ID failed: {idI.lo}")

    # [2] Tables
    sMid, hsI = c3.rect_mid_i(S, sLoN, sHiN, Dr), c3.rect_half_i(S, sLoN, sHiN, Dr)
    eMid, heI = c3.rect_mid_i(S, eLoN, eHiN, Dr), c3.rect_half_i(S, eLoN, eHiN, Dr)
    sigMid = SI.of_rat(S, sLoN + sHiN + eLoN + eHiN, 4 * Dr)
    hsigI = SI.of_rat(S, (sHiN - sLoN) + (eHiN - eLoN), 4 * Dr)
    delMid = SI.of_rat(S, (eLoN + eHiN) - (sLoN + sHiN), 2 * Dr)
    hdelI = SI.of_rat(S, (eHiN - eLoN) + (sHiN - sLoN), 2 * Dr)

    m11C3 = c3.channel_pair_c3(S, L, keysO, alpha_int[0], sMid, hsI, eqT)
    m22C3 = c3.channel_pair_c3(S, L, keysO, alpha_int[1], eMid, heI, eqT)
    m12C3 = c3.wpoly_c3_div_nat(L, c3.wpoly_c3_add(L,
        c3.channel_pair_c3(S, L, keysO, alpha_int[3], sigMid, hsigI, eqT),
        c3.channel_pair_c3(S, L, keysE, alpha_int[4], sigMid, hsigI, eqT)), 2)

    pmTC3, stripC3, ddTC3, rpTC3 = build_pm_strip_dd_rp_c3(S, L, rtay, delMid, hdelI)
    o2Q2 = vbq.bi_to_q2_clean(L, t.channel_pair_bi(S, L, keysO, alpha_int[2], sigMid, hsigI, hdelI, pmTC3))
    o3Q2 = vbq.bi_to_q2_clean(L, t.channel_pair_bi(S, L, keysO, alpha_int[3], sigMid, hsigI, hdelI, rpTC3))
    o4Q2 = vbq.bi_to_q2_clean(L, t.channel_pair_bi(S, L, keysE, alpha_int[4], sigMid, hsigI, hdelI, rpTC3))
    rpDiffQ2 = t.wpoly_bi_sub(L, o3Q2, o4Q2)
    pPosQ2 = t.wpoly_bi_add(L, o2Q2, rpDiffQ2)
    pNegQ2 = t.wpoly_bi_sub(L, rpDiffQ2, o2Q2)

    # [3] Cone
    wStart = -math.ceil(9 * Dw / (8 * p0 * p0))
    ws = [wStart]
    cur = wStart
    while cur < Dw:
        step = Dw - cur
        while not vbq.check_cone_slice_q2(S, L, hsI, hsigI, heI, m11C3, m12C3, m22C3, pPosQ2, pNegQ2, cur, cur + step, p0, Dw, 1):
            step //= 2
            if step == 0:
                raise RuntimeError(f"Mixed cone failed at w={cur}/{Dw}")
        cur += step
        ws.append(cur)

    # [4] Iso Quad2 (normal or half-pole)
    lnB = t.ln_iso_base_i(S, M, roots)
    rhoI = SI.of_int(S, 3).sub(sqrt2I.smul(2))
    rho2I = rhoI.mul(S, rhoI)
    rho2_pows = [SI.of_int(S, 1)]
    for _ in range(p0 // 2 + 12):
        rho2_pows.append(rho2_pows[-1].mul(S, rho2I))
    rho_pows = [SI.of_int(S, 1)]
    for _ in range(p0 + 12):
        rho_pows.append(rho_pows[-1].mul(S, rhoI))

    Keps = math.ceil((p0 - eLoN / Dr) / 2)
    Ksig = math.ceil(p0 - sLoN / Dr)

    def check_iso(nS, nE):
        DrC = Dr * nS * nE
        one, z = SI.of_int(S, 1), SI(0, 0)
        for i in range(nS):
            csLo = (sLoN * nS + i * (sHiN - sLoN)) * nE
            csHi = (sLoN * nS + (i + 1) * (sHiN - sLoN)) * nE
            sC, hsC = c3.rect_mid_i(S, csLo, csHi, DrC), c3.rect_half_i(S, csLo, csHi, DrC)
            for j in range(nE):
                ceLo = (eLoN * nE + j * (eHiN - eLoN)) * nS
                ceHi = (eLoN * nE + (j + 1) * (eHiN - eLoN)) * nS
                eC, heC = c3.rect_mid_i(S, ceLo, ceHi, DrC), c3.rect_half_i(S, ceLo, ceHi, DrC)
                dsQ = Quad2(sC, one, z, z, z, z, z)
                deQ = Quad2(eC, z, one, z, z, z, z)
                tsGlob = Quad2(sC.sub(sMid), one, z, z, z, z, z)
                teGlob = Quad2(eC.sub(eMid), z, one, z, z, z, z)
                tSigGlob = Quad2(sC.add(eC).div_nat(2).sub(sigMid), SI.of_rat(S, 1, 2), SI.of_rat(S, 1, 2), z, z, z, z)
                cEpsQ = deQ.mul(S, hsC, heC, deQ.sub(Quad2.of_int(S, 3)))
                cSigQ = dsQ.mul(S, hsC, heC, dsQ.sub(Quad2.of_int(S, 3)))
                delQ = deQ.sub(dsQ)
                PQ = delQ.mul(S, hsC, heC, delQ).div_nat(4).neg()
                cPowsE = [Quad2.of_int(S, 1)]
                for _ in range(L // 2):
                    cPowsE.append(cPowsE[-1].mul(S, hsC, heC, cEpsQ))
                cPowsS = [Quad2.of_int(S, 1)]
                for _ in range(L // 2):
                    cPowsS.append(cPowsS[-1].mul(S, hsC, heC, cSigQ))
                if free_scalar_split:
                    csE, okE = t.diag_ode_even_q2(S, hsC, heC, deQ, cEpsQ, Quad2.zero(), 0, Keps)
                    csReg, csRes, okS = diag_ode_odd_q2_split(S, hsC, heC, dsQ, deQ, cSigQ, PQ, Ksig)
                    if not (okE and okS):
                        return False
                    e11 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, tsGlob, deQ, cPowsE, rho2_pows, csE, Keps, m11C3)
                    e12 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, tSigGlob, deQ, cPowsE, rho2_pows, csE, Keps, m12C3)
                    e22 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, teGlob, deQ, cPowsE, rho2_pows, csE, Keps, m22C3)
                    sReg = vbq.eval_odd_q2_quad2_head(S, L, hsC, heC, tsGlob, teGlob, dsQ, cPowsS, rho_pows, csReg, Ksig, pPosQ2, pNegQ2)
                    sRes = vbq.eval_odd_q2_quad2_head(S, L, hsC, heC, tsGlob, teGlob, dsQ, cPowsS, rho_pows, csRes, Ksig, pPosQ2, pNegQ2)
                    kapQ = t.iso_kappa_quad2(S, M, roots, lnB, csLo, csHi, ceLo, ceHi, DrC, hsC, heC)
                    m11Reg = e11.add(sReg.mul(S, hsC, heC, kapQ))
                    detReg = m11Reg.mul(S, hsC, heC, e22).sub(e12.mul(S, hsC, heC, e12))
                    if not (m11Reg.is_nonneg_bern(S, hsC, heC) and e22.is_nonneg_bern(S, hsC, heC) and detReg.is_nonneg_bern(S, hsC, heC) and sRes.is_nonneg_bern(S, hsC, heC)):
                        return False
                    continue
                if poleEps:
                    csE, okE = diag_ode_even_q2_halfpole(S, hsC, heC, deQ, cEpsQ, Keps)
                else:
                    csE, okE = t.diag_ode_even_q2(S, hsC, heC, deQ, cEpsQ, Quad2.zero(), 0, Keps)
                if poleSig:
                    csS, okS = diag_ode_odd_q2_halfpole(S, hsC, heC, dsQ, cSigQ, PQ, Ksig)
                else:
                    csS, okS = t.diag_ode_odd_q2(S, hsC, heC, dsQ, cSigQ, Quad2.zero(), PQ, 0, Ksig)
                if not (okE and okS):
                    return False
                e11 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, tsGlob, deQ, cPowsE, rho2_pows, csE, Keps, m11C3)
                e12 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, tSigGlob, deQ, cPowsE, rho2_pows, csE, Keps, m12C3)
                e22 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, teGlob, deQ, cPowsE, rho2_pows, csE, Keps, m22C3)
                sVal = vbq.eval_odd_q2_quad2_head(S, L, hsC, heC, tsGlob, teGlob, dsQ, cPowsS, rho_pows, csS, Ksig, pPosQ2, pNegQ2)
                kapQ = t.iso_kappa_quad2(S, M, roots, lnB, csLo, csHi, ceLo, ceHi, DrC, hsC, heC)
                if poleSig and poleEps:
                    detE = e11.mul(S, hsC, heC, e22).sub(e12.mul(S, hsC, heC, e12))
                    if not (e11.is_nonneg_bern(S, hsC, heC) and e22.is_nonneg_bern(S, hsC, heC) and detE.is_nonneg_bern(S, hsC, heC) and sVal.is_nonneg_bern(S, hsC, heC)):
                        return False
                elif poleSig:
                    pSQ = dsQ.smul_int(2).sub(Quad2.of_int(S, 1))
                    a11 = e11.mul(S, hsC, heC, pSQ).add(sVal.mul(S, hsC, heC, kapQ))
                    detQ = a11.mul(S, hsC, heC, e22).sub(pSQ.mul(S, hsC, heC, e12.mul(S, hsC, heC, e12)))
                    if not (a11.is_nonneg_bern(S, hsC, heC) and e22.is_nonneg_bern(S, hsC, heC) and detQ.is_nonneg_bern(S, hsC, heC)):
                        return False
                else:
                    if poleEps:
                        pEQ = deQ.smul_int(2).sub(Quad2.of_int(S, 1))
                        sVal = sVal.mul(S, hsC, heC, pEQ)
                    a11 = e11.add(sVal.mul(S, hsC, heC, kapQ))
                    detQ = a11.mul(S, hsC, heC, e22).sub(e12.mul(S, hsC, heC, e12))
                    if not (a11.is_nonneg_bern(S, hsC, heC) and e22.is_nonneg_bern(S, hsC, heC) and detQ.is_nonneg_bern(S, hsC, heC)):
                        return False
        return True

    if iso_candidates is None:
        iso_candidates = [(1, 1), (1, 2), (2, 2), (1, 4), (2, 4), (1, 8), (2, 8), (4, 4), (4, 8)]
    iso_grid = None
    for (nS, nE) in iso_candidates:
        if check_iso(nS, nE):
            iso_grid = (nS, nE)
            break
    if iso_grid is None:
        raise RuntimeError(f"Mixed iso failed on [{float(sLoF)},{float(sHiF)}]x[{float(eLoF)},{float(eHiF)}]")

    # [5] Even continuum
    def eval_c3_4(hI, dTM, cPows, cs, K, W):
        return tuple(c3.even_head_scalar_go(S, hI, dTM, c3.collapse_with_cpows(S, L, hI, W[k], cPows), rho2_pows, cs, K)
                     for k in range(4))

    def check_even_box(ell, loN, hiN, Dd, K):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2):
            cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = ec.diag_ode_even_tm2(S, hI, dTM, cTM, c4TM, ell, K)
        if not ok:
            return False
        a = eval_c3_4(hI, dTM, cPows, cs, K, m11C3)
        b = eval_c3_4(hI, dTM, cPows, cs, K, m12C3)
        c = eval_c3_4(hI, dTM, cPows, cs, K, m22C3)
        z = TM2.zero()
        Q11 = (a[0], a[1], z, a[2], z, z, a[3])
        Q22 = (c[0], z, c[1], z, z, c[2], c[3])
        b1h = vbq.tm2_div_nat(b[1], 2)
        b2q = vbq.tm2_div_nat(b[2], 4)
        b2h = vbq.tm2_div_nat(b[2], 2)
        Q12 = (b[0], b1h, b1h, b2q, b2h, b2q, b[3])
        m1 = vbq.tm2_quad_mul(S, hI, hsI, heI, Q11, Q22)
        m2 = vbq.tm2_quad_mul(S, hI, hsI, heI, Q12, Q12)
        detQ = tuple(m1[k].sub(m2[k]) for k in range(7))
        return (vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, Q11) and
                vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, Q22) and
                vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, detQ))

    even_spins = []
    for ell in range(0, p0, 2):
        dmin = 3 if ell == 0 else ell + 1
        cur_d = Fraction(dmin)
        w = Fraction(1, 4) if ell == 0 else Fraction(2)
        boxes_ell = []
        while cur_d < p0:
            K_base = math.ceil((p0 - cur_d) / 2)
            w_max = Fraction(8) if cur_d >= dmin + 4 else Fraction(2)
            w_try = min(Fraction(p0) - cur_d, min(w * 2, w_max))
            accepted = False
            for dK in (0, 1, 2, 3, 4):
                K = K_base + dK
                wt = w_try
                w_floor = Fraction(1, 128) if dK < 4 else Fraction(1, 1024)
                while wt >= w_floor:
                    hi = min(Fraction(p0), cur_d + wt)
                    den = math.lcm(cur_d.denominator, hi.denominator)
                    loN, hiN = int(cur_d * den), int(hi * den)
                    if check_even_box(ell, loN, hiN, den, K):
                        boxes_ell.append((loN, hiN, den, K))
                        cur_d = hi
                        w = wt
                        accepted = True
                        break
                    wt /= 2
                if accepted:
                    break
            if not accepted:
                raise RuntimeError(f"EVEN failed ell={ell} Delta={float(cur_d)}")
        even_spins.append(boxes_ell)

    # [6] Odd continuum (TM2Lin -> TM2Quad2 9-pt Bernstein)
    delMidI = eMid.sub(sMid)
    hDelI = hsI.add(heI)
    hDelSym = SI(-hDelI.hi, hDelI.hi)
    hDel2 = SI(0, hDelI.mul(S, hDelI).hi)
    p0I = delMidI.mul(S, delMidI).div_nat(4).neg()
    p1I = delMidI.div_nat(2).neg()
    premI = hDel2.div_nat(4).neg()
    pFullI = p0I.add(p1I.mul(S, hDelSym)).add(premI)
    p1hDel2 = p1I.mul(S, hDel2)
    hsSym = SI(-hsI.hi, hsI.hi)
    heSym = SI(-heI.hi, heI.hi)
    hs2I = SI(0, hsI.mul(S, hsI).hi)
    he2I = SI(0, heI.mul(S, heI).hi)
    hseSym = SI(-hsI.mul(S, heI).hi, hsI.mul(S, heI).hi)

    def tl_const(M_): return (M_, TM2.zero(), TM2.zero())
    def tl_add(A, B): return (A[0].add(B[0]), A[1].add(B[1]), A[2].add(B[2]))
    def tl_neg(A): return (A[0].neg(), A[1].neg(), A[2].neg())
    def tl_smul_tm2(hI, M_, X): return (M_.mul(S, hI, X[0]), M_.mul(S, hI, X[1]), M_.mul(S, hI, X[2]))
    def tl_smul_i(iv, X): return (X[0].smul_i(S, iv), X[1].smul_i(S, iv), X[2].smul_i(S, iv))
    def tl_mul_plin(X):
        a0, a1, rm = X
        b0 = a0.smul_i(S, p0I)
        b1 = a1.smul_i(S, p0I).add(a0.smul_i(S, p1I))
        r1 = a1.smul_i(S, p1hDel2)
        r2 = a0.add(a1.smul_i(S, hDelSym)).smul_i(S, premI)
        r3 = rm.smul_i(S, pFullI)
        return (b0, b1, r1.add(r2).add(r3))

    def diag_ode_odd_tm2lin(hI, dTM, twoC2, c4TM, ell, K, is_pole):
        def R0(r):
            r1 = r.sub(TM2.of_int(S, 1)); r2 = r.sub(TM2.of_int(S, 2)); r3 = r.sub(TM2.of_int(S, 3))
            r12 = r1.mul(S, hI, r2)
            return r.mul(S, hI, r3).mul(S, hI, r12).sub(twoC2.mul(S, hI, r12)).add(c4TM)
        def R2(r):
            u = r.mul(S, hI, r.sub(TM2.of_int(S, 1)))
            t1 = u.mul(S, hI, u.add(TM2.of_int(S, 2))).smul_int(-3)
            t2 = twoC2.mul(S, hI, u.smul_int(3).add(TM2.of_int(S, 2)))
            return t1.add(t2).sub(c4TM.smul_int(3))
        def piv_tm2(n):
            f2 = dTM.smul_int(2).add(TM2.of_int(S, n - 3))
            f3 = dTM.add(TM2.of_int(S, n - ell - 2))
            f4 = dTM.add(TM2.of_int(S, n + ell - 1))
            return f2.mul(S, hI, f3).mul(S, hI, f4).smul_int(n)
        def rhs_step(n, acc):
            r1 = dTM.add(TM2.of_int(S, n - 1)); r1m1 = r1.sub(TM2.of_int(S, 1))
            q1 = r1m1.mul(S, hI, r1m1).smul_int(16)
            x1 = acc[0]
            tot = tl_add(tl_smul_tm2(hI, R0(r1).neg(), x1), tl_smul_tm2(hI, q1, tl_mul_plin(x1)))
            if n >= 2:
                r2 = dTM.add(TM2.of_int(S, n - 2))
                q2 = r2.mul(S, hI, r2).sub(TM2.of_int(S, 1)).smul_int(16)
                x2 = acc[1]
                tot = tl_add(tot, tl_add(tl_smul_tm2(hI, R2(r2), x2), tl_smul_tm2(hI, q2, tl_mul_plin(x2))))
            if n >= 3:
                r3 = dTM.add(TM2.of_int(S, n - 3))
                q3 = r3.mul(S, hI, r3).sub(r3).add(TM2.of_int(S, 2)).smul_int(-32)
                x3 = acc[2]
                tot = tl_add(tot, tl_add(tl_smul_tm2(hI, R2(r3).neg(), x3), tl_smul_tm2(hI, q3, tl_mul_plin(x3))))
            if n >= 4:
                r4 = dTM.add(TM2.of_int(S, n - 4))
                q4 = r4.mul(S, hI, r4).add(r4).add(TM2.of_int(S, 2)).smul_int(-32)
                x4 = acc[3]
                tot = tl_add(tot, tl_add(tl_smul_tm2(hI, R2(r4.neg()).neg(), x4), tl_smul_tm2(hI, q4, tl_mul_plin(x4))))
            if n >= 5:
                r5 = dTM.add(TM2.of_int(S, n - 5))
                q5 = r5.mul(S, hI, r5).sub(TM2.of_int(S, 1)).smul_int(16)
                x5 = acc[4]
                tot = tl_add(tot, tl_add(tl_smul_tm2(hI, R2(r5.neg()), x5), tl_smul_tm2(hI, q5, tl_mul_plin(x5))))
            if n >= 6:
                r6 = dTM.add(TM2.of_int(S, n - 6)); r6p1 = r6.add(TM2.of_int(S, 1))
                q6 = r6p1.mul(S, hI, r6p1).smul_int(16)
                x6 = acc[5]
                tot = tl_add(tot, tl_add(tl_smul_tm2(hI, R0(r6.neg()).neg(), x6), tl_smul_tm2(hI, q6, tl_mul_plin(x6))))
            if n >= 7:
                r7 = dTM.add(TM2.of_int(S, n - 7))
                tot = tl_add(tot, tl_smul_tm2(hI, R0(r7.neg()), acc[6]))
            return tot
        if is_pole == "poleU":
            if K == 0: return [], True
            if K == 1: return [tl_const(TM2.of_int(S, 1))], True
            acc = [tl_const(TM2.zero()), tl_const(TM2.of_int(S, 1))]
            start = 2
        elif is_pole == "poleV":
            if K == 0: return [], True
            if K == 1: return [tl_const(TM2.zero())], True
            f1, ok1 = dTM.sub(TM2.of_int(S, 1)).smul_int(8).div(S, hI, dTM.add(TM2.of_int(S, ell)))
            if not ok1: return [], False
            acc = [tl_const(f1), tl_const(TM2.zero())]
            start = 2
        elif is_pole:
            if K == 0: return [], True
            u0 = tl_const(dTM.sub(TM2.of_int(S, ell + 1)))
            if K == 1: return [u0], True
            f1, ok1 = dTM.sub(TM2.of_int(S, 1)).smul_int(-8).div(S, hI, dTM.add(TM2.of_int(S, ell)))
            if not ok1: return [], False
            u1 = (f1.smul_i(S, p0I), f1.smul_i(S, p1I), f1.smul_i(S, premI))
            acc = [u1, u0]
            start = 2
        else:
            if K == 0: return [], True
            acc = [tl_const(TM2.of_int(S, 1))]
            start = 1
        for n in range(start, K):
            rhs = rhs_step(n, acc)
            piv = piv_tm2(n)
            piv_inv, ok = TM2.of_int(S, 1).div(S, hI, piv)
            if not ok: return [], False
            cn = tl_smul_tm2(hI, piv_inv, tl_neg(rhs))
            acc.insert(0, cn)
        acc.reverse()
        return acc, True

    qDel2 = (
        TM2.const(p0I.neg()),
        TM2.const(p1I),
        TM2.const(p1I.neg()),
        TM2.const(SI.of_rat(S, 1, 4)),
        TM2.const(SI.of_rat(S, -1, 2)),
        TM2.const(SI.of_rat(S, 1, 4)),
        TM2.zero(),
    )

    def check_odd_box(ell, loN, hiN, Dd, K, is_pole):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        twoC2 = cTM
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2):
            cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = diag_ode_odd_tm2lin(hI, dTM, twoC2, c4TM, ell, K, is_pole)
        if not ok:
            return False
        qP = [c3.collapse_with_cpows(S, L, hI, pPosQ2[idx], cPows) for idx in range(7)]
        qN = [c3.collapse_with_cpows(S, L, hI, pNegQ2[idx], cPows) for idx in range(7)]
        def eval_acc(coeffs):
            accQ = [TM2.zero() for _ in range(7)]
            for k in range(K - 1, -1, -1):
                w0, w1, wr = tl_smul_i(rho_pows[k], coeffs[k])
                pTM = dTM.add(TM2.of_int(S, k))
                qSet = qP if ((ell + k) % 2 == 0) else qN
                v0, vs, ve, vss, vse, vee, vr = [ec.horner_tm2(S, hI, qSet[idx], pTM) for idx in range(7)]
                c0 = w0.mul(S, hI, v0)
                cs_ = w0.mul(S, hI, vs).sub(w1.mul(S, hI, v0))
                ce_ = w0.mul(S, hI, ve).add(w1.mul(S, hI, v0))
                css = w0.mul(S, hI, vss).sub(w1.mul(S, hI, vs))
                cse = w0.mul(S, hI, vse).add(w1.mul(S, hI, vs.sub(ve)))
                cee = w0.mul(S, hI, vee).add(w1.mul(S, hI, ve))
                v_quad_rng = vss.smul_i(S, hs2I).add(vse.smul_i(S, hseSym)).add(vee.smul_i(S, he2I))
                r_deg3 = w1.mul(S, hI, v_quad_rng.smul_i(S, hDelSym))
                r_vr = w0.add(w1.smul_i(S, hDelSym)).mul(S, hI, vr)
                v_full = v0.add(vs.smul_i(S, hsSym)).add(ve.smul_i(S, heSym)).add(v_quad_rng).add(vr)
                r_wr = wr.mul(S, hI, v_full)
                rm = r_deg3.add(r_vr).add(r_wr)
                for idx, val in enumerate((c0, cs_, ce_, css, cse, cee, rm)):
                    accQ[idx] = accQ[idx].add(val)
            return tuple(accQ)
        if vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, eval_acc(cs)):
            return True
        if not is_pole:
            return False
        us, okU = diag_ode_odd_tm2lin(hI, dTM, twoC2, c4TM, ell, K, "poleU")
        vs, okV = diag_ode_odd_tm2lin(hI, dTM, twoC2, c4TM, ell, K, "poleV")
        if not (okU and okV):
            return False
        U = eval_acc(us)
        V = eval_acc(vs)
        if vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, U) and vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, V):
            return True
        dtTM = dTM.sub(TM2.of_int(S, ell + 1))
        tU = tuple(x.mul(S, hI, dtTM) for x in U)
        d2V = vbq.tm2_quad_mul(S, hI, hsI, heI, qDel2, V)
        comb = tuple(tU[i].add(d2V[i]) for i in range(7))
        return vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, comb)

    odd_spins = []
    for ell in range(0, p0 - 1):
        dmin = 3 if ell == 0 else ell + 1
        cur_d = Fraction(dmin)
        w = Fraction(1, 2)
        boxes_ell = []
        while cur_d < p0:
            is_pole = (ell >= 1 and cur_d < Fraction(ell + 1) + Fraction(1, 2))
            K_base = max(2, math.ceil(p0 - cur_d)) if is_pole else math.ceil(p0 - cur_d)
            w_max = Fraction(4) if (not is_pole and cur_d >= dmin + 4) else (Fraction(1, 2) if is_pole else Fraction(2))
            w_try = min(Fraction(p0) - cur_d, min(w * 2, w_max))
            accepted = False
            for dK in (0, 2, 4, 6):
                K = K_base + dK
                wt = w_try
                w_floor = Fraction(1, 128) if dK < 6 else Fraction(1, 1024)
                while wt >= w_floor:
                    hi = min(Fraction(p0), cur_d + wt)
                    den = math.lcm(cur_d.denominator, hi.denominator)
                    loN, hiN = int(cur_d * den), int(hi * den)
                    if check_odd_box(ell, loN, hiN, den, K, is_pole):
                        boxes_ell.append((loN, hiN, den, K, is_pole))
                        cur_d = hi
                        w = wt
                        accepted = True
                        break
                    wt /= 2
                if accepted:
                    break
            if not accepted:
                raise RuntimeError(f"ODD failed ell={ell} Delta={float(cur_d)} pole={is_pole}")
        odd_spins.append(boxes_ell)

    return {
        "L": L, "S": S, "M": M, "D_alpha": D_alpha, "alpha_int": alpha_int,
        "pmTC3": pmTC3, "stripC3": stripC3, "ddTC3": ddTC3, "rpTC3": rpTC3,
        "m11C3": m11C3, "m12C3": m12C3, "m22C3": m22C3, "pPosQ2": pPosQ2, "pNegQ2": pNegQ2,
        "sLoN": sLoN, "sHiN": sHiN, "eLoN": eLoN, "eHiN": eHiN, "Dr": Dr,
        "wStart": wStart, "wEnd": Dw, "p0N": p0, "Dw": Dw, "Dp": 1, "ws": ws,
        "Keps": Keps, "Ksig": Ksig, "nS": iso_grid[0], "nE": iso_grid[1],
        "poleEps": poleEps, "poleSig": poleSig, "freeScalarSplit": free_scalar_split,
        "even_spins": even_spins, "odd_spins": odd_spins,
    }


def _emit_table_c3(prefix: str, tbl, L: int, row0_expr: str = None) -> str:
    out = []
    row_names = []
    for n in range(L // 2 + 1):
        if n == 0 and row0_expr is not None:
            row_names.append(row0_expr)
            continue
        en_list = []
        for m in range(L - 2 * n + 1):
            en = f"{prefix}_r{n}_{m}"
            out.append(fmt_wpoly_c3_def(en, tbl[n][m], priv=True))
            en_list.append(en)
        rn = f"{prefix}_row{n}"
        out.append(
            f"private def {rn} : List WPolyC3 :=\n"
            + fmt_list_wrapped(en_list, indent=2) + "\n"
        )
        row_names.append(rn)
    out.append(
        f"private def {prefix} : List (List WPolyC3) :=\n"
        + fmt_list_wrapped(row_names, indent=2) + "\n"
    )
    return "\n".join(out)


def emit_mixed_rect_cert(plan: dict, name: str, scale_prefix: str = "s35", tbl_prefix: str = "eqL7") -> str:
    S_ref = f"{scale_prefix}_scale"
    sq_ref = f"{scale_prefix}_sqrt2I"
    sq_mem = f"{scale_prefix}_sqrt2I_mem"
    rt_ref = f"{scale_prefix}_roots"
    rt_val = f"{scale_prefix}_roots_valid"
    eq_ref = f"{tbl_prefix}_eqTableW"
    eq_enc = f"{tbl_prefix}_eqTableW_encloses"
    rtay_ref = f"{tbl_prefix}_radTaylorW"
    rtay_enc = f"{tbl_prefix}_radTaylor_encloses"

    L, M = plan["L"], plan["M"]
    sLoN, sHiN, eLoN, eHiN, Dr = plan["sLoN"], plan["sHiN"], plan["eLoN"], plan["eHiN"], plan["Dr"]
    wStart, wEnd, p0N, Dw, Dp = plan["wStart"], plan["wEnd"], plan["p0N"], plan["Dw"], plan["Dp"]
    ws = plan["ws"]
    Keps, Ksig, nS, nE = plan["Keps"], plan["Ksig"], plan["nS"], plan["nE"]
    poleEps, poleSig = plan["poleEps"], plan["poleSig"]
    use_hp = poleEps or poleSig

    out = []
    # Alpha Fin 5 -> List Int
    for c in range(5):
        out.append(
            f"private def {name}_a{c} : List ℤ :=\n"
            + fmt_list_wrapped([str(x) for x in plan["alpha_int"][c]], indent=2) + "\n"
        )
    out.append(
        f"private def {name}_alpha : Fin 5 → List ℤ\n"
        f"  | ⟨0, _⟩ => {name}_a0\n"
        f"  | ⟨1, _⟩ => {name}_a1\n"
        f"  | ⟨2, _⟩ => {name}_a2\n"
        f"  | ⟨3, _⟩ => {name}_a3\n"
        f"  | ⟨4, _⟩ => {name}_a4\n"
    )

    # Tables: pmT (row 0 = radTaylorW.map WPolyC3.const), stripC3, ddT (row 0 = stripC3), rpT
    out.append(f"private def {name}_rtayC3 : List WPolyC3 := {rtay_ref}.map WPolyC3.const\n")
    out.append(_emit_table_c3(f"{name}_pmT", plan["pmTC3"], L, row0_expr=f"{name}_rtayC3"))
    strip_entries = []
    for m in range(L + 1):
        en = f"{name}_st_{m}"
        out.append(fmt_wpoly_c3_def(en, plan["stripC3"][m], priv=True))
        strip_entries.append(en)
    out.append(
        f"private def {name}_stripC3 : List WPolyC3 :=\n"
        + fmt_list_wrapped(strip_entries, indent=2) + "\n"
    )
    out.append(_emit_table_c3(f"{name}_ddT", plan["ddTC3"], L, row0_expr=f"{name}_stripC3"))
    out.append(_emit_table_c3(f"{name}_rpT", plan["rpTC3"], L, row0_expr=None))

    # Matrices & odd Q2
    out.append(fmt_wpoly_c3_def(f"{name}_m11", plan["m11C3"], priv=True))
    out.append(fmt_wpoly_c3_def(f"{name}_m12", plan["m12C3"], priv=True))
    out.append(fmt_wpoly_c3_def(f"{name}_m22", plan["m22C3"], priv=True))
    out.append(fmt_wpoly_q2_def(f"{name}_pPos", plan["pPosQ2"], priv=True))
    out.append(fmt_wpoly_q2_def(f"{name}_pNeg", plan["pNegQ2"], priv=True))

    out.append(f"private def {name}_ws : List ℤ := {ws}\n")
    out.append(
        f"private def {name}_δ0I : SInterval :=\n"
        f"  SInterval.ofRat {S_ref} ({eLoN} + {eHiN} - ({sLoN} + {sHiN})) (2 * {Dr})\n"
        f"private def {name}_hδI : SInterval :=\n"
        f"  SInterval.ofRat {S_ref} ({eHiN} - {eLoN} + ({sHiN} - {sLoN})) (2 * {Dr})\n"
        f"private def {name}_hsI : SInterval := rectHalfI {S_ref} {sLoN} {sHiN} {Dr}\n"
        f"private def {name}_hσI : SInterval :=\n"
        f"  SInterval.ofRat {S_ref} ({sHiN} - {sLoN} + ({eHiN} - {eLoN})) (4 * {Dr})\n"
        f"private def {name}_heI : SInterval := rectHalfI {S_ref} {eLoN} {eHiN} {Dr}\n"
    )

    # Box lists
    ev_defs = []
    for idx, boxes in enumerate(plan["even_spins"]):
        ell = 2 * idx
        sn = f"{name}_ev{ell}_boxes"
        out.append(
            f"private def {sn} : List EvenHeadBox :=\n"
            + fmt_list_wrapped([f"⟨{a}, {b}, {d}, {k}⟩" for (a, b, d, k) in boxes], indent=2) + "\n"
        )
        ev_defs.append(sn)
    out.append(
        f"private def {name}_evenSpins : List (List EvenHeadBox) :=\n"
        + fmt_list_wrapped(ev_defs, indent=2) + "\n"
    )

    od_defs = []
    for ell, boxes in enumerate(plan["odd_spins"]):
        sn = f"{name}_od{ell}_boxes"
        out.append(
            f"private def {sn} : List OddHeadBox :=\n"
            + fmt_list_wrapped(
                [f"⟨{a}, {b}, {d}, {k}, {'true' if ip else 'false'}⟩" for (a, b, d, k, ip) in boxes],
                indent=2
            ) + "\n"
        )
        od_defs.append(sn)
    out.append(
        f"private def {name}_oddSpins : List (List OddHeadBox) :=\n"
        + fmt_list_wrapped(od_defs, indent=2) + "\n"
    )

    # Table proofs (single-shot pure-kernel after casimirRowRHSC3 + sumSPoly3 fusion!)
    out.append(
        f"private theorem {name}_pmT_ok :\n"
        f"    checkPmTableC3 {S_ref} {L} {name}_δ0I {name}_hδI {rtay_ref} {name}_pmT = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_strip_ok :\n"
        f"    checkStripC3 {S_ref} {L} {name}_δ0I {name}_hδI {rtay_ref} {name}_stripC3 = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_ddT_ok :\n"
        f"    checkDdTableC3 {S_ref} {L} {name}_δ0I {name}_hδI {name}_stripC3 {name}_ddT = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_rpT_ok :\n"
        f"    checkRpTableC3 {S_ref} {L} {name}_δ0I {name}_hδI {name}_ddT {name}_rpT = true := by\n"
        f"  decide +kernel\n"
    )

    out.append(
        f"private theorem {name}_mat_ok :\n"
        f"    checkEvenMatC3 {S_ref} {L} {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
        f"      {name}_alpha {eq_ref} {name}_m11 {name}_m12 {name}_m22 = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_psi_ok :\n"
        f"    checkOddPsiQ2 {S_ref} {L} {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
        f"      {name}_alpha {name}_pmT {name}_rpT {name}_pPos {name}_pNeg = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_id_ok :\n"
        f"    checkIdRectC3 {S_ref} {L} {name}_alpha {sLoN} {sHiN} {eLoN} {eHiN} {Dr} = true := by\n"
        f"  decide +kernel\n"
    )

    # Cone slices (Even C3 + Odd Pos Q2 + Odd Neg Q2)
    ce_names, cp_names, cn_names = [], [], []
    for idx in range(len(ws) - 1):
        w0, w1 = ws[idx], ws[idx + 1]
        en, pn, nn = f"{name}_cE_{idx}", f"{name}_cP_{idx}", f"{name}_cN_{idx}"
        out.append(
            f"private theorem {en} :\n"
            f"    allPsdConeSliceC3 {S_ref} {L} {name}_hsI {name}_hσI {name}_heI\n"
            f"      {name}_m11 {name}_m12 {name}_m22 ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by\n"
            f"  decide +kernel"
        )
        out.append(
            f"private theorem {pn} :\n"
            f"    allNonnegConeSliceQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
            f"      {name}_pPos ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by decide +kernel"
        )
        out.append(
            f"private theorem {nn} :\n"
            f"    allNonnegConeSliceQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
            f"      {name}_pNeg ({w0}) ({w1}) {p0N} {Dw} {Dp} = true := by decide +kernel"
        )
        ce_names.append(en); cp_names.append(pn); cn_names.append(nn)
    out.append(
        f"\nprivate theorem {name}_coneE_ok :\n"
        f"    allPsdConePartitionC3 {S_ref} {L} {name}_hsI {name}_hσI {name}_heI\n"
        f"      {name}_m11 {name}_m12 {name}_m22 {p0N} {Dw} {Dp} {name}_ws = true :=\n"
        + _emit_cone_chain("allPsdConePartitionC3_pair", "allPsdConePartitionC3_cons", ce_names) + "\n"
    )
    out.append(
        f"private theorem {name}_coneP_ok :\n"
        f"    allNonnegConePartitionQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
        f"      {name}_pPos {p0N} {Dw} {Dp} {name}_ws = true :=\n"
        + _emit_cone_chain("allNonnegConePartitionQ2_pair", "allNonnegConePartitionQ2_cons", cp_names) + "\n"
    )
    out.append(
        f"private theorem {name}_coneN_ok :\n"
        f"    allNonnegConePartitionQ2 {S_ref} {L} {name}_hsI {name}_heI\n"
        f"      {name}_pNeg {p0N} {Dw} {Dp} {name}_ws = true :=\n"
        + _emit_cone_chain("allNonnegConePartitionQ2_pair", "allNonnegConePartitionQ2_cons", cn_names) + "\n"
    )

    # Iso cells (via compact {name}_isoCellOk matching _of_cells by syntactic identity!)
    pE_s = "true" if poleEps else "false"
    pS_s = "true" if poleSig else "false"
    if use_hp:
        out.append(
            f"private def {name}_isoCellOk (i j : ℕ) : Bool :=\n"
            f"  checkIsoQuad2HalfPoleCell {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"    {name}_m11 {name}_m12 {name}_m22 {name}_pPos {name}_pNeg\n"
            f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
            f"    (({sLoN} * ({nS} : ℤ) + (i : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({sLoN} * ({nS} : ℤ) + ((i + 1 : ℕ) : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + (j : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + ((j + 1 : ℕ) : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    ({Dr} * {nS} * {nE}) {p0N} {Dp} {Keps} {Ksig} {pE_s} {pS_s}\n"
        )
    else:
        out.append(
            f"private def {name}_isoCellOk (i j : ℕ) : Bool :=\n"
            f"  checkIsoQuad2Cell {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"    {name}_m11 {name}_m12 {name}_m22 {name}_pPos {name}_pNeg\n"
            f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
            f"    (({sLoN} * ({nS} : ℤ) + (i : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({sLoN} * ({nS} : ℤ) + ((i + 1 : ℕ) : ℤ) * ({sHiN} - {sLoN})) * ({nE} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + (j : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    (({eLoN} * ({nE} : ℤ) + ((j + 1 : ℕ) : ℤ) * ({eHiN} - {eLoN})) * ({nS} : ℤ))\n"
            f"    ({Dr} * {nS} * {nE}) {p0N} {Dp} {Keps} {Ksig}\n"
        )
    for i in range(nS):
        for j in range(nE):
            inm = f"{name}_iso_{i}_{j}"
            out.append(
                f"private theorem {inm} :\n"
                f"    {name}_isoCellOk {i} {j} = true := by decide +kernel"
            )
    if use_hp:
        iso_hdr = (
            f"\nprivate theorem {name}_iso_ok :\n"
            f"    checkIsoQuad2HalfPoleSubGrid {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"      {name}_m11 {name}_m12 {name}_m22 {name}_pPos {name}_pNeg\n"
            f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {p0N} {Dp} {Keps} {Ksig} {nS} {nE}\n"
            f"      {pE_s} {pS_s} = true := by\n"
            f"  refine checkIsoQuad2HalfPoleSubGrid_of_cells (by decide) (by decide)\n"
            f"    fun i hi j hj => ?_"
        )
    else:
        iso_hdr = (
            f"\nprivate theorem {name}_iso_ok :\n"
            f"    checkIsoQuad2SubGrid {S_ref} {L} {M} {sq_ref} {rt_ref}\n"
            f"      {name}_m11 {name}_m12 {name}_m22 {name}_pPos {name}_pNeg\n"
            f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {p0N} {Dp} {Keps} {Ksig} {nS} {nE} = true := by\n"
            f"  refine checkIsoQuad2SubGrid_of_cells (by decide) (by decide)\n"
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
    out.append("\n".join(iso_body))

    # Even continuum boxes
    out.append(
        f"private def {name}_evBoxOk (ℓ : ℕ) (b : EvenHeadBox) : Bool :=\n"
        f"  checkEvenBoxBiQ2 {S_ref} {L} {sq_ref} {name}_m11 {name}_m12 {name}_m22\n"
        f"    {name}_hsI {name}_heI ℓ {p0N} {Dp} b\n"
    )
    ev_spin_thms = []
    for idx, boxes in enumerate(plan["even_spins"]):
        ell = 2 * idx
        dmin = 3 if ell == 0 else ell + 1
        b_names = []
        for j, (a, b, d, k) in enumerate(boxes):
            bn = f"{name}_ev{ell}_{j}"
            out.append(
                f"private theorem {bn} :\n"
                f"    {name}_evBoxOk {ell} ⟨{a}, {b}, {d}, {k}⟩ = true := by decide +kernel"
            )
            b_names.append(bn)
        st = f"{name}_ev{ell}_ok"
        out.append(
            f"private theorem {st} :\n"
            f"    checkEvenSpinBoxesBiQ2 {S_ref} {L} {sq_ref} {name}_m11 {name}_m12 {name}_m22\n"
            f"      {name}_hsI {name}_heI {ell} {p0N} {Dp} {dmin} 1\n"
            f"      {name}_ev{ell}_boxes = true :=\n"
            + _emit_box_chain("checkEvenSpinBoxesBiQ2_cons", "checkEvenSpinBoxesBiQ2_nil", b_names, indent=2) + "\n"
        )
        ev_spin_thms.append(st)

    n_ev = len(ev_spin_thms)
    ev_match = [
        f"private theorem {name}_even_ok :",
        f"    checkEvenContinuumBiQ2 {S_ref} {L} {sq_ref} {name}_m11 {name}_m12 {name}_m22",
        f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {p0N} {Dp} {name}_evenSpins = true := by",
        f"  refine checkEvenContinuumBiQ2_of_spins (by decide) fun idx hidx => ?_",
        f"  match idx with",
    ]
    for idx, st in enumerate(ev_spin_thms):
        ev_match.append(f"  | {idx} => exact {st}")
    ev_match.append(f"  | _ + {n_ev} => simp [{name}_evenSpins] at hidx\n")
    out.append("\n".join(ev_match))

    # Odd continuum boxes
    out.append(
        f"private def {name}_odBoxOk (ℓ : ℕ) (b : OddHeadBox) : Bool :=\n"
        f"  checkOddBoxBiQ2 {S_ref} {L} {sq_ref} {name}_pPos {name}_pNeg\n"
        f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr} ℓ {p0N} {Dp} b\n"
    )
    od_spin_thms = []
    for ell, boxes in enumerate(plan["odd_spins"]):
        dmin = 3 if ell == 0 else ell + 1
        b_names = []
        for j, (a, b, d, k, ip) in enumerate(boxes):
            bn = f"{name}_od{ell}_{j}"
            ips = "true" if ip else "false"
            out.append(
                f"private theorem {bn} :\n"
                f"    {name}_odBoxOk {ell} ⟨{a}, {b}, {d}, {k}, {ips}⟩ = true := by decide +kernel"
            )
            b_names.append(bn)
        st = f"{name}_od{ell}_ok"
        out.append(
            f"private theorem {st} :\n"
            f"    checkOddSpinBoxesBiQ2 {S_ref} {L} {sq_ref} {name}_pPos {name}_pNeg\n"
            f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {ell} {p0N} {Dp} {dmin} 1\n"
            f"      {name}_od{ell}_boxes = true :=\n"
            + _emit_box_chain("checkOddSpinBoxesBiQ2_cons", "checkOddSpinBoxesBiQ2_nil", b_names, indent=2) + "\n"
        )
        od_spin_thms.append(st)

    n_od = len(od_spin_thms)
    od_match = [
        f"private theorem {name}_odd_ok :",
        f"    checkOddContinuumBiQ2 {S_ref} {L} {sq_ref} {name}_pPos {name}_pNeg",
        f"      {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {p0N} {Dp} {name}_oddSpins = true := by",
        f"  refine checkOddContinuumBiQ2_of_spins (by decide) fun ℓ hℓ => ?_",
        f"  match ℓ with",
    ]
    for ell, st in enumerate(od_spin_thms):
        od_match.append(f"  | {ell} => exact {st}")
    od_match.append(f"  | _ + {n_od} => simp [{name}_oddSpins] at hℓ\n")
    out.append("\n".join(od_match))

    # Master theorem
    thm_name = "not_isingMixedODE_on_rect_bi_quad2_halfpole" if use_hp else "not_isingMixedODE_on_rect_bi_quad2"
    hp_args = f" {pE_s} {pS_s}" if use_hp else ""
    out.append(
        f"theorem {name}_excluded.{{u, v}} {{ds de : ℝ}}\n"
        f"    (hs0 : ({sLoN} : ℝ) / {Dr} ≤ ds) (hs1 : ds ≤ ({sHiN} : ℝ) / {Dr})\n"
        f"    (he0 : ({eLoN} : ℝ) / {Dr} ≤ de) (he1 : de ≤ ({eHiN} : ℝ) / {Dr}) :\n"
        f"    ¬ isingMixedODE.{{u, v}} {L} (by decide) ds de := by\n"
        f"  have hδ0M : {name}_δ0I.Mem {S_ref}\n"
        f"      ((({eLoN} + {eHiN} - ({sLoN} + {sHiN}) : ℤ) : ℝ) / ((2 * {Dr} : ℕ) : ℝ)) :=\n"
        f"    SInterval.mem_ofRat (by decide) _ (by decide)\n"
        f"  have hhδM : {name}_hδI.Mem {S_ref}\n"
        f"      ((({eHiN} - {eLoN} + ({sHiN} - {sLoN}) : ℤ) : ℝ) / ((2 * {Dr} : ℕ) : ℝ)) :=\n"
        f"    SInterval.mem_ofRat (by decide) _ (by decide)\n"
        f"  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM {rtay_enc} {name}_pmT_ok\n"
        f"  have hst := checkStripC3_encloses (by decide) hδ0M hhδM {rtay_enc} {name}_strip_ok\n"
        f"  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst {name}_ddT_ok\n"
        f"  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT {name}_rpT_ok\n"
        f"  exact {thm_name} {S_ref} {L} {M} (by decide) (by decide)\n"
        f"    {sq_mem} {rt_val}\n"
        f"    {plan['D_alpha']} (by decide) {name}_alpha {eq_ref} {name}_pmT {name}_rpT\n"
        f"    {name}_m11 {name}_m12 {name}_m22 {name}_pPos {name}_pNeg\n"
        f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr} (by decide) (by decide) (by decide)\n"
        f"    ({wStart}) {wEnd} {p0N} {Dw} {Dp} {name}_ws\n"
        f"    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl\n"
        f"    {Keps} {Ksig} {nS} {nE}{hp_args} {name}_evenSpins {name}_oddSpins\n"
        f"    {eq_enc} hpmT hrpT {name}_mat_ok {name}_psi_ok\n"
        f"    {name}_coneE_ok {name}_coneP_ok {name}_coneN_ok {name}_id_ok\n"
        f"    {name}_iso_ok {name}_even_ok {name}_odd_ok\n"
        f"    (by push_cast; exact hs0) (by push_cast; exact hs1)\n"
        f"    (by push_cast; exact he0) (by push_cast; exact he1)\n"
    )
    return "\n".join(out)
