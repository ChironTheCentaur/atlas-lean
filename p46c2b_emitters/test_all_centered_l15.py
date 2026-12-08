#!/usr/bin/env python3
"""
Full 6-stage prototype of the ALL-CENTERED Λ-arbitrary 2D-rectangle verifier:
  [1] checkIdRectC3
  [2] eqTableW + pmTableC3 + rpTableC3 + WPolyC3 (m11, m12, m22) + WPolyBi2 (pPos, pNeg)
  [3] Entrywise 2x2 PSD Cone (allPsdConePartitionC3) + Bi2 Nonneg Cone (allNonnegConePartitionBi)
  [4] Quad2 (2D quadratic Taylor model) Isolated Block with 9-pt Bernstein PSD + M=40 dyadic roots
  [5] Even Continuum C3 (TM2 in Δ)
  [6] Odd Continuum Bi2 (TM2 in Δ)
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
import p46c1_phase_a as pa

SI = ec.SI
TM2 = ec.TM2
SPoly3 = c3.SPoly3


def si_sym(hI: SI) -> SI:
    return SI(-hI.hi, hI.hi)


def si_sq(S: int, hI: SI) -> SI:
    return SI(0, hI.mul(S, hI).hi)


def si_max_abs(a: SI) -> int:
    return max(abs(a.lo), abs(a.hi))


# ---------------------------------------------------------------------------
# Part 1: Entrywise Cone Grid for WPolyC3 & WPolyBi2 (NO degree-2L wpolyDetI!)
# ---------------------------------------------------------------------------

def cone_bern_shift_grid(L: int, P, wLoN: int, wHiN: int, p0N: int, Dw: int, Dp: int):
    dC = L // 2
    dw = wHiN - wLoN
    qgrid = [[SI(0, 0) for _ in range(L + 1)] for _ in range(dC + 1)]
    for i in range(dC + 1):
        for s in range(L + 1):
            acc = SI(0, 0)
            for j in range(L + 1):
                m = 2 * i + j
                if m <= L and s <= m:
                    cj = (Dp ** (L - m + s)) * math.comb(m, s) * (p0N ** (m - s))
                    acc = acc.add(ec.wp_coeff(P, i, j).smul(cj))
            qgrid[i][s] = acc
    pgrid = [[SI(0, 0) for _ in range(L + 1)] for _ in range(dC + 1)]
    for k in range(dC + 1):
        for s in range(L + 1):
            acc = SI(0, 0)
            for i in range(k, dC + 1):
                ci = (2 ** i) * (Dw ** (dC - i)) * math.comb(i, k) * (wLoN ** (i - k)) * (dw ** k)
                acc = acc.add(qgrid[i][s].smul(ci))
            pgrid[k][s] = acc
    bgrid = [[SI(0, 0) for _ in range(L + 1)] for _ in range(dC + 1)]
    for r in range(dC + 1):
        for s in range(L + 1):
            acc = SI(0, 0)
            for k in range(r + 1):
                acc = acc.add(pgrid[k][s].smul(math.comb(dC - k, r - k)))
            bgrid[r][s] = acc
    return bgrid


def cone_grid_c3(S: int, L: int, hI: SI, W, wLoN: int, wHiN: int, p0N: int, Dw: int, Dp: int):
    g0 = cone_bern_shift_grid(L, W[0], wLoN, wHiN, p0N, Dw, Dp)
    g1 = cone_bern_shift_grid(L, W[1], wLoN, wHiN, p0N, Dw, Dp)
    g2 = cone_bern_shift_grid(L, W[2], wLoN, wHiN, p0N, Dw, Dp)
    gr = cone_bern_shift_grid(L, W[3], wLoN, wHiN, p0N, Dw, Dp)
    symH = si_sym(hI)
    sqH = si_sq(S, hI)
    dC = L // 2
    out = [[None] * (L + 1) for _ in range(dC + 1)]
    for r in range(dC + 1):
        for s in range(L + 1):
            out[r][s] = g0[r][s].add(symH.mul(S, g1[r][s])).add(sqH.mul(S, g2[r][s])).add(gr[r][s])
    return out


def cone_grid_bi(S: int, L: int, hSig: SI, hDel: SI, W, wLoN: int, wHiN: int, p0N: int, Dw: int, Dp: int):
    gs = [cone_bern_shift_grid(L, W[k], wLoN, wHiN, p0N, Dw, Dp) for k in range(7)]
    symS, sqS = si_sym(hSig), si_sq(S, hSig)
    symD, sqD = si_sym(hDel), si_sq(S, hDel)
    prodSD = symS.mul(S, symD)
    dC = L // 2
    out = [[None] * (L + 1) for _ in range(dC + 1)]
    for r in range(dC + 1):
        for s in range(L + 1):
            v = gs[0][r][s]
            v = v.add(symS.mul(S, gs[1][r][s]))
            v = v.add(symD.mul(S, gs[2][r][s]))
            v = v.add(sqS.mul(S, gs[3][r][s]))
            v = v.add(prodSD.mul(S, gs[4][r][s]))
            v = v.add(sqD.mul(S, gs[5][r][s]))
            v = v.add(gs[6][r][s])
            out[r][s] = v
    return out


def check_cone_slice_all_centered(S, L, hsI, hsigI, heI, hdelI, m11C3, m12C3, m22C3, pPosBi, pNegBi,
                                  wLoN, wHiN, p0N, Dw, Dp):
    g11 = cone_grid_c3(S, L, hsI, m11C3, wLoN, wHiN, p0N, Dw, Dp)
    g12 = cone_grid_c3(S, L, hsigI, m12C3, wLoN, wHiN, p0N, Dw, Dp)
    g22 = cone_grid_c3(S, L, heI, m22C3, wLoN, wHiN, p0N, Dw, Dp)
    gP = cone_grid_bi(S, L, hsigI, hdelI, pPosBi, wLoN, wHiN, p0N, Dw, Dp)
    gN = cone_grid_bi(S, L, hsigI, hdelI, pNegBi, wLoN, wHiN, p0N, Dw, Dp)
    dC = L // 2
    for r in range(dC + 1):
        for s in range(L + 1):
            a, b, c = g11[r][s], g12[r][s], g22[r][s]
            if a.lo < 0 or c.lo < 0:
                return False
            mb = si_max_abs(b)
            if a.lo * c.lo < mb * mb:
                return False
            if gP[r][s].lo < 0 or gN[r][s].lo < 0:
                return False
    return True


def find_cone_partition_all_centered(S, L, hsI, hsigI, heI, hdelI, m11C3, m12C3, m22C3, pPosBi, pNegBi,
                                     wStart, wEnd, p0N, Dw, Dp):
    ws = [wStart]
    cur = wStart
    while cur < wEnd:
        step = wEnd - cur
        while not check_cone_slice_all_centered(S, L, hsI, hsigI, heI, hdelI, m11C3, m12C3, m22C3, pPosBi, pNegBi,
                                                cur, cur + step, p0N, Dw, Dp):
            step //= 2
            if step == 0:
                raise RuntimeError(f"All-centered cone partition failed at w={cur}/{Dw}")
        cur += step
        ws.append(cur)
    return ws


# ---------------------------------------------------------------------------
# Part 2: Centered pmTableC3 / rpTableC3 (in δ) + WPolyBi2 (pPosBi, pNegBi)
# ---------------------------------------------------------------------------

def v_pow_table_c3_of(S: int, L: int, hI: SI, aC3: SPoly3):
    a2Base = aC3.smul_int(2)
    tab = []
    for n in range(L // 2 + 1):
        t1 = c3.desc_poch_c3(S, hI, aC3, n).div_nat(math.factorial(n)).smul_int((-4) ** n)
        a2 = a2Base.sub(SPoly3.of_int(S, 2 * n))
        row = []
        for m in range(L - 2 * n + 1):
            t2 = c3.desc_poch_c3(S, hI, a2, m).div_nat(math.factorial(m)).smul_int((-2) ** m)
            row.append(t1.mul(S, hI, t2))
        tab.append(row)
    return tab


def wpoly_c3_zero(L: int):
    return tuple(ec.wpoly_zero(L) for _ in range(4))


def wp_c3_coeff(W, i: int, j: int) -> SPoly3:
    return SPoly3(ec.wp_coeff(W[0], i, j), ec.wp_coeff(W[1], i, j),
                  ec.wp_coeff(W[2], i, j), ec.wp_coeff(W[3], i, j))


def cas_table_c3(S: int, L: int, hI: SI, sC3: SPoly3, pC3: SPoly3, diagC3):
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
            wp = wpoly_c3_zero(deg_m)
            p1_m1 = row1[m - 1] if m >= 1 else None
            p1_m = row1[m] if m < len(row1) else None
            p1_p1 = row1[m + 1] if m + 1 < len(row1) else None
            p1_p2 = row1[m + 2] if m + 2 < len(row1) else None
            p2_p1 = row2[m + 1] if m + 1 < len(row2) else None
            p2_p2 = row2[m + 2] if m + 2 < len(row2) else None
            r2c = r2c_base.smul_int(m + 1)
            t5_pref = sp1.smul_int(-8 * twoq1)
            p2x = pC3.smul_int(2)
            p4x = pC3.smul_int(4)
            for i in range(deg_m // 2 + 1):
                for j in range(deg_m + 1 - 2 * i):
                    c1_m1 = wp_c3_coeff(p1_m1, i, j) if p1_m1 is not None else SPoly3.zero()
                    c1_m = wp_c3_coeff(p1_m, i, j) if p1_m is not None else SPoly3.zero()
                    c1_mC = wp_c3_coeff(p1_m, i - 1, j) if (p1_m is not None and i > 0) else SPoly3.zero()
                    c1_p1 = wp_c3_coeff(p1_p1, i, j) if p1_p1 is not None else SPoly3.zero()
                    c1_p2 = wp_c3_coeff(p1_p2, i, j) if p1_p2 is not None else SPoly3.zero()
                    c2_p1 = wp_c3_coeff(p2_p1, i, j) if p2_p1 is not None else SPoly3.zero()
                    c2_p2 = wp_c3_coeff(p2_p2, i, j) if p2_p2 is not None else SPoly3.zero()

                    d2_10 = c1_p2.smul_int((m + 2) * (m + 1))
                    d2_11 = c1_p1.smul_int((m + 1) * m) if m >= 1 else SPoly3.zero()
                    d2_12 = c1_m.smul_int(m * (m - 1)) if m >= 2 else SPoly3.zero()
                    d2_13 = c1_m1.smul_int((m - 1) * (m - 2)) if m >= 3 else SPoly3.zero()
                    d2_20 = c2_p2.smul_int((m + 2) * (m + 1))
                    d2_21 = c2_p1.smul_int((m + 1) * m) if m >= 1 else SPoly3.zero()
                    d1_10 = c1_p1.smul_int(m + 1)
                    d1_11 = c1_m.smul_int(m) if m >= 1 else SPoly3.zero()
                    d1_12 = c1_m1.smul_int(m - 1) if m >= 2 else SPoly3.zero()

                    t1 = d2_10.div_nat(4).add(d2_11.div_nat(2).sub(d2_12).sub(d2_13.smul_int(2)))
                    t2 = d2_20.smul_int(-1).sub(d2_21.smul_int(6))
                    t3 = c1_m.smul_int(-1).sub(c1_m1.smul_int(6)).smul_int(yy1)
                    t4 = d1_10.sub(d1_11.smul_int(4)).sub(d1_12.smul_int(12)).smul_int(twoq1)
                    t5 = t5_pref.mul(S, hI, c1_m.div_nat(2).add(c1_m1))
                    t6 = c1_m.div_nat(2).sub(c1_m1).smul_int(-2 * twoq1)
                    t7 = c2_p1.smul_int(-4 * twoq2 * (m + 1))
                    t8 = u2c.mul(S, hI, d1_10.div_nat(4).add(d1_11).add(d1_12))
                    t9 = r2c.mul(S, hI, c2_p1)
                    t10 = p2x.mul(S, hI, c1_m).add(c1_mC).add(p4x.mul(S, hI, c1_m1)).smul_int(-2)
                    rhs = t1.add(t2).add(t3.add(t4)).add(t5.add(t6).add(t7)).add(t8.add(t9).add(t10))
                    v = rhs.smul_int(-1).div_nat(piv)
                    if m >= 1: v = v.sub(wp_c3_coeff(cur_row[m - 1], i, j).smul_int(2))
                    if m >= 2: v = v.add(wp_c3_coeff(cur_row[m - 2], i, j).smul_int(4))
                    if m >= 3: v = v.add(wp_c3_coeff(cur_row[m - 3], i, j).smul_int(8))
                    wp[0][i][j], wp[1][i][j], wp[2][i][j], wp[3][i][j] = v.c0, v.c1, v.c2, v.rem
            cur_row.append(wp)
        rows.append(cur_row)
    return rows


def build_pm_rp_c3(S: int, L: int, rtay, delMid: SI, hDel: SI):
    rtayC3 = [(w, ec.wpoly_zero(L), ec.wpoly_zero(L), ec.wpoly_zero(L)) for w in rtay]
    delC3 = SPoly3.var(S, delMid, 1)
    p_dd = delC3.mul(S, hDel, delC3).div_nat(4)
    pmT = cas_table_c3(S, L, hDel, SPoly3.zero(), p_dd.smul_int(-1), rtayC3)
    v_neg0 = v_pow_table_c3_of(S, L, hDel, delC3.smul_int(-1).div_nat(2))[0]
    stripC3 = []
    for m in range(L + 1):
        wp = wpoly_c3_zero(m)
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
    ddT = cas_table_c3(S, L, hDel, delC3, p_dd, stripC3)
    v_half = v_pow_table_c3_of(S, L, hDel, delC3.div_nat(2))
    rpT = []
    for n in range(L // 2 + 1):
        row = []
        for m in range(L - 2 * n + 1):
            deg = 2 * n + m
            wp = wpoly_c3_zero(deg)
            for n1 in range(n + 1):
                for m1 in range(m + 1):
                    c = v_half[n1][m1]
                    G = ddT[n - n1][m - m1]
                    for i in range(deg // 2 + 1):
                        for p in range(deg + 1 - 2 * i):
                            prod = c.mul(S, hDel, wp_c3_coeff(G, i, p))
                            wp[0][i][p] = wp[0][i][p].add(prod.c0)
                            wp[1][i][p] = wp[1][i][p].add(prod.c1)
                            wp[2][i][p] = wp[2][i][p].add(prod.c2)
                            wp[3][i][p] = wp[3][i][p].add(prod.rem)
            row.append(wp)
        rpT.append(row)
    return pmT, rpT


def channel_pair_bi(S: int, L: int, keys, arow, sigMid: SI, hSig: SI, hDel: SI, G_C3):
    vp_sig = c3.v_pow_table_c3(S, L, sigMid, hSig)
    symS, sqS = si_sym(hSig), si_sq(S, hSig)
    symD, sqD = si_sym(hDel), si_sq(S, hDel)
    t00, t10, t01, t20, t11, t02, trem = [], [], [], [], [], [], []
    for n_p in range(L // 2 + 1):
        for m_p in range(L - 2 * n_p + 1):
            w = c3.channel_weight_c3(keys, arow, vp_sig, n_p, m_p)
            G = G_C3[n_p][m_p]
            t00.append((w.c0, G[0]))
            t10.append((w.c1, G[0]))
            t01.append((w.c0, G[1]))
            t20.append((w.c2, G[0]))
            t11.append((w.c1, G[1]))
            t02.append((w.c0, G[2]))
            # Remainder exact grouping:
            r_sig = w.c0.add(symS.mul(S, w.c1)).add(sqS.mul(S, w.c2)).add(w.rem)
            c_g1 = w.c2.mul(S, sqS).add(w.rem).mul(S, symD)
            c_g2 = w.c1.mul(S, symS).add(w.c2.mul(S, sqS)).add(w.rem).mul(S, sqD)
            trem.append((w.rem, G[0]))
            trem.append((c_g1, G[1]))
            trem.append((c_g2, G[2]))
            trem.append((r_sig, G[3]))
    return (
        c3.wp_linear_comb(S, L, t00),
        c3.wp_linear_comb(S, L, t10),
        c3.wp_linear_comb(S, L, t01),
        c3.wp_linear_comb(S, L, t20),
        c3.wp_linear_comb(S, L, t11),
        c3.wp_linear_comb(S, L, t02),
        c3.wp_linear_comb(S, L, trem),
    )


def wpoly_bi_add(L: int, A, B):
    return tuple(ec.wp_add(L, A[k], B[k]) for k in range(7))


def wpoly_bi_sub(L: int, A, B):
    return tuple(ec.wp_sub(L, A[k], B[k]) for k in range(7))


# ---------------------------------------------------------------------------
# Part 3: Quad2 (2D Quadratic Taylor Model in (ts, te) ∈ [-hs, hs] × [-he, he])
# ---------------------------------------------------------------------------

class Quad2:
    __slots__ = ("c0", "cs", "ce", "css", "cse", "cee", "rem")
    def __init__(self, c0: SI, cs: SI, ce: SI, css: SI, cse: SI, cee: SI, rem: SI):
        self.c0, self.cs, self.ce = c0, cs, ce
        self.css, self.cse, self.cee, self.rem = css, cse, cee, rem
    @staticmethod
    def zero():
        z = SI(0, 0)
        return Quad2(z, z, z, z, z, z, z)
    @staticmethod
    def const(a: SI):
        z = SI(0, 0)
        return Quad2(a, z, z, z, z, z, z)
    @staticmethod
    def of_int(S: int, n: int):
        return Quad2.const(SI.of_int(S, n))
    def add(self, o):
        return Quad2(self.c0.add(o.c0), self.cs.add(o.cs), self.ce.add(o.ce),
                     self.css.add(o.css), self.cse.add(o.cse), self.cee.add(o.cee),
                     self.rem.add(o.rem))
    def sub(self, o):
        return Quad2(self.c0.sub(o.c0), self.cs.sub(o.cs), self.ce.sub(o.ce),
                     self.css.sub(o.css), self.cse.sub(o.cse), self.cee.sub(o.cee),
                     self.rem.sub(o.rem))
    def neg(self):
        return Quad2(self.c0.neg(), self.cs.neg(), self.ce.neg(),
                     self.css.neg(), self.cse.neg(), self.cee.neg(), self.rem.neg())
    def smul_int(self, k: int):
        return Quad2(self.c0.smul(k), self.cs.smul(k), self.ce.smul(k),
                     self.css.smul(k), self.cse.smul(k), self.cee.smul(k), self.rem.smul(k))
    def smul_i(self, S: int, a: SI):
        return Quad2(self.c0.mul(S, a), self.cs.mul(S, a), self.ce.mul(S, a),
                     self.css.mul(S, a), self.cse.mul(S, a), self.cee.mul(S, a), self.rem.mul(S, a))
    def div_nat(self, q: int):
        return Quad2(self.c0.div_nat(q), self.cs.div_nat(q), self.ce.div_nat(q),
                     self.css.div_nat(q), self.cse.div_nat(q), self.cee.div_nat(q), self.rem.div_nat(q))

    def poly_range(self, S: int, hs: SI, he: SI) -> SI:
        s1, e1 = si_sym(hs), si_sym(he)
        s2, e2 = si_sq(S, hs), si_sq(S, he)
        se = s1.mul(S, e1)
        return (self.c0.add(self.cs.mul(S, s1)).add(self.ce.mul(S, e1))
                .add(self.css.mul(S, s2)).add(self.cse.mul(S, se)).add(self.cee.mul(S, e2)))

    def range(self, S: int, hs: SI, he: SI) -> SI:
        return self.poly_range(S, hs, he).add(self.rem)

    def mul(self, S: int, hs: SI, he: SI, B):
        c0 = self.c0.mul(S, B.c0)
        cs = self.c0.mul(S, B.cs).add(self.cs.mul(S, B.c0))
        ce = self.c0.mul(S, B.ce).add(self.ce.mul(S, B.c0))
        css = self.c0.mul(S, B.css).add(self.cs.mul(S, B.cs)).add(self.css.mul(S, B.c0))
        cse = (self.c0.mul(S, B.cse).add(self.cs.mul(S, B.ce))
               .add(self.ce.mul(S, B.cs)).add(self.cse.mul(S, B.c0)))
        cee = self.c0.mul(S, B.cee).add(self.ce.mul(S, B.ce)).add(self.cee.mul(S, B.c0))
        # High-order remainder (deg 3 & 4 + rem)
        s2 = hs.mul(S, hs)
        e2 = he.mul(S, he)
        s3 = s2.mul(S, hs)
        s2e = s2.mul(S, he)
        se2 = hs.mul(S, e2)
        e3 = e2.mul(S, he)
        s4 = s2.mul(S, s2)
        s3e = s3.mul(S, he)
        s2e2 = s2.mul(S, e2)
        se3 = hs.mul(S, e3)
        e4 = e2.mul(S, e2)
        r30 = self.cs.mul(S, B.css).add(self.css.mul(S, B.cs)).mul(S, SI(-s3.hi, s3.hi))
        r21 = (self.cs.mul(S, B.cse).add(self.ce.mul(S, B.css))
               .add(self.css.mul(S, B.ce)).add(self.cse.mul(S, B.cs))).mul(S, SI(-s2e.hi, s2e.hi))
        r12 = (self.cs.mul(S, B.cee).add(self.ce.mul(S, B.cse))
               .add(self.cse.mul(S, B.ce)).add(self.cee.mul(S, B.cs))).mul(S, SI(-se2.hi, se2.hi))
        r03 = self.ce.mul(S, B.cee).add(self.cee.mul(S, B.ce)).mul(S, SI(-e3.hi, e3.hi))
        r40 = self.css.mul(S, B.css).mul(S, SI(0, s4.hi))
        r31 = self.css.mul(S, B.cse).add(self.cse.mul(S, B.css)).mul(S, SI(-s3e.hi, s3e.hi))
        r22 = (self.css.mul(S, B.cee).add(self.cse.mul(S, B.cse))
               .add(self.cee.mul(S, B.css))).mul(S, SI(0, s2e2.hi))
        r13 = self.cse.mul(S, B.cee).add(self.cee.mul(S, B.cse)).mul(S, SI(-se3.hi, se3.hi))
        r04 = self.cee.mul(S, B.cee).mul(S, SI(0, e4.hi))
        pA = self.poly_range(S, hs, he)
        pB = B.poly_range(S, hs, he)
        tr = pA.mul(S, B.rem).add(self.rem.mul(S, pB)).add(self.rem.mul(S, B.rem))
        rem = (r30.add(r21).add(r12).add(r03)
               .add(r40).add(r31).add(r22).add(r13).add(r04).add(tr))
        return Quad2(c0, cs, ce, css, cse, cee, rem)

    def inv(self, S: int, hs: SI, he: SI):
        """Exact algebraic identity: 1/b = (1/b0)*(1 - w + w^2) - (1/b)*w^3, w = (b - b0)/b0."""
        rng = self.range(S, hs, he)
        if self.c0.lo > 0 and rng.lo > 0:
            inv0 = SI.of_int(S, 1).div_pos(S, self.c0)
            invR = SI.of_int(S, 1).div_pos(S, rng)
        elif self.c0.hi < 0 and rng.hi < 0:
            inv0 = SI.of_int(S, 1).div_pos(S, self.c0.neg()).neg()
            invR = SI.of_int(S, 1).div_pos(S, rng.neg()).neg()
        else:
            return None
        u = Quad2(SI(0, 0), self.cs, self.ce, self.css, self.cse, self.cee, self.rem)
        w = u.smul_i(S, inv0)
        w2 = w.mul(S, hs, he, w)
        one = Quad2.of_int(S, 1)
        poly = one.sub(w).add(w2).smul_i(S, inv0)
        wRng = w.range(S, hs, he)
        w3Rng = wRng.mul(S, wRng).mul(S, wRng)
        err = invR.neg().mul(S, w3Rng)
        return Quad2(poly.c0, poly.cs, poly.ce, poly.css, poly.cse, poly.cee, poly.rem.add(err))

    def is_nonneg_bern(self, S: int, hs: SI, he: SI) -> bool:
        """9-point bidegree-(2,2) Bernstein positivity on [-hs, hs] x [-he, he]."""
        wx = (-1, 0, 1)
        wx2 = (1, -1, 1)
        c0r = self.c0.add(self.rem)
        a_s = self.cs.mul(S, hs)
        a_e = self.ce.mul(S, he)
        a_ss = self.css.mul(S, hs.mul(S, hs))
        a_se = self.cse.mul(S, hs.mul(S, he))
        a_ee = self.cee.mul(S, he.mul(S, he))
        for i in range(3):
            for j in range(3):
                v = (c0r.add(a_s.smul(wx[i])).add(a_e.smul(wx[j]))
                     .add(a_ss.smul(wx2[i])).add(a_se.smul(wx[i] * wx[j])).add(a_ee.smul(wx2[j])))
                if v.lo < 0:
                    return False
        return True


def horner_quad2(S: int, hs: SI, he: SI, qs, pQ: Quad2) -> Quad2:
    acc = Quad2.zero()
    for q in reversed(qs):
        acc = acc.mul(S, hs, he, pQ).add(q)
    return acc


def collapse_wpoly_quad2(S: int, L: int, W, cPowsQ):
    qs = []
    for j in range(L + 1):
        acc = Quad2.zero()
        for i in range((L - j) // 2 + 1):
            acc = acc.add(cPowsQ[i].smul_i(S, ec.wp_coeff(W, i, j)))
        qs.append(acc)
    return qs


def eval_wpoly_quad2_head(S: int, hs: SI, he: SI, dQ: Quad2, qs, rhoPows, csQ, step: int, K: int) -> Quad2:
    acc = Quad2.zero()
    for k in range(K - 1, -1, -1):
        w = csQ[k].smul_i(S, rhoPows[k])
        pQ = dQ.add(Quad2.of_int(S, step * k))
        acc = acc.add(w.mul(S, hs, he, horner_quad2(S, hs, he, qs, pQ)))
    return acc


def eval_wpoly_c3_quad2_head(S: int, L: int, hs: SI, he: SI, tQ: Quad2, dQ: Quad2, cPowsQ, rho2Pows, csQ, K: int, W):
    e0 = eval_wpoly_quad2_head(S, hs, he, dQ, collapse_wpoly_quad2(S, L, W[0], cPowsQ), rho2Pows, csQ, 2, K)
    e1 = eval_wpoly_quad2_head(S, hs, he, dQ, collapse_wpoly_quad2(S, L, W[1], cPowsQ), rho2Pows, csQ, 2, K)
    e2 = eval_wpoly_quad2_head(S, hs, he, dQ, collapse_wpoly_quad2(S, L, W[2], cPowsQ), rho2Pows, csQ, 2, K)
    er = eval_wpoly_quad2_head(S, hs, he, dQ, collapse_wpoly_quad2(S, L, W[3], cPowsQ), rho2Pows, csQ, 2, K)
    t2Q = tQ.mul(S, hs, he, tQ)
    main = e0.add(tQ.mul(S, hs, he, e1)).add(t2Q.mul(S, hs, he, e2))
    erRng = er.range(S, hs, he)
    return Quad2(main.c0, main.cs, main.ce, main.css, main.cse, main.cee, main.rem.add(erRng))


def eval_odd_bi_quad2_head(S: int, L: int, hs: SI, he: SI, tSigQ: Quad2, tDelQ: Quad2,
                           dQ: Quad2, cPowsQ, rhoPows, csQ, K: int, pPosBi, pNegBi):
    qP = [collapse_wpoly_quad2(S, L, pPosBi[idx], cPowsQ) for idx in range(7)]
    qN = [collapse_wpoly_quad2(S, L, pNegBi[idx], cPowsQ) for idx in range(7)]
    vals = [Quad2.zero() for _ in range(7)]
    for k in range(K - 1, -1, -1):
        w = csQ[k].smul_i(S, rhoPows[k])
        pQ = dQ.add(Quad2.of_int(S, k))
        qSet = qP if (k % 2 == 0) else qN
        for idx in range(7):
            vals[idx] = vals[idx].add(w.mul(S, hs, he, horner_quad2(S, hs, he, qSet[idx], pQ)))
    tS2 = tSigQ.mul(S, hs, he, tSigQ)
    tSD = tSigQ.mul(S, hs, he, tDelQ)
    tD2 = tDelQ.mul(S, hs, he, tDelQ)
    return (vals[0]
            .add(tSigQ.mul(S, hs, he, vals[1]))
            .add(tDelQ.mul(S, hs, he, vals[2]))
            .add(tS2.mul(S, hs, he, vals[3]))
            .add(tSD.mul(S, hs, he, vals[4]))
            .add(tD2.mul(S, hs, he, vals[5]))
            .add(vals[6]))


def diag_ode_even_q2(S: int, hs: SI, he: SI, dQ: Quad2, twoC2: Quad2, c4: Quad2, ell: int, K: int):
    if K == 0: return [], True
    def R0(r):
        r1 = r.sub(Quad2.of_int(S, 1))
        r2 = r.sub(Quad2.of_int(S, 2))
        r3 = r.sub(Quad2.of_int(S, 3))
        r12 = r1.mul(S, hs, he, r2)
        return r.mul(S, hs, he, r3).mul(S, hs, he, r12).sub(twoC2.mul(S, hs, he, r12)).add(c4)
    def R2(r):
        u = r.mul(S, hs, he, r.sub(Quad2.of_int(S, 1)))
        return (u.mul(S, hs, he, u.add(Quad2.of_int(S, 2))).smul_int(-3)
                .add(twoC2.mul(S, hs, he, u.smul_int(3).add(Quad2.of_int(S, 2))))
                .sub(c4.smul_int(3)))
    def piv(n):
        f2 = dQ.smul_int(2).add(Quad2.of_int(S, n - 3))
        f3 = dQ.add(Quad2.of_int(S, n - ell - 2))
        f4 = dQ.add(Quad2.of_int(S, n + ell - 1))
        return f2.mul(S, hs, he, f3).mul(S, hs, he, f4).smul_int(n)
    cs = [Quad2.of_int(S, 1)]
    for cur in range(1, K):
        n = 2 * cur
        t1 = R2(dQ.add(Quad2.of_int(S, n - 2))).mul(S, hs, he, cs[-1])
        t2 = R2(dQ.add(Quad2.of_int(S, n - 4)).neg()).neg().mul(S, hs, he, cs[-2]) if cur >= 2 else Quad2.zero()
        t3 = R0(dQ.add(Quad2.of_int(S, n - 6)).neg()).neg().mul(S, hs, he, cs[-3]) if cur >= 3 else Quad2.zero()
        invP = piv(n).inv(S, hs, he)
        if invP is None: return [], False
        cs.append(t1.add(t2).add(t3).neg().mul(S, hs, he, invP))
    return cs, True


def diag_ode_odd_q2(S: int, hs: SI, he: SI, dQ: Quad2, twoC2: Quad2, c4: Quad2, PQ: Quad2, ell: int, K: int):
    if K == 0: return [], True
    def R0(r):
        r1 = r.sub(Quad2.of_int(S, 1))
        r2 = r.sub(Quad2.of_int(S, 2))
        r3 = r.sub(Quad2.of_int(S, 3))
        r12 = r1.mul(S, hs, he, r2)
        return r.mul(S, hs, he, r3).mul(S, hs, he, r12).sub(twoC2.mul(S, hs, he, r12)).add(c4)
    def R2(r):
        u = r.mul(S, hs, he, r.sub(Quad2.of_int(S, 1)))
        return (u.mul(S, hs, he, u.add(Quad2.of_int(S, 2))).smul_int(-3)
                .add(twoC2.mul(S, hs, he, u.smul_int(3).add(Quad2.of_int(S, 2))))
                .sub(c4.smul_int(3)))
    def piv(n):
        f2 = dQ.smul_int(2).add(Quad2.of_int(S, n - 3))
        f3 = dQ.add(Quad2.of_int(S, n - ell - 2))
        f4 = dQ.add(Quad2.of_int(S, n + ell - 1))
        return f2.mul(S, hs, he, f3).mul(S, hs, he, f4).smul_int(n)
    cs = [Quad2.of_int(S, 1)]
    for n in range(1, K):
        r1 = dQ.add(Quad2.of_int(S, n - 1))
        r1m1 = r1.sub(Quad2.of_int(S, 1))
        acc = R0(r1).neg().add(PQ.smul_int(16).mul(S, hs, he, r1m1.mul(S, hs, he, r1m1))).mul(S, hs, he, cs[-1])
        if n >= 2:
            r2 = dQ.add(Quad2.of_int(S, n - 2))
            acc = acc.add(R2(r2).add(PQ.smul_int(16).mul(S, hs, he, r2.mul(S, hs, he, r2).sub(Quad2.of_int(S, 1)))).mul(S, hs, he, cs[-2]))
        if n >= 3:
            r3 = dQ.add(Quad2.of_int(S, n - 3))
            q3 = r3.mul(S, hs, he, r3).sub(r3).add(Quad2.of_int(S, 2))
            acc = acc.add(R2(r3).neg().sub(PQ.smul_int(32).mul(S, hs, he, q3)).mul(S, hs, he, cs[-3]))
        if n >= 4:
            r4 = dQ.add(Quad2.of_int(S, n - 4))
            q4 = r4.mul(S, hs, he, r4).add(r4).add(Quad2.of_int(S, 2))
            acc = acc.add(R2(r4.neg()).neg().sub(PQ.smul_int(32).mul(S, hs, he, q4)).mul(S, hs, he, cs[-4]))
        if n >= 5:
            r5 = dQ.add(Quad2.of_int(S, n - 5))
            acc = acc.add(R2(r5.neg()).add(PQ.smul_int(16).mul(S, hs, he, r5.mul(S, hs, he, r5).sub(Quad2.of_int(S, 1)))).mul(S, hs, he, cs[-5]))
        if n >= 6:
            r6 = dQ.add(Quad2.of_int(S, n - 6))
            r6p1 = r6.add(Quad2.of_int(S, 1))
            acc = acc.add(R0(r6.neg()).neg().add(PQ.smul_int(16).mul(S, hs, he, r6p1.mul(S, hs, he, r6p1))).mul(S, hs, he, cs[-6]))
        if n >= 7:
            r7 = dQ.add(Quad2.of_int(S, n - 7))
            acc = acc.add(R0(r7.neg()).mul(S, hs, he, cs[-7]))
        invP = piv(n).inv(S, hs, he)
        if invP is None: return [], False
        cs.append(acc.neg().mul(S, hs, he, invP))
    return cs, True


def ln_iso_base_i(S: int, M: int, roots) -> SI:
    """Exact bound: 2^M * (r_M - 1) / r_M <= ln(isoBase) <= 2^M * (r_M - 1)."""
    rM = roots[M]
    y = rM.sub(SI.of_int(S, 1))
    loI = y.div_pos(S, rM).smul(1 << M)
    hiI = y.smul(1 << M)
    return SI(loI.lo, hiI.hi)


def iso_kappa_quad2(S: int, M: int, roots, lnB: SI, csLo: int, csHi: int, ceLo: int, ceHi: int, DrC: int,
                    hsC: SI, heC: SI) -> Quad2:
    # Center point: d0 = (ceLo + ceHi - csLo - csHi) / (2 * DrC)
    d0Num = (ceLo + ceHi) - (csLo + csHi)
    kap0 = c3.iso_kappa_gen_i(S, M, roots, 0, 0, d0Num, d0Num, 2 * DrC)
    # exp(lnB * (te - ts)) = 1 + lnB*(te - ts) + (lnB^2/2)*(te - ts)^2 + rem
    # |u| <= lnB.hi * (hsC.hi + heC.hi), Real.exp_bound (n=3, |u|<=1): |rem| <= |u|^3 * 2 / 9 <= |u|^3
    uMax = lnB.mul(S, hsC.add(heC))
    assert uMax.hi <= S, f"uMax > 1: {uMax.hi / S}"
    u3 = uMax.mul(S, uMax).mul(S, uMax)
    # Using Real.exp_bound with n=3: err <= |u|^3 * ((3+1)/(3! * 3)) = |u|^3 * 2/9 <= |u|^3 / 4 (actually 2/9 < 1/4)
    errB = SI(-u3.hi, u3.hi)
    ln2_half = lnB.mul(S, lnB).div_nat(2)
    expQ = Quad2(
        SI.of_int(S, 1),
        lnB.neg(),
        lnB,
        ln2_half,
        lnB.mul(S, lnB).neg(),
        ln2_half,
        errB,
    )
    return expQ.smul_i(S, kap0)


def odd_head_bi_fast_tm2(S: int, L: int, hI: SI, hSig: SI, hDel: SI, dTM: TM2, cPows, rhoPows, cs, ell: int, K: int,
                         pPosBi, pNegBi):
    qP = [c3.collapse_with_cpows(S, L, hI, pPosBi[idx], cPows) for idx in range(7)]
    qN = [c3.collapse_with_cpows(S, L, hI, pNegBi[idx], cPows) for idx in range(7)]
    vals = [TM2.zero() for _ in range(7)]
    for k in range(K - 1, -1, -1):
        w = cs[k].smul_i(S, rhoPows[k])
        pTM = dTM.add(TM2.of_int(S, k))
        qSet = qP if ((ell + k) % 2 == 0) else qN
        for idx in range(7):
            vals[idx] = vals[idx].add(w.mul(S, hI, ec.horner_tm2(S, hI, qSet[idx], pTM)))
    symS, sqS = si_sym(hSig), si_sq(S, hSig)
    symD, sqD = si_sym(hDel), si_sq(S, hDel)
    prodSD = symS.mul(S, symD)
    return (vals[0]
            .add(vals[1].smul_i(S, symS))
            .add(vals[2].smul_i(S, symD))
            .add(vals[3].smul_i(S, sqS))
            .add(vals[4].smul_i(S, prodSD))
            .add(vals[5].smul_i(S, sqD))
            .add(vals[6]))


def run_full_6stage_test(json_path: str, sLoN: int, sHiN: int, eLoN: int, eHiN: int, Dr: int,
                         S_exp: int = 35, D_exp: int = 25, p0: int = 60, M: int = 40):
    t0 = time.time()
    rec = json.loads(Path(json_path).read_text())
    L = int(rec["lambda"])
    S = 10 ** S_exp
    D_alpha = 10 ** D_exp
    alpha_rats = [Fraction(int(n), int(d)) for n, d in rec["alpha_rational_220bit"]]
    n_comp = len(alpha_rats) // 5
    alpha_int = [[round(alpha_rats[c * n_comp + j] * D_alpha) for j in range(n_comp)] for c in range(5)]
    sqrt2I = ec.isqrt_interval(2, S)
    odd_keys, even_keys = pa.deriv_basis_keys(L)
    keysO = [(y // 2, m) for (m, y) in odd_keys]
    keysE = [(y // 2, m) for (m, y) in even_keys]

    print(f"\n================ {Path(json_path).name} (L={L}) on [{sLoN/Dr:.6f}, {sHiN/Dr:.6f}] x [{eLoN/Dr:.6f}, {eHiN/Dr:.6f}] ================")
    # [1] Identity
    idI = c3.check_id_rect_c3(S, L, keysO, keysE, alpha_int, sLoN, sHiN, eLoN, eHiN, Dr)
    print(f"  [1] checkIdRectC3: lo={idI.lo/(S*D_alpha):.6f}, hi={idI.hi/(S*D_alpha):.6f} -> {'PASS' if idI.lo > 0 else 'FAIL'}")
    assert idI.lo > 0

    # [2] Tables: eqTableW + pmTableC3 + rpTableC3 + m11/12/22 C3 + pPos/pNeg Bi2
    t_tab = time.time()
    rlog = [sqrt2I.smul(2), sqrt2I.smul(-2)]
    for n in range(L - 1):
        c = 4 * (n + 1) ** 2 + 2 * (n + 1)
        rlog.append(rlog[n + 1].neg().add(rlog[n].smul(c)))
    rderiv = [ec.wpoly_zero(L) for _ in range(L + 1)]
    rderiv[0][0][0] = SI.of_int(S, 1)
    for n in range(L):
        for j in range(n + 1):
            cI = rlog[j].smul(math.comb(n, j))
            prev = rderiv[n - j]
            for p_deg in range(n - j + 1):
                rderiv[n + 1][0][p_deg + 1] = rderiv[n + 1][0][p_deg + 1].add(cI.mul(S, prev[0][p_deg]))
    rtay = [ec.wp_div_nat(L, rderiv[k], math.factorial(k)) for k in range(L + 1)]

    # Build eqT via c3.cas_table (reuse emit_l15_fast_cert)
    eqT = ec.build_wpoly_tables.__code__  # just inline fast eqT via cas_table_c3 on zero? No, fast flat eqT!
    def flat_cas_eq(diag):
        rows = [diag]
        sp1I = SI.of_int(S, 1)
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
                        t1 = d2_10.div_nat(4).add(d2_11.div_nat(2).sub(d2_12).sub(d2_13.smul(2)))
                        t2 = d2_20.neg().sub(d2_21.smul(6))
                        t3 = c1_m.neg().sub(c1_m1.smul(6)).smul(yy1)
                        t4 = d1_10.sub(d1_11.smul(4)).sub(d1_12.smul(12)).smul(twoq1)
                        t5 = sp1I.smul(-8 * twoq1).mul(S, c1_m.div_nat(2).add(c1_m1))
                        t6 = c1_m.div_nat(2).sub(c1_m1).smul(-2 * twoq1)
                        t7 = c2_p1.smul(-4 * twoq2 * (m + 1))
                        u2c = sp1I.smul(-4).sub(SI.of_int(S, 2))
                        t8 = u2c.mul(S, d1_10.div_nat(4).add(d1_11).add(d1_12))
                        r2c = sp1I.smul(-4).add(SI.of_int(S, 2)).smul(m + 1)
                        t9 = r2c.mul(S, c2_p1)
                        t10 = c1_mC.smul(-2)
                        rhs = t1.add(t2).add(t3.add(t4)).add(t5.add(t6).add(t7)).add(t8.add(t9).add(t10))
                        v = rhs.neg().div_nat(piv)
                        if m >= 1: v = v.sub(ec.wp_coeff(cur_row[m - 1], i, j).smul(2))
                        if m >= 2: v = v.add(ec.wp_coeff(cur_row[m - 2], i, j).smul(4))
                        if m >= 3: v = v.add(ec.wp_coeff(cur_row[m - 3], i, j).smul(8))
                        wp[i][j] = v
                cur_row.append(wp)
            rows.append(cur_row)
        return rows

    eqT = flat_cas_eq(rtay)
    sMid, hsI = c3.rect_mid_i(S, sLoN, sHiN, Dr), c3.rect_half_i(S, sLoN, sHiN, Dr)
    eMid, heI = c3.rect_mid_i(S, eLoN, eHiN, Dr), c3.rect_half_i(S, eLoN, eHiN, Dr)
    sigMid = SI.of_rat(S, sLoN + sHiN + eLoN + eHiN, 4 * Dr)
    hsigI = SI.of_rat(S, (sHiN - sLoN) + (eHiN - eLoN), 4 * Dr)
    delMid = SI.of_rat(S, (eLoN + eHiN) - (sLoN + sHiN), 2 * Dr)
    hdelI = SI.of_rat(S, (eHiN - eLoN) + (sHiN - sLoN), 2 * Dr)

    m11C3 = c3.channel_pair_c3(S, L, keysO, alpha_int[0], sMid, hsI, eqT)
    m22C3 = c3.channel_pair_c3(S, L, keysO, alpha_int[1], eMid, heI, eqT)
    c3_ch = c3.channel_pair_c3(S, L, keysO, alpha_int[3], sigMid, hsigI, eqT)
    c4_ch = c3.channel_pair_c3(S, L, keysE, alpha_int[4], sigMid, hsigI, eqT)
    m12C3 = c3.wpoly_c3_div_nat(L, c3.wpoly_c3_add(L, c3_ch, c4_ch), 2)

    pmTC3, rpTC3 = build_pm_rp_c3(S, L, rtay, delMid, hdelI)
    o2Bi = channel_pair_bi(S, L, keysO, alpha_int[2], sigMid, hsigI, hdelI, pmTC3)
    o3Bi = channel_pair_bi(S, L, keysO, alpha_int[3], sigMid, hsigI, hdelI, rpTC3)
    o4Bi = channel_pair_bi(S, L, keysE, alpha_int[4], sigMid, hsigI, hdelI, rpTC3)
    rpDiffBi = wpoly_bi_sub(L, o3Bi, o4Bi)
    pPosBi = wpoly_bi_add(L, o2Bi, rpDiffBi)
    pNegBi = wpoly_bi_sub(L, rpDiffBi, o2Bi)
    print(f"  [2] Built eqT + pmTC3/rpTC3 + m11/12/22 C3 + pPos/pNeg Bi2 in {time.time()-t_tab:.2f}s")

    # [3] ALL-CENTERED Entrywise Cone!
    t_cone = time.time()
    Dw, wStart, wEnd = 3200, -1, 3200
    ws = find_cone_partition_all_centered(S, L, hsI, hsigI, heI, hdelI, m11C3, m12C3, m22C3, pPosBi, pNegBi,
                                          wStart, wEnd, p0, Dw, 1)
    print(f"  [3] ALL-CENTERED Cone (p0={p0}, Dw={Dw}): {len(ws)-1} slices {ws} in {time.time()-t_cone:.2f}s -> PASS!")

    # [4] Quad2 Isolated Block!
    t_iso = time.time()
    roots = c3.build_dyadic_roots(S, M, sqrt2I)
    lnB = ln_iso_base_i(S, M, roots)
    rhoI = SI.of_int(S, 3).sub(sqrt2I.smul(2))
    rho2I = rhoI.mul(S, rhoI)
    rho2_pows = [SI.of_int(S, 1)]
    for _ in range(35): rho2_pows.append(rho2_pows[-1].mul(S, rho2I))
    rho_pows = [SI.of_int(S, 1)]
    for _ in range(65): rho_pows.append(rho_pows[-1].mul(S, rhoI))

    def check_iso_quad2_grid(nS: int, nE: int):
        DrC = Dr * nS * nE
        Keps = math.ceil((p0 - eLoN / Dr) / 2)
        Ksig = math.ceil(p0 - sLoN / Dr)
        for i in range(nS):
            csLo = (sLoN * nS + i * (sHiN - sLoN)) * nE
            csHi = (sLoN * nS + (i + 1) * (sHiN - sLoN)) * nE
            sC = c3.rect_mid_i(S, csLo, csHi, DrC)
            hsC = c3.rect_half_i(S, csLo, csHi, DrC)
            for j in range(nE):
                ceLo = (eLoN * nE + j * (eHiN - eLoN)) * nS
                ceHi = (eLoN * nE + (j + 1) * (eHiN - eLoN)) * nS
                eC = c3.rect_mid_i(S, ceLo, ceHi, DrC)
                heC = c3.rect_half_i(S, ceLo, ceHi, DrC)
                one = SI.of_int(S, 1)
                z = SI(0, 0)
                dsQ = Quad2(sC, one, z, z, z, z, z)
                deQ = Quad2(eC, z, one, z, z, z, z)
                tsGlob = Quad2(sC.sub(sMid), one, z, z, z, z, z)
                teGlob = Quad2(eC.sub(eMid), z, one, z, z, z, z)
                tSigGlob = Quad2(sC.add(eC).div_nat(2).sub(sigMid), SI.of_rat(S, 1, 2), SI.of_rat(S, 1, 2), z, z, z, z)
                tDelGlob = Quad2(eC.sub(sC).sub(delMid), SI.of_int(S, -1), one, z, z, z, z)
                cEpsQ = deQ.mul(S, hsC, heC, deQ.sub(Quad2.of_int(S, 3)))
                cSigQ = dsQ.mul(S, hsC, heC, dsQ.sub(Quad2.of_int(S, 3)))
                delQ = deQ.sub(dsQ)
                PQ = delQ.mul(S, hsC, heC, delQ).div_nat(4).neg()
                cPowsE = [Quad2.of_int(S, 1)]
                for _ in range(L // 2): cPowsE.append(cPowsE[-1].mul(S, hsC, heC, cEpsQ))
                cPowsS = [Quad2.of_int(S, 1)]
                for _ in range(L // 2): cPowsS.append(cPowsS[-1].mul(S, hsC, heC, cSigQ))
                csE, okE = diag_ode_even_q2(S, hsC, heC, deQ, cEpsQ, Quad2.zero(), 0, Keps)
                csS, okS = diag_ode_odd_q2(S, hsC, heC, dsQ, cSigQ, Quad2.zero(), PQ, 0, Ksig)
                if not (okE and okS): return False
                e11 = eval_wpoly_c3_quad2_head(S, L, hsC, heC, tsGlob, deQ, cPowsE, rho2_pows, csE, Keps, m11C3)
                e12 = eval_wpoly_c3_quad2_head(S, L, hsC, heC, tSigGlob, deQ, cPowsE, rho2_pows, csE, Keps, m12C3)
                e22 = eval_wpoly_c3_quad2_head(S, L, hsC, heC, teGlob, deQ, cPowsE, rho2_pows, csE, Keps, m22C3)
                sVal = eval_odd_bi_quad2_head(S, L, hsC, heC, tSigGlob, tDelGlob, dsQ, cPowsS, rho_pows, csS, Ksig, pPosBi, pNegBi)
                kapQ = iso_kappa_quad2(S, M, roots, lnB, csLo, csHi, ceLo, ceHi, DrC, hsC, heC)
                a11 = e11.add(sVal.mul(S, hsC, heC, kapQ))
                detQ = a11.mul(S, hsC, heC, e22).sub(e12.mul(S, hsC, heC, e12))
                if not (a11.is_nonneg_bern(S, hsC, heC) and e22.is_nonneg_bern(S, hsC, heC) and detQ.is_nonneg_bern(S, hsC, heC)):
                    return False
        return True

    iso_grid = None
    for (nS, nE) in [(1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (3, 3), (4, 4)]:
        if check_iso_quad2_grid(nS, nE):
            iso_grid = (nS, nE)
            print(f"  [4] Quad2 Iso ({nS}x{nE} = {nS*nE} cells): PASS in {time.time()-t_iso:.2f}s!")
            break
    if iso_grid is None:
        print("  [4] Quad2 Iso FAILED up to 4x4!")
        return

    # [5] Even Continuum C3 (TM2 in Δ)
    t_even = time.time()
    dS_sym, dS_sq = si_sym(hsI), si_sq(S, hsI)
    dSig_sym, dSig_sq = si_sym(hsigI), si_sq(S, hsigI)
    dE_sym, dE_sq = si_sym(heI), si_sq(S, heI)
    def check_even_box_c3(ell, loN, hiN, Dd, K):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = ec.diag_ode_even_tm2(S, hI, dTM, cTM, c4TM, ell, K)
        if not ok: return False
        e11 = c3.even_head_c3_fast(S, L, hI, dS_sym, dS_sq, dTM, cPows, rho2_pows, cs, K, m11C3)
        e12 = c3.even_head_c3_fast(S, L, hI, dSig_sym, dSig_sq, dTM, cPows, rho2_pows, cs, K, m12C3)
        e22 = c3.even_head_c3_fast(S, L, hI, dE_sym, dE_sq, dTM, cPows, rho2_pows, cs, K, m22C3)
        return ec.tm2_is_psd(S, hI, e11, e12, e22)

    tot_e = 0
    for ell in range(0, p0, 2):
        dmin = 3 if ell == 0 else ell + 1
        cur = Fraction(dmin)
        while cur < p0:
            K = math.ceil((p0 - cur) / 2)
            w = min(Fraction(p0) - cur, Fraction(8) if cur >= dmin + 4 else Fraction(2))
            while True:
                hi = min(Fraction(p0), cur + w)
                den = math.lcm(cur.denominator, hi.denominator)
                if check_even_box_c3(ell, int(cur * den), int(hi * den), den, K):
                    cur = hi
                    tot_e += 1
                    break
                w /= 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"EVEN C3 ell={ell} failed at {float(cur)}")
    print(f"  [5] Even Continuum C3 (ell=0..{p0-2}): {tot_e} boxes in {time.time()-t_even:.2f}s -> PASS!")

    # [6] Odd Continuum Bi2 (TM2 in Δ)
    t_odd = time.time()
    dsI = SI.rect_side(S, sLoN, sHiN, Dr)
    deI = SI.rect_side(S, eLoN, eHiN, Dr)
    delI = deI.sub(dsI)
    PTM_glob = TM2.const(delI.mul(S, delI).div_nat(4).neg())
    def check_odd_box_bi(ell, loN, hiN, Dd, K, is_pole):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_int(S, ell + 1)) if is_pole else TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = ec.diag_ode_odd_tm2(S, hI, dTM, cTM, c4TM, PTM_glob, ell, K, is_pole)
        if not ok: return False
        val = odd_head_bi_fast_tm2(S, L, hI, hsigI, hdelI, dTM, cPows, rho_pows, cs, ell, K, pPosBi, pNegBi)
        return val.is_nonneg(S, hI)

    tot_o = 0
    for ell in range(0, p0 - 1):
        dmin = 3 if ell == 0 else ell + 1
        cur = Fraction(dmin)
        first = True
        while cur < p0:
            K = math.ceil(p0 - cur)
            is_pole = (first and ell >= 1)
            w = min(Fraction(p0) - cur, Fraction(4) if (not is_pole and cur >= dmin + 4) else (Fraction(1, 2) if is_pole else Fraction(2)))
            while True:
                hi = min(Fraction(p0), cur + w)
                den = math.lcm(cur.denominator, hi.denominator)
                if check_odd_box_bi(ell, int(cur * den), int(hi * den), den, K, is_pole):
                    cur = hi
                    first = False
                    tot_o += 1
                    break
                w /= 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"ODD Bi2 ell={ell} failed at {float(cur)} pole={is_pole}")
    print(f"  [6] Odd Continuum Bi2 (ell=0..{p0-2}): {tot_o} boxes in {time.time()-t_odd:.2f}s -> PASS!")
    print(f"  >>> ALL 6 STAGES 100% GREEN! Cone={len(ws)-1}, Iso={iso_grid}, Even={tot_e}, Odd={tot_o} (total {time.time()-t0:.1f}s) <<<")


if __name__ == "__main__":
    base = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/0eaccc61-c967-4fd1-9487-ae17eda692eb/scratch"
    run_full_6stage_test(f"{base}/edge_bot_mid_L15_cone.json", 51795, 51805, 139990, 140010, 100000)
    run_full_6stage_test(f"{base}/edge_bot_left_L15.json", 51695, 51705, 139970, 140030, 100000)

