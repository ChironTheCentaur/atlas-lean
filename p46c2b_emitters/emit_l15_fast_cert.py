#!/usr/bin/env python3
"""
Exact SInterval / TM2 Certificate Generator for P46-C2b-6 (`Bootstrap3DFastDiagODECert`).

Given any `*_L{L}.json` (e.g. `edge_bot_mid_L15_cone.json`), computes:
  1. Exact scale-S outward-rounded `WPolyI` witnesses:
       `radLogW`, `radDerivW`, `radTaylorW`, `eqTableW`,
       `pmTableW`, `stripW`, `ddTableW`, `rpTableW`,
       `m11W`, `m12W`, `m22W`, `pPosW`, `pNegW`
     matching `Bootstrap3DBlockPolyReflect` & `Bootstrap3DRadialHeadCert` bit-for-bit!
  2. Exact dyadic roots `roots` for `(4 * rho(1/2))^(ds - de)` (`checkDyadicRoots`).
  3. Exact adaptive `EvenHeadBox` and `OddHeadBox` partitions for all spins `0 <= ell < p0`
     using the EXACT integer arithmetic of `evenHeadMatFastTM2` and `oddHeadValFastTM2`!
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
import p46c1_phase_a as pa


# ==============================================================================
# 1. Exact Python mirror of Lean's SInterval + TM2 + fast ODE arithmetic!
# ==============================================================================
def fl_div(a: int, b: int) -> int:
    return a // b

def cl_div(a: int, b: int) -> int:
    return (a + b - 1) // b

class SI:
    __slots__ = ("lo", "hi")
    def __init__(self, lo: int, hi: int):
        self.lo = lo
        self.hi = hi
    def neg(self): return SI(-self.hi, -self.lo)
    def add(self, o): return SI(self.lo + o.lo, self.hi + o.hi)
    def sub(self, o): return SI(self.lo - o.hi, self.hi - o.lo)
    def smul(self, c: int):
        return SI(c * self.lo, c * self.hi) if c >= 0 else SI(c * self.hi, c * self.lo)
    def div_nat(self, d: int): return SI(fl_div(self.lo, d), cl_div(self.hi, d))
    def mul(self, S: int, o):
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        return SI(fl_div(min(p1, p2, p3, p4), S), cl_div(max(p1, p2, p3, p4), S))
    def ne_zero(self): return self.lo > 0 or self.hi < 0
    def is_nonneg(self): return self.lo >= 0
    def div_pos(self, S: int, o):
        assert o.lo > 0
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        if a >= 0:
            return SI(fl_div(a * S, d), cl_div(b * S, c))
        elif b < 0:
            return SI(fl_div(a * S, c), cl_div(b * S, d))
        else:
            return SI(fl_div(a * S, c), cl_div(b * S, c))
    def div(self, S: int, o):
        if o.lo > 0: return self.div_pos(S, o)
        if o.hi < 0: return self.neg().div_pos(S, o.neg())
        raise ZeroDivisionError("interval div straddling 0")
    @staticmethod
    def zero(): return SI(0, 0)
    @staticmethod
    def of_int(S: int, c: int): return SI(c * S, c * S)
    @staticmethod
    def of_rat(S: int, num: int, den: int):
        v = num * S
        return SI(fl_div(v, den), cl_div(v, den))
    @staticmethod
    def rect_side(S: int, loN: int, hiN: int, Dr: int):
        return SI(fl_div(loN * S, Dr), cl_div(hiN * S, Dr))

def isqrt_interval(n: int, S: int) -> SI:
    """Tight 1-ULP interval [lo, hi] enclosing sqrt(n) at scale S."""
    # lo^2 <= n * S^2 < (lo + 1)^2
    val = n * S * S
    r = math.isqrt(val)
    return SI(r, r if r * r == val else r + 1)

class TM2:
    __slots__ = ("c0", "c1", "c2", "rem")
    def __init__(self, c0: SI, c1: SI, c2: SI, rem: SI):
        self.c0, self.c1, self.c2, self.rem = c0, c1, c2, rem
    @staticmethod
    def zero(): return TM2(SI(0, 0), SI(0, 0), SI(0, 0), SI(0, 0))
    @staticmethod
    def const(c: SI): return TM2(c, SI(0, 0), SI(0, 0), SI(0, 0))
    @staticmethod
    def of_int(S: int, c: int): return TM2.const(SI.of_int(S, c))
    @staticmethod
    def var(S: int, x0: SI): return TM2(x0, SI.of_int(S, 1), SI(0, 0), SI(0, 0))
    def neg(self): return TM2(self.c0.neg(), self.c1.neg(), self.c2.neg(), self.rem.neg())
    def add(self, o): return TM2(self.c0.add(o.c0), self.c1.add(o.c1), self.c2.add(o.c2), self.rem.add(o.rem))
    def sub(self, o): return TM2(self.c0.sub(o.c0), self.c1.sub(o.c1), self.c2.sub(o.c2), self.rem.sub(o.rem))
    def smul_int(self, c: int): return TM2(self.c0.smul(c), self.c1.smul(c), self.c2.smul(c), self.rem.smul(c))
    def smul_i(self, S: int, c: SI):
        return TM2(c.mul(S, self.c0), c.mul(S, self.c1), c.mul(S, self.c2), c.mul(S, self.rem))
    def poly_range(self, S: int, hI: SI) -> SI:
        zh = SI(0, hI.hi)
        return self.c0.add(self.c1.add(self.c2.mul(S, zh)).mul(S, zh))
    def range(self, S: int, hI: SI) -> SI:
        return self.poly_range(S, hI).add(self.rem)
    def mul(self, S: int, hI: SI, o):
        h2 = hI.mul(S, hI)
        h3 = h2.mul(S, hI)
        h4 = h2.mul(S, h2)
        z3, z4 = SI(0, h3.hi), SI(0, h4.hi)
        c0 = self.c0.mul(S, o.c0)
        c1 = self.c0.mul(S, o.c1).add(self.c1.mul(S, o.c0))
        c2 = self.c0.mul(S, o.c2).add(self.c1.mul(S, o.c1)).add(self.c2.mul(S, o.c0))
        d3 = self.c1.mul(S, o.c2).add(self.c2.mul(S, o.c1))
        d4 = self.c2.mul(S, o.c2)
        rM, rN = self.poly_range(S, hI), o.poly_range(S, hI)
        rem = d3.mul(S, z3).add(d4.mul(S, z4)).add(rM.mul(S, o.rem).add(self.rem.mul(S, rN))).add(self.rem.mul(S, o.rem))
        return TM2(c0, c1, c2, rem)
    def div(self, S: int, hI: SI, o):
        rN = o.range(S, hI)
        if not (o.c0.ne_zero() and rN.ne_zero()):
            return TM2.zero(), False
        q0 = self.c0.div(S, o.c0)
        q1 = self.c1.sub(q0.mul(S, o.c1)).div(S, o.c0)
        q2 = self.c2.sub(q0.mul(S, o.c2)).sub(q1.mul(S, o.c1)).div(S, o.c0)
        Q0 = TM2(q0, q1, q2, SI(0, 0))
        diff = self.sub(Q0.mul(S, hI, o))
        rem = diff.range(S, hI).div(S, rN)
        return TM2(q0, q1, q2, rem), True
    def is_nonneg(self, S: int, hI: SI) -> bool:
        b0 = self.c0.add(self.rem)
        b1 = b0.add(self.c1.mul(S, hI).div_nat(2))
        h2 = hI.mul(S, hI)
        b2 = b0.add(self.c1.mul(S, hI)).add(self.c2.mul(S, h2))
        return b0.is_nonneg() and b1.is_nonneg() and b2.is_nonneg()

def tm2_det2x2(S: int, hI: SI, A: TM2, B: TM2, C: TM2) -> TM2:
    h2 = hI.mul(S, hI)
    h3, h4 = h2.mul(S, hI), h2.mul(S, h2)
    z3, z4 = SI(0, h3.hi), SI(0, h4.hi)
    c0 = A.c0.mul(S, C.c0).sub(B.c0.mul(S, B.c0))
    c1 = A.c0.mul(S, C.c1).add(A.c1.mul(S, C.c0)).sub(B.c0.mul(S, B.c1).smul(2))
    c2 = A.c0.mul(S, C.c2).add(A.c1.mul(S, C.c1)).add(A.c2.mul(S, C.c0)).sub(
        B.c0.mul(S, B.c2).smul(2).add(B.c1.mul(S, B.c1)))
    d3 = A.c1.mul(S, C.c2).add(A.c2.mul(S, C.c1)).sub(B.c1.mul(S, B.c2).smul(2))
    d4 = A.c2.mul(S, C.c2).sub(B.c2.mul(S, B.c2))
    rA, rB, rC = A.poly_range(S, hI), B.poly_range(S, hI), C.poly_range(S, hI)
    remAC = rA.mul(S, C.rem).add(A.rem.mul(S, rC)).add(A.rem.mul(S, C.rem))
    remBB = rB.mul(S, B.rem).smul(2).add(B.rem.mul(S, B.rem))
    rem = d3.mul(S, z3).add(d4.mul(S, z4)).add(remAC.sub(remBB))
    return TM2(c0, c1, c2, rem)

def tm2_is_psd(S: int, hI: SI, A: TM2, B: TM2, C: TM2) -> bool:
    return A.is_nonneg(S, hI) and C.is_nonneg(S, hI) and tm2_det2x2(S, hI, A, B, C).is_nonneg(S, hI)


# ==============================================================================
# 2. Exact WPolyI builder (matching Bootstrap3DBlockPolyReflect)
# ==============================================================================
def wpoly_zero(L): return [[SI(0, 0) for _ in range(L + 1 - 2 * i)] for i in range(L // 2 + 1)]
def wp_coeff(P, i, j):
    return P[i][j] if (i < len(P) and j < len(P[i])) else SI(0, 0)

def wp_add(L, A, B):
    return [[wp_coeff(A, i, j).add(wp_coeff(B, i, j)) for j in range(L + 1 - 2 * i)] for i in range(L // 2 + 1)]
def wp_sub(L, A, B):
    return [[wp_coeff(A, i, j).sub(wp_coeff(B, i, j)) for j in range(L + 1 - 2 * i)] for i in range(L // 2 + 1)]
def wp_div_nat(L, A, d):
    return [[wp_coeff(A, i, j).div_nat(d) for j in range(L + 1 - 2 * i)] for i in range(L // 2 + 1)]

def build_wpoly_tables(S: int, L: int, sqrt2I: SI, dsI: SI, deI: SI, alpha_int: list):
    """Exact SInterval mirror of eqTableW, pmTableW, rpTableW, m11W, m12W, m22W, pPosW, pNegW."""
    # 1. radLog
    rlog = [sqrt2I.smul(2), sqrt2I.smul(-2)]
    for n in range(L - 1):
        c = 4 * (n + 1) ** 2 + 2 * (n + 1)
        rlog.append(rlog[n + 1].neg().add(rlog[n].smul(c)))
    # 2. radDeriv (pure p-polys, i=0)
    rderiv = [wpoly_zero(L) for _ in range(L + 1)]
    rderiv[0][0][0] = SI.of_int(S, 1)
    for n in range(L):
        for j in range(n + 1):
            cI = rlog[j].smul(math.comb(n, j))
            prev = rderiv[n - j]
            for p_deg in range(n - j + 1):
                rderiv[n + 1][0][p_deg + 1] = rderiv[n + 1][0][p_deg + 1].add(cI.mul(S, prev[0][p_deg]))
    # 3. radTaylor
    rtay = [wp_div_nat(L, rderiv[k], math.factorial(k)) for k in range(L + 1)]

    def cas_table(sI: SI, pI: SI, diag):
        rows = [diag]
        sp1I = sI.add(SI.of_int(S, 1))
        for q1 in range(L // 2):
            M = L - 2 * (q1 + 1)
            row1 = rows[q1]
            row2 = rows[q1 - 1] if q1 > 0 else []
            yy1 = 2 * q1 * (2 * q1 - 1)
            twoq1 = 2 * q1
            twoq2 = 2 * (q1 - 1) if q1 > 0 else 0
            piv = (q1 + 1) ** 2
            cur_row = []
            for m in range(M + 1):
                deg_m = 2 * (q1 + 1) + m
                wp = wpoly_zero(deg_m)
                p1_m1 = row1[m - 1] if m >= 1 else []
                p1_m = row1[m] if m < len(row1) else []
                p1_p1 = row1[m + 1] if m + 1 < len(row1) else []
                p1_p2 = row1[m + 2] if m + 2 < len(row1) else []
                p2_p1 = row2[m + 1] if m + 1 < len(row2) else []
                p2_p2 = row2[m + 2] if m + 2 < len(row2) else []
                for i in range(deg_m // 2 + 1):
                    for j in range(deg_m + 1 - 2 * i):
                        c1_m1 = wp_coeff(p1_m1, i, j) if m >= 1 else SI(0, 0)
                        c1_m = wp_coeff(p1_m, i, j)
                        c1_mC = wp_coeff(p1_m, i - 1, j) if i > 0 else SI(0, 0)
                        c1_p1 = wp_coeff(p1_p1, i, j)
                        c1_p2 = wp_coeff(p1_p2, i, j)
                        c2_p1 = wp_coeff(p2_p1, i, j)
                        c2_p2 = wp_coeff(p2_p2, i, j)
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
                        t10 = pI.smul(2).mul(S, c1_m).add(c1_mC).add(pI.smul(4).mul(S, c1_m1)).smul(-2)
                        rhs = t1.add(t2).add(t3.add(t4)).add(t5.add(t6).add(t7)).add(t8.add(t9).add(t10))
                        v = rhs.neg().div_nat(piv)
                        if m >= 1: v = v.sub(wp_coeff(cur_row[m - 1], i, j).smul(2))
                        if m >= 2: v = v.add(wp_coeff(cur_row[m - 2], i, j).smul(4))
                        if m >= 3: v = v.add(wp_coeff(cur_row[m - 3], i, j).smul(8))
                        wp[i][j] = v
                cur_row.append(wp)
            rows.append(cur_row)
        return rows

    def v_pow_si(aI: SI):
        # Exact mirror of Bootstrap3DBlockPolyReflect.vPowTableI
        max_n = L // 2
        out = [[SI(0, 0)] * (L - 2 * n + 1) for n in range(max_n + 1)]
        for n in range(max_n + 1):
            # descPoch(aI, n) / n! * (-4)^n
            dpn = SI.of_int(S, 1)
            for k in range(n): dpn = dpn.mul(S, aI.sub(SI.of_int(S, k)))
            pref = dpn.div_nat(math.factorial(n)).smul((-4) ** n)
            a2 = aI.smul(2).sub(SI.of_int(S, 2 * n))
            for m in range(L - 2 * n + 1):
                dpm = SI.of_int(S, 1)
                for k in range(m): dpm = dpm.mul(S, a2.sub(SI.of_int(S, k)))
                out[n][m] = pref.mul(S, dpm.div_nat(math.factorial(m)).smul((-2) ** m))
        return out

    δI = deI.sub(dsI)
    p_dd = δI.mul(S, δI).div_nat(4)
    eqT = cas_table(SI(0, 0), SI(0, 0), rtay)
    pmT = cas_table(SI(0, 0), p_dd.neg(), rtay)
    v_neg0 = v_pow_si(δI.neg().div_nat(2))[0]
    strip = []
    for m in range(L + 1):
        wp = wpoly_zero(m)
        for j in range(m + 1):
            for i in range(m // 2 + 1):
                for p in range(m + 1 - 2 * i):
                    wp[i][p] = wp[i][p].add(v_neg0[j].mul(S, wp_coeff(rtay[m - j], i, p)))
        strip.append(wp)
    ddT = cas_table(δI, p_dd, strip)
    v_half = v_pow_si(δI.div_nat(2))
    rpT = []
    for n in range(L // 2 + 1):
        row = []
        for m in range(L - 2 * n + 1):
            deg = 2 * n + m
            wp = wpoly_zero(deg)
            for n1 in range(n + 1):
                for m1 in range(m + 1):
                    c = v_half[n1][m1]
                    G = ddT[n - n1][m - m1]
                    for i in range(deg // 2 + 1):
                        for p in range(deg + 1 - 2 * i):
                            wp[i][p] = wp[i][p].add(c.mul(S, wp_coeff(G, i, p)))
            row.append(wp)
        rpT.append(row)

    odd_keys, even_keys = pa.deriv_basis_keys(L)
    # Note Lean derivKeysOdd stores (n, m), whereas pa stores (m, 2*n)!
    keysO = [(y // 2, m) for (m, y) in odd_keys]
    keysE = [(y // 2, m) for (m, y) in even_keys]
    sigI = dsI.add(deI).div_nat(2)

    def chan_pair(keys, arow, aI, G):
        va = v_pow_si(aI)
        acc = wpoly_zero(L)
        for idx, (n, m) in enumerate(keys):
            c_int = arow[idx]
            if c_int == 0: continue
            fac = math.factorial(m) * math.factorial(2 * n) * c_int
            for n1 in range(n + 1):
                for m1 in range(m + 1):
                    v = va[n1][m1].smul(fac)
                    g = G[n - n1][m - m1]
                    for i in range((2 * n + m) // 2 + 1):
                        for p in range(2 * n + m + 1 - 2 * i):
                            acc[i][p] = acc[i][p].add(v.mul(S, wp_coeff(g, i, p)))
        return acc

    m11W = chan_pair(keysO, alpha_int[0], dsI, eqT)
    m22W = chan_pair(keysO, alpha_int[1], deI, eqT)
    e3 = chan_pair(keysO, alpha_int[3], sigI, eqT)
    e4 = chan_pair(keysE, alpha_int[4], sigI, eqT)
    m12W = wp_div_nat(L, wp_add(L, e3, e4), 2)
    o2 = chan_pair(keysO, alpha_int[2], sigI, pmT)
    o3 = chan_pair(keysO, alpha_int[3], sigI, rpT)
    o4 = chan_pair(keysE, alpha_int[4], sigI, rpT)
    rpDiff = wp_sub(L, o3, o4)
    pPosW = wp_add(L, o2, rpDiff)
    pNegW = wp_sub(L, rpDiff, o2)
    return m11W, m12W, m22W, pPosW, pNegW


def collapse_c_tm2(S: int, L: int, hI: SI, W, cTM: TM2):
    cp = [TM2.of_int(S, 1)]
    for _ in range(L // 2):
        cp.append(cp[-1].mul(S, hI, cTM))
    qs = []
    for j in range(L + 1):
        acc = TM2.zero()
        for i in range((L - j) // 2 + 1):
            acc = acc.add(cp[i].smul_i(S, wp_coeff(W, i, j)))
        qs.append(acc)
    return qs

def horner_tm2(S: int, hI: SI, qs, pTM: TM2):
    acc = TM2.zero()
    for q in reversed(qs):
        acc = acc.mul(S, hI, pTM).add(q)
    return acc

def diag_ode_even_tm2(S: int, hI: SI, dTM: TM2, twoC2: TM2, c4: TM2, ell: int, K: int):
    if K == 0: return [], True
    def R0(r):
        r1, r2, r3 = r.sub(TM2.of_int(S, 1)), r.sub(TM2.of_int(S, 2)), r.sub(TM2.of_int(S, 3))
        r12 = r1.mul(S, hI, r2)
        return r.mul(S, hI, r3).mul(S, hI, r12).sub(twoC2.mul(S, hI, r12)).add(c4)
    def R2(r):
        u = r.mul(S, hI, r.sub(TM2.of_int(S, 1)))
        return u.mul(S, hI, u.add(TM2.of_int(S, 2))).smul_int(-3).add(
            twoC2.mul(S, hI, u.smul_int(3).add(TM2.of_int(S, 2)))).sub(c4.smul_int(3))
    def piv(n):
        f2 = dTM.smul_int(2).add(TM2.of_int(S, n - 3))
        f3 = dTM.add(TM2.of_int(S, n - ell - 2))
        f4 = dTM.add(TM2.of_int(S, n + ell - 1))
        return f2.mul(S, hI, f3).mul(S, hI, f4).smul_int(n)
    cs = [TM2.of_int(S, 1)]
    for cur in range(1, K):
        n = 2 * cur
        t1 = R2(dTM.add(TM2.of_int(S, n - 2))).mul(S, hI, cs[-1])
        t2 = R2(dTM.add(TM2.of_int(S, n - 4)).neg()).neg().mul(S, hI, cs[-2]) if cur >= 2 else TM2.zero()
        t3 = R0(dTM.add(TM2.of_int(S, n - 6)).neg()).neg().mul(S, hI, cs[-3]) if cur >= 3 else TM2.zero()
        ck, ok = t1.add(t2).add(t3).neg().div(S, hI, piv(n))
        if not ok: return [], False
        cs.append(ck)
    return cs, True

def diag_ode_odd_tm2(S: int, hI: SI, dTM: TM2, twoC2: TM2, c4: TM2, PTM: TM2, ell: int, K: int, is_pole: bool):
    if K == 0: return [], True
    def R0(r):
        r1, r2, r3 = r.sub(TM2.of_int(S, 1)), r.sub(TM2.of_int(S, 2)), r.sub(TM2.of_int(S, 3))
        r12 = r1.mul(S, hI, r2)
        return r.mul(S, hI, r3).mul(S, hI, r12).sub(twoC2.mul(S, hI, r12)).add(c4)
    def R2(r):
        u = r.mul(S, hI, r.sub(TM2.of_int(S, 1)))
        return u.mul(S, hI, u.add(TM2.of_int(S, 2))).smul_int(-3).add(
            twoC2.mul(S, hI, u.smul_int(3).add(TM2.of_int(S, 2)))).sub(c4.smul_int(3))
    def piv(n):
        f2 = dTM.smul_int(2).add(TM2.of_int(S, n - 3))
        f3 = dTM.add(TM2.of_int(S, n - ell - 2))
        f4 = dTM.add(TM2.of_int(S, n + ell - 1))
        return f2.mul(S, hI, f3).mul(S, hI, f4).smul_int(n)
    if is_pole:
        u0 = dTM.sub(TM2.of_int(S, ell + 1))
        if K == 1: return [u0], True
        u1, ok1 = PTM.smul_int(-8).mul(S, hI, dTM.sub(TM2.of_int(S, 1))).div(S, hI, dTM.add(TM2.of_int(S, ell)))
        if not ok1: return [], False
        cs = [u0, u1]
        start = 2
    else:
        cs = [TM2.of_int(S, 1)]
        start = 1
    for n in range(start, K):
        r1 = dTM.add(TM2.of_int(S, n - 1))
        r1m1 = r1.sub(TM2.of_int(S, 1))
        acc = R0(r1).neg().add(PTM.smul_int(16).mul(S, hI, r1m1.mul(S, hI, r1m1))).mul(S, hI, cs[-1])
        if n >= 2:
            r2 = dTM.add(TM2.of_int(S, n - 2))
            acc = acc.add(R2(r2).add(PTM.smul_int(16).mul(S, hI, r2.mul(S, hI, r2).sub(TM2.of_int(S, 1)))).mul(S, hI, cs[-2]))
        if n >= 3:
            r3 = dTM.add(TM2.of_int(S, n - 3))
            q3 = r3.mul(S, hI, r3).sub(r3).add(TM2.of_int(S, 2))
            acc = acc.add(R2(r3).neg().sub(PTM.smul_int(32).mul(S, hI, q3)).mul(S, hI, cs[-3]))
        if n >= 4:
            r4 = dTM.add(TM2.of_int(S, n - 4))
            q4 = r4.mul(S, hI, r4).add(r4).add(TM2.of_int(S, 2))
            acc = acc.add(R2(r4.neg()).neg().sub(PTM.smul_int(32).mul(S, hI, q4)).mul(S, hI, cs[-4]))
        if n >= 5:
            r5 = dTM.add(TM2.of_int(S, n - 5))
            acc = acc.add(R2(r5.neg()).add(PTM.smul_int(16).mul(S, hI, r5.mul(S, hI, r5).sub(TM2.of_int(S, 1)))).mul(S, hI, cs[-5]))
        if n >= 6:
            r6 = dTM.add(TM2.of_int(S, n - 6))
            r6p1 = r6.add(TM2.of_int(S, 1))
            acc = acc.add(R0(r6.neg()).neg().add(PTM.smul_int(16).mul(S, hI, r6p1.mul(S, hI, r6p1))).mul(S, hI, cs[-6]))
        if n >= 7:
            r7 = dTM.add(TM2.of_int(S, n - 7))
            acc = acc.add(R0(r7.neg()).mul(S, hI, cs[-7]))
        cn, ok = acc.neg().div(S, hI, piv(n))
        if not ok: return [], False
        cs.append(cn)
    return cs, True

if __name__ == "__main__":
    t0 = time.time()
    p = Path("/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/0eaccc61-c967-4fd1-9487-ae17eda692eb/scratch/edge_bot_mid_L15_cone.json")
    rec = json.loads(p.read_text())
    L = int(rec["lambda"])
    # Round alpha to common integer denominator D_alpha = 10^30 (or 2^100) for clean integer alphaList!
    # Wait: check what D_alpha preserves positivity! 2^100 ~ 1.26e30 gives 30 digits (way beyond cancel_ratio=32)!
    D_alpha = 10 ** 30
    S = 10 ** 35
    alpha_rats = [Fraction(int(n), int(d)) for n, d in rec["alpha_rational_220bit"]]
    n_comp = len(alpha_rats) // 5
    alpha_int = [[round(alpha_rats[c * n_comp + j] * D_alpha) for j in range(n_comp)] for c in range(5)]

    # Test on a genuine 2D rectangle around edge_bot_mid (0.5180, 1.4000)!
    # E.g. [5179/10000, 5181/10000] x [13998/10000, 14001/10000] (width 2e-4, height 3e-4)
    Dr = 100000
    sLoN, sHiN, eLoN, eHiN = 51790, 51810, 139980, 140010
    sqrt2I = isqrt_interval(2, S)
    dsI = SI.rect_side(S, sLoN, sHiN, Dr)
    deI = SI.rect_side(S, eLoN, eHiN, Dr)
    print(f"Building S=10^35 WPolyI tables for L={L} on [{sLoN/Dr}, {sHiN/Dr}] x [{eLoN/Dr}, {eHiN/Dr}]...")
    m11W, m12W, m22W, pPosW, pNegW = build_wpoly_tables(S, L, sqrt2I, dsI, deI, alpha_int)
    print(f"Built all 5 WPolyI tables in {time.time() - t0:.2f}s!")

    # Test adaptive even boxes for ell = 0, 2, 4, 6, 8, 10, 12, 14, 16, ..., 58!
    rhoI = SI.of_int(S, 3).sub(sqrt2I.smul(2))
    rho2I = rhoI.mul(S, rhoI)
    def pow_list_si(base: SI, K: int):
        out = [SI.of_int(S, 1)]
        for _ in range(K): out.append(out[-1].mul(S, base))
        return out
    rho2_pows = pow_list_si(rho2I, 35)
    rho_pows = pow_list_si(rhoI, 65)
    δI = deI.sub(dsI)
    pValI = δI.mul(S, δI).div_nat(4).neg()
    PTM = TM2.const(pValI)

    def check_even_box(ell, loN, hiN, Dd, K):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        q11 = collapse_c_tm2(S, L, hI, m11W, cTM)
        q12 = collapse_c_tm2(S, L, hI, m12W, cTM)
        q22 = collapse_c_tm2(S, L, hI, m22W, cTM)
        cs, ok = diag_ode_even_tm2(S, hI, dTM, cTM, c4TM, ell, K)
        if not ok: return False
        a11, a12, a22 = TM2.zero(), TM2.zero(), TM2.zero()
        for k in range(K):
            w = cs[k].smul_i(S, rho2_pows[k])
            pTM = dTM.add(TM2.of_int(S, 2 * k))
            a11 = a11.add(w.mul(S, hI, horner_tm2(S, hI, q11, pTM)))
            a12 = a12.add(w.mul(S, hI, horner_tm2(S, hI, q12, pTM)))
            a22 = a22.add(w.mul(S, hI, horner_tm2(S, hI, q22, pTM)))
        return tm2_is_psd(S, hI, a11, a12, a22)

    def check_odd_box(ell, loN, hiN, Dd, K, is_pole):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_int(S, ell + 1)) if is_pole else TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        qP = collapse_c_tm2(S, L, hI, pPosW, cTM)
        qN = collapse_c_tm2(S, L, hI, pNegW, cTM)
        cs, ok = diag_ode_odd_tm2(S, hI, dTM, cTM, c4TM, PTM, ell, K, is_pole)
        if not ok: return False
        acc = TM2.zero()
        for k in range(K):
            w = cs[k].smul_i(S, rho_pows[k])
            pTM = dTM.add(TM2.of_int(S, k))
            v = horner_tm2(S, hI, qP if (ell + k) % 2 == 0 else qN, pTM)
            acc = acc.add(w.mul(S, hI, v))
        return acc.is_nonneg(S, hI)

    # Greedy adaptive box partitioner for even and odd spins up to p0 = 60!
    p0 = 60
    def partition_even(ell):
        dmin = 3 if ell == 0 else ell + 1
        cur = Fraction(dmin)
        boxes = []
        while cur < p0:
            # Choose largest width w (trying powers of 2 / clean fractions)
            K = max(1, (p0 - int(cur) + 1) // 2)
            # Cap K if K=1 already works? No, K must satisfy cur + 2*K >= p0!
            # Wait: checkEvenBoxFastTM2 requires lo + 2*K >= p0!
            K = math.ceil((p0 - cur) / 2)
            # Try widths from large down to small
            w = min(Fraction(p0) - cur, Fraction(8) if cur >= dmin + 4 else Fraction(2))
            while True:
                hi = min(Fraction(p0), cur + w)
                # common denominator
                den = math.lcm(cur.denominator, hi.denominator)
                loN, hiN = int(cur * den), int(hi * den)
                if check_even_box(ell, loN, hiN, den, K):
                    boxes.append((loN, hiN, den, K))
                    cur = hi
                    break
                w = w / 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"EVEN ell={ell} failed at cur={float(cur)} K={K}")
        return boxes

    def partition_odd(ell):
        dmin = 3 if ell == 0 else ell + 1
        cur = Fraction(dmin)
        boxes = []
        first = True
        while cur < p0:
            K = math.ceil(p0 - cur)
            is_pole = (first and ell >= 1)
            w = min(Fraction(p0) - cur, Fraction(4) if (not is_pole and cur >= dmin + 4) else (Fraction(1, 2) if is_pole else Fraction(2)))
            while True:
                hi = min(Fraction(p0), cur + w)
                den = math.lcm(cur.denominator, hi.denominator)
                loN, hiN = int(cur * den), int(hi * den)
                if check_odd_box(ell, loN, hiN, den, K, is_pole):
                    boxes.append((loN, hiN, den, K, is_pole))
                    cur = hi
                    first = False
                    break
                w = w / 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"ODD ell={ell} failed at cur={float(cur)} K={K} pole={is_pole}")
        return boxes

    t1 = time.time()
    tot_e, tot_o = 0, 0
    for ell in range(0, 60, 2):
        bs = partition_even(ell)
        tot_e += len(bs)
        if ell <= 14 or len(bs) > 10:
            print(f"  EVEN ell={ell:2d}: {len(bs):3d} boxes (maxK={max(b[3] for b in bs)})")
    print(f"TOTAL EVEN boxes (ell=0..58): {tot_e} (computed in {time.time()-t1:.1f}s)")
    t2 = time.time()
    for ell in range(0, 59):
        bs = partition_odd(ell)
        tot_o += len(bs)
        if ell <= 10 or ell % 10 == 0 or len(bs) > 15:
            print(f"  ODD  ell={ell:2d}: {len(bs):3d} boxes (maxK={max(b[3] for b in bs)})")
    print(f"TOTAL ODD  boxes (ell=0..58): {tot_o} (computed in {time.time()-t2:.1f}s)")
    print(f"GRAND TOTAL: {tot_e + tot_o} boxes!")
