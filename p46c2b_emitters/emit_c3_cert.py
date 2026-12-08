#!/usr/bin/env python3
"""
Bit-for-bit Python mirror & certificate emitter for `Bootstrap3DCenteredRectCert.lean` (`P46-C2b-6`).

Supports:
  - Centered `WPolyC3` for `(m11C3, m12C3, m22C3)` (5-channel mixed rect AND 1-channel single strip)
  - Exact `WPolyI` witnesses (`radLogW`, `radDerivW`, `radTaylorW`, `eqTableW`, `pmTableW`,
    `stripW`, `ddTableW`, `rpTableW`, `pPosW`, `pNegW`)
  - Exact `allPsdConePartitionI` & `allNonnegConePartitionI` (zero-rounding 3-pass cone pullback)
  - Exact `checkDyadicRoots` & `isoKappaGenI` (arbitrary sign `ds - de`)
  - Exact `checkIsoFastSubGridC3` (cell-local `(dS, dE, dsigma)`)
  - Exact `checkEvenContinuumFastC3` & `checkOddContinuumFastTM2`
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
import p46c1_phase_a as pa

SI = ec.SI
TM2 = ec.TM2


def si_sym_half(hI: SI) -> SI:
    return SI(-hI.hi, hI.hi)


def si_sq_half(S: int, hI: SI) -> SI:
    return SI(0, hI.mul(S, hI).hi)


def rect_mid_i(S: int, loN: int, hiN: int, Dr: int) -> SI:
    return SI.of_rat(S, loN + hiN, 2 * Dr)


def rect_half_i(S: int, loN: int, hiN: int, Dr: int) -> SI:
    return SI.of_rat(S, hiN - loN, 2 * Dr)


class SPoly3:
    __slots__ = ("c0", "c1", "c2", "rem")
    def __init__(self, c0: SI, c1: SI, c2: SI, rem: SI):
        self.c0, self.c1, self.c2, self.rem = c0, c1, c2, rem
    @staticmethod
    def zero(): return SPoly3(SI(0, 0), SI(0, 0), SI(0, 0), SI(0, 0))
    @staticmethod
    def of_int(S: int, z: int): return SPoly3(SI.of_int(S, z), SI(0, 0), SI(0, 0), SI(0, 0))
    @staticmethod
    def var(S: int, a0I: SI, slope: int):
        return SPoly3(a0I, SI.of_int(S, slope), SI(0, 0), SI(0, 0))
    def add(self, o):
        return SPoly3(self.c0.add(o.c0), self.c1.add(o.c1), self.c2.add(o.c2), self.rem.add(o.rem))
    def sub(self, o):
        return SPoly3(self.c0.sub(o.c0), self.c1.sub(o.c1), self.c2.sub(o.c2), self.rem.sub(o.rem))
    def smul_int(self, c: int):
        return SPoly3(self.c0.smul(c), self.c1.smul(c), self.c2.smul(c), self.rem.smul(c))
    def div_nat(self, q: int):
        return SPoly3(self.c0.div_nat(q), self.c1.div_nat(q), self.c2.div_nat(q), self.rem.div_nat(q))
    def mul(self, S: int, hI: SI, B):
        symH = si_sym_half(hI)
        h2 = hI.mul(S, hI)
        sqH = SI(0, h2.hi)
        h3 = h2.mul(S, hI)
        cubH = SI(-h3.hi, h3.hi)
        h4 = h2.mul(S, h2)
        q4H = SI(0, h4.hi)
        c0 = self.c0.mul(S, B.c0)
        c1 = self.c0.mul(S, B.c1).add(self.c1.mul(S, B.c0))
        c2 = self.c0.mul(S, B.c2).add(self.c1.mul(S, B.c1)).add(self.c2.mul(S, B.c0))
        t3 = self.c1.mul(S, B.c2).add(self.c2.mul(S, B.c1)).mul(S, cubH)
        t4 = self.c2.mul(S, B.c2).mul(S, q4H)
        rA = self.c0.add(self.c1.mul(S, symH).add(self.c2.mul(S, sqH)))
        rB = B.c0.add(B.c1.mul(S, symH).add(B.c2.mul(S, sqH)))
        tr = rA.mul(S, B.rem).add(self.rem.mul(S, rB)).add(self.rem.mul(S, B.rem))
        return SPoly3(c0, c1, c2, t3.add(t4).add(tr))
    def eval_bound(self, S: int, hI: SI) -> SI:
        symH = si_sym_half(hI)
        sqH = si_sq_half(S, hI)
        return self.c0.add(self.c1.mul(S, symH).add(self.c2.mul(S, sqH).add(self.rem)))


def desc_poch_c3(S: int, hI: SI, aC3: SPoly3, k: int) -> SPoly3:
    res = SPoly3.of_int(S, 1)
    for m in range(k):
        res = res.mul(S, hI, aC3.sub(SPoly3.of_int(S, m)))
    return res


def v_pow_table_c3(S: int, L: int, a0I: SI, hI: SI):
    aC3 = SPoly3.var(S, a0I, 1)
    a2Base = SPoly3.var(S, a0I.smul(2), 2)
    tab = []
    for n in range(L // 2 + 1):
        t1 = desc_poch_c3(S, hI, aC3, n).div_nat(math.factorial(n)).smul_int((-4) ** n)
        a2 = a2Base.sub(SPoly3.of_int(S, 2 * n))
        row = []
        for m in range(L - 2 * n + 1):
            t2 = desc_poch_c3(S, hI, a2, m).div_nat(math.factorial(m)).smul_int((-2) ** m)
            row.append(t1.mul(S, hI, t2))
        tab.append(row)
    return tab


def wp_linear_comb(S: int, L: int, terms):
    out = ec.wpoly_zero(L)
    for cI, W in terms:
        if cI.lo == 0 and cI.hi == 0:
            continue
        for i in range(L // 2 + 1):
            for j in range(L + 1 - 2 * i):
                out[i][j] = out[i][j].add(cI.mul(S, ec.wp_coeff(W, i, j)))
    return out


def channel_weight_c3(keys, arow, vp_tab, n_p, m_p):
    acc = SPoly3.zero()
    for j in range(len(keys) - 1, -1, -1):
        n, m = keys[j]
        c = arow[j]
        if c != 0 and n_p <= n and m_p <= m:
            fac = math.factorial(m) * math.factorial(2 * n)
            vp = vp_tab[n - n_p][m - m_p]
            acc = acc.add(vp.smul_int(c * fac))
    return acc


def channel_pair_c3(S: int, L: int, keys, arow, a0I: SI, hI: SI, G):
    vp_tab = v_pow_table_c3(S, L, a0I, hI)
    t0, t1, t2, tr = [], [], [], []
    for n_p in range(L // 2 + 1):
        for m_p in range(L - 2 * n_p + 1):
            w = channel_weight_c3(keys, arow, vp_tab, n_p, m_p)
            g = G[n_p][m_p]
            t0.append((w.c0, g))
            t1.append((w.c1, g))
            t2.append((w.c2, g))
            tr.append((w.rem, g))
    return (
        wp_linear_comb(S, L, t0),
        wp_linear_comb(S, L, t1),
        wp_linear_comb(S, L, t2),
        wp_linear_comb(S, L, tr),
    )


def wpoly_c3_add(L: int, A, B):
    return tuple(ec.wp_add(L, A[k], B[k]) for k in range(4))


def wpoly_c3_div_nat(L: int, A, q: int):
    return tuple(ec.wp_div_nat(L, A[k], q) for k in range(4))


def wpoly_c3_collapse(S: int, L: int, hI: SI, W):
    oneI = SI.of_int(S, 1)
    return wp_linear_comb(S, L, [
        (oneI, W[0]),
        (si_sym_half(hI), W[1]),
        (si_sq_half(S, hI), W[2]),
        (oneI, W[3]),
    ])


def wp_mul(S: int, L1: int, L2: int, A, B):
    L = L1 + L2
    out = ec.wpoly_zero(L)
    for i1 in range(L1 // 2 + 1):
        for j1 in range(L1 + 1 - 2 * i1):
            a = ec.wp_coeff(A, i1, j1)
            if a.lo == 0 and a.hi == 0: continue
            for i2 in range(L2 // 2 + 1):
                for j2 in range(L2 + 1 - 2 * i2):
                    b = ec.wp_coeff(B, i2, j2)
                    if b.lo == 0 and b.hi == 0: continue
                    out[i1 + i2][j1 + j2] = out[i1 + i2][j1 + j2].add(a.mul(S, b))
    return out


def wpoly_det(S: int, L: int, m11, m12, m22):
    return ec.wp_sub(L + L, wp_mul(S, L, L, m11, m22), wp_mul(S, L, L, m12, m12))


def all_nonneg_cone_slice(L: int, P, wLoN: int, wHiN: int, p0N: int, Dw: int, Dp: int) -> bool:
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
    for r in range(dC + 1):
        for s in range(L + 1):
            acc = SI(0, 0)
            for k in range(r + 1):
                acc = acc.add(pgrid[k][s].smul(math.comb(dC - k, r - k)))
            if acc.lo < 0:
                return False
    return True


def find_cone_partition(S: int, L: int, m11, m12, m22, pPos, pNeg, wStart: int, wEnd: int,
                        p0N: int, Dw: int, Dp: int):
    detW = wpoly_det(S, L, m11, m12, m22)
    def ok_slice(a, b):
        return (all_nonneg_cone_slice(L, m11, a, b, p0N, Dw, Dp) and
                all_nonneg_cone_slice(L, m22, a, b, p0N, Dw, Dp) and
                all_nonneg_cone_slice(2 * L, detW, a, b, p0N, Dw, Dp) and
                all_nonneg_cone_slice(L, pPos, a, b, p0N, Dw, Dp) and
                all_nonneg_cone_slice(L, pNeg, a, b, p0N, Dw, Dp))
    ws = [wStart]
    cur = wStart
    while cur < wEnd:
        step = wEnd - cur
        while not ok_slice(cur, cur + step):
            step //= 2
            if step == 0:
                raise RuntimeError(f"Cone partition failed at w={cur}/{Dw}")
        cur += step
        ws.append(cur)
    return ws


def check_id_rect_c3(S: int, L: int, keysO, keysE, alpha_int, sLoN, sHiN, eLoN, eHiN, Dr):
    sMid, hs = rect_mid_i(S, sLoN, sHiN, Dr), rect_half_i(S, sLoN, sHiN, Dr)
    eMid, he = rect_mid_i(S, eLoN, eHiN, Dr), rect_half_i(S, eLoN, eHiN, Dr)
    sigMid = SI.of_rat(S, sLoN + sHiN + eLoN + eHiN, 4 * Dr)
    hsig = SI.of_rat(S, sHiN - sLoN + (eHiN - eLoN), 4 * Dr)
    v0 = channel_weight_c3(keysO, alpha_int[0], v_pow_table_c3(S, L, sMid, hs), 0, 0).eval_bound(S, hs)
    v1 = channel_weight_c3(keysO, alpha_int[1], v_pow_table_c3(S, L, eMid, he), 0, 0).eval_bound(S, he)
    v3 = channel_weight_c3(keysO, alpha_int[3], v_pow_table_c3(S, L, sigMid, hsig), 0, 0).eval_bound(S, hsig)
    v4 = channel_weight_c3(keysE, alpha_int[4], v_pow_table_c3(S, L, sigMid, hsig), 0, 0).eval_bound(S, hsig)
    tot = v0.add(v1.add(v3.add(v4)))
    return tot


def collapse_with_cpows(S: int, L: int, hI: SI, W, cPows):
    qs = []
    for j in range(L + 1):
        acc = TM2.zero()
        for i in range((L - j) // 2 + 1):
            acc = acc.add(cPows[i].smul_i(S, ec.wp_coeff(W, i, j)))
        qs.append(acc)
    return qs


def even_head_scalar_go(S: int, hI: SI, dTM: TM2, qs, rho2Pows, cs, K: int):
    acc = TM2.zero()
    for k in range(K - 1, -1, -1):
        w = cs[k].smul_i(S, rho2Pows[k])
        pTM = dTM.add(TM2.of_int(S, 2 * k))
        acc = acc.add(w.mul(S, hI, ec.horner_tm2(S, hI, qs, pTM)))
    return acc


def even_head_c3_fast(S: int, L: int, hI: SI, dI: SI, d2I: SI, dTM: TM2, cPows, rho2Pows, cs, K: int, W):
    e0 = even_head_scalar_go(S, hI, dTM, collapse_with_cpows(S, L, hI, W[0], cPows), rho2Pows, cs, K)
    e1 = even_head_scalar_go(S, hI, dTM, collapse_with_cpows(S, L, hI, W[1], cPows), rho2Pows, cs, K)
    e2 = even_head_scalar_go(S, hI, dTM, collapse_with_cpows(S, L, hI, W[2], cPows), rho2Pows, cs, K)
    er = even_head_scalar_go(S, hI, dTM, collapse_with_cpows(S, L, hI, W[3], cPows), rho2Pows, cs, K)
    return e0.add(e1.smul_i(S, dI).add(e2.smul_i(S, d2I).add(er)))


def build_dyadic_roots(S: int, M: int, sqrt2I: SI):
    # isoBase = (3 + 2 sqrt 2) / 4
    base = SI.of_int(S, 3).add(sqrt2I.smul(2)).div_nat(4)
    # Build roots[0..M] where roots[k]^2 encloses roots[k-1]
    roots = [base]
    for _ in range(M):
        prev = roots[-1]
        # prev.lo / S <= r^2 <= prev.hi / S => lo^2 <= prev.lo * S, hi^2 >= prev.hi * S
        lo = math.isqrt(prev.lo * S)
        hi = math.isqrt(prev.hi * S)
        if hi * hi < prev.hi * S:
            hi += 1
        # verify mul encloses prev:
        rI = SI(lo, hi)
        sq = rI.mul(S, rI)
        while sq.lo > prev.lo:
            lo -= 1
            rI = SI(lo, hi)
            sq = rI.mul(S, rI)
        while sq.hi < prev.hi:
            hi += 1
            rI = SI(lo, hi)
            sq = rI.mul(S, rI)
        roots.append(rI)
    return roots


def dyadic_pow_i(S: int, M: int, roots, m: int) -> SI:
    q = m >> M
    r = m & ((1 << M) - 1)
    # base^q
    res = SI.of_int(S, 1)
    b = roots[0]
    e = q
    while e > 0:
        if e & 1:
            res = res.mul(S, b)
        b = b.mul(S, b)
        e >>= 1
    for j in range(1, M + 1):
        if (r >> (M - j)) & 1:
            res = res.mul(S, roots[j])
    return res


def iso_kappa_gen_i(S: int, M: int, roots, csLo, csHi, ceLo, ceHi, DrC):
    p2 = 1 << M
    def pow_lo(num):
        if num >= 0:
            mLo = (num * p2) // DrC
            return dyadic_pow_i(S, M, roots, mLo)
        else:
            mHi = ((-num) * p2 + DrC - 1) // DrC
            return SI.of_int(S, 1).div_pos(S, dyadic_pow_i(S, M, roots, mHi))
    def pow_hi(num):
        if num >= 0:
            mHi = (num * p2 + DrC - 1) // DrC
            return dyadic_pow_i(S, M, roots, mHi)
        else:
            mLo = ((-num) * p2) // DrC
            return SI.of_int(S, 1).div_pos(S, dyadic_pow_i(S, M, roots, mLo))
    loI = pow_lo(ceLo - csHi)
    hiI = pow_hi(ceHi - csLo)
    return SI(loI.lo, hiI.hi)


def test_cert(json_path: str, sLoN: int, sHiN: int, eLoN: int, eHiN: int, Dr: int,
              S_exp: int = 35, D_exp: int = 25, p0: int = 60, M: int = 20):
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

    print(f"=== Testing {Path(json_path).name} (L={L}) on [{sLoN/Dr:.6f}, {sHiN/Dr:.6f}] x [{eLoN/Dr:.6f}, {eHiN/Dr:.6f}] ===")
    # 1. Identity
    idI = check_id_rect_c3(S, L, keysO, keysE, alpha_int, sLoN, sHiN, eLoN, eHiN, Dr)
    print(f"  [1] checkIdRectC3: lo={idI.lo / (S * D_alpha):.6f}, hi={idI.hi / (S * D_alpha):.6f} -> {'PASS' if idI.lo > 0 else 'FAIL'}")
    assert idI.lo > 0

    # 2. Build eqT, pmT, rpT, m11C3, m12C3, m22C3, pPosW, pNegW
    # Reuse build_wpoly_tables logic for eqT, pmT, rpT + centered m11C3/m12C3/m22C3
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

    def cas_table(sI, pI, diag):
        rows = [diag]
        sp1I = sI.add(SI.of_int(S, 1))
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
                        t10 = pI.smul(2).mul(S, c1_m).add(c1_mC).add(pI.smul(4).mul(S, c1_m1)).smul(-2)
                        rhs = t1.add(t2).add(t3.add(t4)).add(t5.add(t6).add(t7)).add(t8.add(t9).add(t10))
                        v = rhs.neg().div_nat(piv)
                        if m >= 1: v = v.sub(ec.wp_coeff(cur_row[m - 1], i, j).smul(2))
                        if m >= 2: v = v.add(ec.wp_coeff(cur_row[m - 2], i, j).smul(4))
                        if m >= 3: v = v.add(ec.wp_coeff(cur_row[m - 3], i, j).smul(8))
                        wp[i][j] = v
                cur_row.append(wp)
            rows.append(cur_row)
        return rows

    eqT = cas_table(SI(0, 0), SI(0, 0), rtay)
    sMid, hsI = rect_mid_i(S, sLoN, sHiN, Dr), rect_half_i(S, sLoN, sHiN, Dr)
    eMid, heI = rect_mid_i(S, eLoN, eHiN, Dr), rect_half_i(S, eLoN, eHiN, Dr)
    sigMid = SI.of_rat(S, sLoN + sHiN + eLoN + eHiN, 4 * Dr)
    hsigI = SI.of_rat(S, sHiN - sLoN + (eHiN - eLoN), 4 * Dr)
    m11C3 = channel_pair_c3(S, L, keysO, alpha_int[0], sMid, hsI, eqT)
    m22C3 = channel_pair_c3(S, L, keysO, alpha_int[1], eMid, heI, eqT)
    c3 = channel_pair_c3(S, L, keysO, alpha_int[3], sigMid, hsigI, eqT)
    c4 = channel_pair_c3(S, L, keysE, alpha_int[4], sigMid, hsigI, eqT)
    m12C3 = wpoly_c3_div_nat(L, wpoly_c3_add(L, c3, c4), 2)

    dsI = SI.rect_side(S, sLoN, sHiN, Dr)
    deI = SI.rect_side(S, eLoN, eHiN, Dr)
    _, _, _, pPosW, pNegW = ec.build_wpoly_tables(S, L, sqrt2I, dsI, deI, alpha_int)
    print(f"  [2] Built WPolyC3 (m11/12/22) + WPolyI (pPos/pNeg) in {time.time() - t0:.2f}s")

    # 3. Cone check!
    t1 = time.time()
    m11col = wpoly_c3_collapse(S, L, hsI, m11C3)
    m12col = wpoly_c3_collapse(S, L, hsigI, m12C3)
    m22col = wpoly_c3_collapse(S, L, heI, m22C3)
    # wStart/Dw <= -9 / (8 * p0^2) -> for p0=60, -9/(8*3600) = -1/3200 -> Dw=3200, wStart=-1, wEnd=3200
    Dw, wStart, wEnd = 3200, -1, 3200
    ws = find_cone_partition(S, L, m11col, m12col, m22col, pPosW, pNegW, wStart, wEnd, p0, Dw, 1)
    print(f"  [3] Cone partition (p0={p0}, Dw={Dw}): {len(ws)-1} slices {ws} in {time.time()-t1:.2f}s -> PASS!")

    # 4. Isolated subgrid check!
    t2 = time.time()
    roots = build_dyadic_roots(S, M, sqrt2I)
    rhoI = SI.of_int(S, 3).sub(sqrt2I.smul(2))
    rho2I = rhoI.mul(S, rhoI)
    rho2_pows = [SI.of_int(S, 1)]
    for _ in range(35): rho2_pows.append(rho2_pows[-1].mul(S, rho2I))
    rho_pows = [SI.of_int(S, 1)]
    for _ in range(65): rho_pows.append(rho_pows[-1].mul(S, rhoI))

    def check_iso_subgrid(nS, nE):
        DrC = Dr * nS * nE
        Keps = math.ceil((p0 - eLoN / Dr) / 2)
        Ksig = math.ceil(p0 - sLoN / Dr)
        hZero = SI(0, 0)
        for i in range(nS):
            csLo = (sLoN * nS + i * (sHiN - sLoN)) * nE
            csHi = (sLoN * nS + (i + 1) * (sHiN - sLoN)) * nE
            for j in range(nE):
                ceLo = (eLoN * nE + j * (eHiN - eLoN)) * nS
                ceHi = (eLoN * nE + (j + 1) * (eHiN - eLoN)) * nS
                kapI = iso_kappa_gen_i(S, M, roots, csLo, csHi, ceLo, ceHi, DrC)
                cdsI = SI.rect_side(S, csLo, csHi, DrC)
                cdeI = SI.rect_side(S, ceLo, ceHi, DrC)
                dSI = cdsI.sub(sMid)
                dEI = cdeI.sub(eMid)
                dsigI = cdsI.add(cdeI).div_nat(2).sub(sigMid)
                dS2I, dE2I, dsig2I = dSI.mul(S, dSI), dEI.mul(S, dEI), dsigI.mul(S, dsigI)
                dsTM, deTM = TM2.const(cdsI), TM2.const(cdeI)
                cEpsTM = deTM.mul(S, hZero, deTM.sub(TM2.of_int(S, 3)))
                cSigTM = dsTM.mul(S, hZero, dsTM.sub(TM2.of_int(S, 3)))
                z4 = TM2.zero()
                dI = cdeI.sub(cdsI)
                PTM = TM2.const(dI.mul(S, dI).div_nat(4).neg())
                cPowsE = [TM2.of_int(S, 1)]
                for _ in range(L // 2): cPowsE.append(cPowsE[-1].mul(S, hZero, cEpsTM))
                qPos = ec.collapse_c_tm2(S, L, hZero, pPosW, cSigTM)
                qNeg = ec.collapse_c_tm2(S, L, hZero, pNegW, cSigTM)
                csE, okE = ec.diag_ode_even_tm2(S, hZero, deTM, cEpsTM, z4, 0, Keps)
                csS, okS = ec.diag_ode_odd_tm2(S, hZero, dsTM, cSigTM, z4, PTM, 0, Ksig, False)
                if not (okE and okS): return False
                e11 = even_head_c3_fast(S, L, hZero, dSI, dS2I, deTM, cPowsE, rho2_pows, csE, Keps, m11C3)
                e12 = even_head_c3_fast(S, L, hZero, dsigI, dsig2I, deTM, cPowsE, rho2_pows, csE, Keps, m12C3)
                e22 = even_head_c3_fast(S, L, hZero, dEI, dE2I, deTM, cPowsE, rho2_pows, csE, Keps, m22C3)
                sVal = TM2.zero()
                for k in range(Ksig - 1, -1, -1):
                    w = csS[k].smul_i(S, rho_pows[k])
                    pTM = dsTM.add(TM2.of_int(S, k))
                    v = ec.horner_tm2(S, hZero, qPos if k % 2 == 0 else qNeg, pTM)
                    sVal = sVal.add(w.mul(S, hZero, v))
                a11 = e11.add(sVal.smul_i(S, kapI))
                if not ec.tm2_is_psd(S, hZero, a11, e12, e22):
                    return False
        return True

    for (nS, nE) in [(1, 1), (2, 2), (4, 4), (6, 6), (8, 8), (12, 12)]:
        if check_iso_subgrid(nS, nE):
            print(f"  [4] checkIsoFastSubGridC3 ({nS}x{nE} = {nS*nE} cells): PASS in {time.time()-t2:.2f}s!")
            break
    else:
        print("  [4] checkIsoFastSubGridC3 FAILED up to 12x12!")
        return

    # 5. Even continuum C3 + Odd continuum
    t3 = time.time()
    dS_sym, dS_sq = si_sym_half(hsI), si_sq_half(S, hsI)
    dSig_sym, dSig_sq = si_sym_half(hsigI), si_sq_half(S, hsigI)
    dE_sym, dE_sq = si_sym_half(heI), si_sq_half(S, heI)

    def check_even_box_c3(ell, loN, hiN, Dd, K):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = ec.diag_ode_even_tm2(S, hI, dTM, cTM, c4TM, ell, K)
        if not ok: return False
        e11 = even_head_c3_fast(S, L, hI, dS_sym, dS_sq, dTM, cPows, rho2_pows, cs, K, m11C3)
        e12 = even_head_c3_fast(S, L, hI, dSig_sym, dSig_sq, dTM, cPows, rho2_pows, cs, K, m12C3)
        e22 = even_head_c3_fast(S, L, hI, dE_sym, dE_sq, dTM, cPows, rho2_pows, cs, K, m22C3)
        return ec.tm2_is_psd(S, hI, e11, e12, e22)

    tot_e = 0
    for ell in range(0, p0, 2):
        dmin = 3 if ell == 0 else ell + 1
        cur = Fraction(dmin)
        boxes = []
        while cur < p0:
            K = math.ceil((p0 - cur) / 2)
            w = min(Fraction(p0) - cur, Fraction(8) if cur >= dmin + 4 else Fraction(2))
            while True:
                hi = min(Fraction(p0), cur + w)
                den = math.lcm(cur.denominator, hi.denominator)
                if check_even_box_c3(ell, int(cur * den), int(hi * den), den, K):
                    boxes.append((int(cur * den), int(hi * den), den, K))
                    cur = hi
                    break
                w /= 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"EVEN C3 ell={ell} failed at {float(cur)}")
        tot_e += len(boxes)
    print(f"  [5] checkEvenContinuumFastC3 (ell=0..{p0-2}): {tot_e} boxes in {time.time()-t3:.2f}s -> PASS!")

    t4 = time.time()
    δI = deI.sub(dsI)
    PTM_glob = TM2.const(δI.mul(S, δI).div_nat(4).neg())
    def check_odd_box(ell, loN, hiN, Dd, K, is_pole):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_int(S, ell + 1)) if is_pole else TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        qP = ec.collapse_c_tm2(S, L, hI, pPosW, cTM)
        qN = ec.collapse_c_tm2(S, L, hI, pNegW, cTM)
        cs, ok = ec.diag_ode_odd_tm2(S, hI, dTM, cTM, c4TM, PTM_glob, ell, K, is_pole)
        if not ok: return False
        acc = TM2.zero()
        for k in range(K - 1, -1, -1):
            w = cs[k].smul_i(S, rho_pows[k])
            pTM = dTM.add(TM2.of_int(S, k))
            v = ec.horner_tm2(S, hI, qP if (ell + k) % 2 == 0 else qN, pTM)
            acc = acc.add(w.mul(S, hI, v))
        return acc.is_nonneg(S, hI)

    tot_o = 0
    for ell in range(0, p0 - 1):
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
                if check_odd_box(ell, int(cur * den), int(hi * den), den, K, is_pole):
                    boxes.append((int(cur * den), int(hi * den), den, K, is_pole))
                    cur = hi
                    first = False
                    break
                w /= 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"ODD ell={ell} failed at {float(cur)} pole={is_pole}")
        tot_o += len(boxes)
    print(f"  [6] checkOddContinuumFastTM2 (ell=0..{p0-2}): {tot_o} boxes in {time.time()-t4:.2f}s -> PASS!")
    print(f"=== ALL 6 CHECKS 100% GREEN! Total boxes = {tot_e + tot_o} (total time {time.time()-t0:.1f}s) ===")


if __name__ == "__main__":
    p = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/0eaccc61-c967-4fd1-9487-ae17eda692eb/scratch/edge_bot_left_L15.json"
    # Test on [0.5169, 0.5171] x [1.3997, 1.4003] around edge_bot_left (0.5170, 1.4000)!
    test_cert(p, 5169, 5171, 13997, 14003, 10000)
