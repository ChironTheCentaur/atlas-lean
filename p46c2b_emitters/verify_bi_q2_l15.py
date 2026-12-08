#!/usr/bin/env python3
"""
Exact Python mirror of `Bootstrap3DBiCenteredCert.lean`:
  - Entrywise 2x2 PSD cone on `WPolyC3` (`allPsdConePartitionC3`)
  - 9-pt Bernstein cone on `WPolyQ2` (`allNonnegConePartitionQ2`)
  - Centered `pmTableC3` / `rpTableC3` + `WPolyQ2` (`(t_sig, t_del) -> (ts, te)`)
  - `Quad2` Isolated block (`M=40` dyadic roots + `lnIsoBaseI` + `Real.exp_bound` + 9-pt Bernstein)
  - Correlated `TM2Quad2` Even continuum + 9-pt Bernstein `WPolyQ2` Odd continuum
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
import test_all_centered_l15 as t
import emit_l15_fast_cert as ec
import emit_c3_cert as c3
import p46c1_phase_a as pa

SI, TM2, Quad2 = ec.SI, ec.TM2, t.Quad2


def bi_to_q2(L: int, B):
    """Exact linear coordinate conversion (t_sig, t_del) = ((ts+te)/2, te-ts) -> (ts, te)."""
    u00, u10, u01, u20, u11, u02, urem = B
    w00 = u00
    ws = ec.wp_sub(L, ec.wp_div_nat(L, u10, 2), u01)
    we = ec.wp_add(L, ec.wp_div_nat(L, u10, 2), u01)
    wss = ec.wp_add(L, ec.wp_sub(L, ec.wp_div_nat(L, u20, 4), ec.wp_div_nat(L, u11, 2)), u02)
    wse = ec.wp_sub(L, ec.wp_div_nat(L, u20, 2), ec.wp_smul_int(L, u02, 2))
    wee = ec.wp_add(L, ec.wp_add(L, ec.wp_div_nat(L, u20, 4), ec.wp_div_nat(L, u11, 2)), u02)
    return (w00, ws, we, wss, wse, wee, urem)


def wp_smul_int(L: int, W, c: int):
    return [[ec.wp_coeff(W, i, j).smul(c) for j in range(L + 1 - 2 * i)] for i in range(L // 2 + 1)]


def bi_to_q2_clean(L: int, B):
    u00, u10, u01, u20, u11, u02, urem = B
    w00 = u00
    ws = ec.wp_sub(L, ec.wp_div_nat(L, u10, 2), u01)
    we = ec.wp_add(L, ec.wp_div_nat(L, u10, 2), u01)
    wss = ec.wp_add(L, ec.wp_sub(L, ec.wp_div_nat(L, u20, 4), ec.wp_div_nat(L, u11, 2)), u02)
    wse = ec.wp_sub(L, ec.wp_div_nat(L, u20, 2), wp_smul_int(L, u02, 2))
    wee = ec.wp_add(L, ec.wp_add(L, ec.wp_div_nat(L, u20, 4), ec.wp_div_nat(L, u11, 2)), u02)
    return (w00, ws, we, wss, wse, wee, urem)


def is_nonneg_bern9_si(S: int, hsI: SI, heI: SI, c0, cs, ce, css, cse, cee, rem) -> bool:
    c0r = c0.add(rem)
    aS = cs.mul(S, hsI); aE = ce.mul(S, heI)
    aSS = css.mul(S, hsI.mul(S, hsI)); aSE = cse.mul(S, hsI.mul(S, heI)); aEE = cee.mul(S, heI.mul(S, heI))
    wx, wx2 = (-1, 0, 1), (1, -1, 1)
    for i in range(3):
        for j in range(3):
            v = (c0r.add(aS.smul(wx[i])).add(aE.smul(wx[j]))
                 .add(aSS.smul(wx2[i])).add(aSE.smul(wx[i] * wx[j])).add(aEE.smul(wx2[j])))
            if v.lo < 0:
                return False
    return True


def check_cone_slice_q2(S, L, hsI, hsigI, heI, m11C3, m12C3, m22C3, pPosQ2, pNegQ2, wLoN, wHiN, p0N, Dw, Dp):
    g11 = t.cone_grid_c3(S, L, hsI, m11C3, wLoN, wHiN, p0N, Dw, Dp)
    g12 = t.cone_grid_c3(S, L, hsigI, m12C3, wLoN, wHiN, p0N, Dw, Dp)
    g22 = t.cone_grid_c3(S, L, heI, m22C3, wLoN, wHiN, p0N, Dw, Dp)
    gPs = [t.cone_bern_shift_grid(L, pPosQ2[k], wLoN, wHiN, p0N, Dw, Dp) for k in range(7)]
    gNs = [t.cone_bern_shift_grid(L, pNegQ2[k], wLoN, wHiN, p0N, Dw, Dp) for k in range(7)]
    dC = L // 2
    for r in range(dC + 1):
        for s in range(L + 1):
            a, b, c = g11[r][s], g12[r][s], g22[r][s]
            if a.lo < 0 or c.lo < 0: return False
            mb = t.si_max_abs(b)
            if a.lo * c.lo < mb * mb: return False
            if not is_nonneg_bern9_si(S, hsI, heI, *(gPs[k][r][s] for k in range(7))): return False
            if not is_nonneg_bern9_si(S, hsI, heI, *(gNs[k][r][s] for k in range(7))): return False
    return True


def tm2_div_nat(X: TM2, q: int) -> TM2:
    return TM2(X.c0.div_nat(q), X.c1.div_nat(q), X.c2.div_nat(q), X.rem.div_nat(q))


def tm2_quad_mul(S, hD, hs, he, A, B):
    def mul(x, y): return x.mul(S, hD, y)
    def add(x, y): return x.add(y)
    def smul(x, iv): return x.smul_i(S, iv)
    c0 = mul(A[0], B[0])
    cs = add(mul(A[0], B[1]), mul(A[1], B[0]))
    ce = add(mul(A[0], B[2]), mul(A[2], B[0]))
    css = add(add(mul(A[0], B[3]), mul(A[1], B[1])), mul(A[3], B[0]))
    cse = add(add(mul(A[0], B[4]), mul(A[1], B[2])), add(mul(A[2], B[1]), mul(A[4], B[0])))
    cee = add(add(mul(A[0], B[5]), mul(A[2], B[2])), mul(A[5], B[0]))
    s1, e1 = t.si_sym(hs), t.si_sym(he)
    s2 = hs.mul(S, hs); e2 = he.mul(S, he)
    s3 = s2.mul(S, hs); s2e = s2.mul(S, he); se2 = hs.mul(S, e2); e3 = e2.mul(S, he)
    s4 = s2.mul(S, s2); s3e = s3.mul(S, he); s2e2 = s2.mul(S, e2); se3 = hs.mul(S, e3); e4 = e2.mul(S, e2)
    r30 = smul(add(mul(A[1], B[3]), mul(A[3], B[1])), SI(-s3.hi, s3.hi))
    r21 = smul(add(add(mul(A[1], B[4]), mul(A[2], B[3])), add(mul(A[3], B[2]), mul(A[4], B[1]))), SI(-s2e.hi, s2e.hi))
    r12 = smul(add(add(mul(A[1], B[5]), mul(A[2], B[4])), add(mul(A[4], B[2]), mul(A[5], B[1]))), SI(-se2.hi, se2.hi))
    r03 = smul(add(mul(A[2], B[5]), mul(A[5], B[2])), SI(-e3.hi, e3.hi))
    r40 = smul(mul(A[3], B[3]), SI(0, s4.hi))
    r31 = smul(add(mul(A[3], B[4]), mul(A[4], B[3])), SI(-s3e.hi, s3e.hi))
    r22 = smul(add(add(mul(A[3], B[5]), mul(A[4], B[4])), mul(A[5], B[3])), SI(0, s2e2.hi))
    r13 = smul(add(mul(A[4], B[5]), mul(A[5], B[4])), SI(-se3.hi, se3.hi))
    r04 = smul(mul(A[5], B[5]), SI(0, e4.hi))
    def poly_rng(X):
        return (X[0].add(smul(X[1], s1)).add(smul(X[2], e1))
                .add(smul(X[3], SI(0, s2.hi))).add(smul(X[4], s1.mul(S, e1))).add(smul(X[5], SI(0, e2.hi))))
    pA, pB = poly_rng(A), poly_rng(B)
    tr = add(add(mul(pA, B[6]), mul(A[6], pB)), mul(A[6], B[6]))
    rem = r30.add(r21).add(r12).add(r03).add(r40).add(r31).add(r22).add(r13).add(r04).add(tr)
    return (c0, cs, ce, css, cse, cee, rem)


def tm2_quad_is_nonneg(S, hD, hs, he, Q):
    wx = (-1, 0, 1); wx2 = (1, -1, 1)
    c0r = Q[0].add(Q[6])
    a_s = Q[1].smul_i(S, hs); a_e = Q[2].smul_i(S, he)
    a_ss = Q[3].smul_i(S, hs.mul(S, hs)); a_se = Q[4].smul_i(S, hs.mul(S, he)); a_ee = Q[5].smul_i(S, he.mul(S, he))
    for i in range(3):
        for j in range(3):
            v = (c0r.add(a_s.smul_int(wx[i])).add(a_e.smul_int(wx[j]))
                 .add(a_ss.smul_int(wx2[i])).add(a_se.smul_int(wx[i]*wx[j])).add(a_ee.smul_int(wx2[j])))
            if not v.is_nonneg(S, hD):
                return False
    return True


def eval_odd_q2_quad2_head(S, L, hs, he, tsGlob, teGlob, dQ, cPowsQ, rhoPows, csQ, K, pPosQ2, pNegQ2):
    qP = [t.collapse_wpoly_quad2(S, L, pPosQ2[idx], cPowsQ) for idx in range(7)]
    qN = [t.collapse_wpoly_quad2(S, L, pNegQ2[idx], cPowsQ) for idx in range(7)]
    vals = [Quad2.zero() for _ in range(7)]
    for k in range(K - 1, -1, -1):
        w = csQ[k].smul_i(S, rhoPows[k])
        pQ = dQ.add(Quad2.of_int(S, k))
        qSet = qP if (k % 2 == 0) else qN
        for idx in range(7):
            vals[idx] = vals[idx].add(w.mul(S, hs, he, t.horner_quad2(S, hs, he, qSet[idx], pQ)))
    tS2 = tsGlob.mul(S, hs, he, tsGlob)
    tSE = tsGlob.mul(S, hs, he, teGlob)
    tE2 = teGlob.mul(S, hs, he, teGlob)
    main = (vals[0]
            .add(tsGlob.mul(S, hs, he, vals[1]))
            .add(teGlob.mul(S, hs, he, vals[2]))
            .add(tS2.mul(S, hs, he, vals[3]))
            .add(tSE.mul(S, hs, he, vals[4]))
            .add(tE2.mul(S, hs, he, vals[5])))
    vrRng = vals[6].range(S, hs, he)
    return Quad2(main.c0, main.cs, main.ce, main.css, main.cse, main.cee, main.rem.add(vrRng))


def run_verify(json_path: str, sLoN: int, sHiN: int, eLoN: int, eHiN: int, Dr: int,
               S_exp: int = 35, D_exp: int = 25, p0: int = 60, M: int = 40):
    t0 = time.time()
    rec = json.loads(Path(json_path).read_text())
    L, S, D_alpha = int(rec["lambda"]), 10 ** S_exp, 10 ** D_exp
    alpha_rats = [Fraction(int(n), int(d)) for n, d in rec["alpha_rational_220bit"]]
    n_comp = len(alpha_rats) // 5
    alpha_int = [[round(alpha_rats[c * n_comp + j] * D_alpha) for j in range(n_comp)] for c in range(5)]
    sqrt2I = ec.isqrt_interval(2, S)
    odd_keys, even_keys = pa.deriv_basis_keys(L)
    keysO = [(y // 2, m) for (m, y) in odd_keys]
    keysE = [(y // 2, m) for (m, y) in even_keys]

    print(f"\n=== {Path(json_path).name} (L={L}) on [{sLoN/Dr:.6f}, {sHiN/Dr:.6f}] x [{eLoN/Dr:.6f}, {eHiN/Dr:.6f}] ===")
    idI = c3.check_id_rect_c3(S, L, keysO, keysE, alpha_int, sLoN, sHiN, eLoN, eHiN, Dr)
    print(f"  [1] ID: [{idI.lo/(S*D_alpha):.6f}, {idI.hi/(S*D_alpha):.6f}] -> {'PASS' if idI.lo > 0 else 'FAIL'}")
    assert idI.lo > 0

    t1 = time.time()
    rlog = [sqrt2I.smul(2), sqrt2I.smul(-2)]
    for n in range(L - 1): rlog.append(rlog[n + 1].neg().add(rlog[n].smul(4 * (n + 1) ** 2 + 2 * (n + 1))))
    rderiv = [ec.wpoly_zero(L) for _ in range(L + 1)]
    rderiv[0][0][0] = SI.of_int(S, 1)
    for n in range(L):
        for j in range(n + 1):
            cI = rlog[j].smul(math.comb(n, j))
            for p_deg in range(n - j + 1):
                rderiv[n + 1][0][p_deg + 1] = rderiv[n + 1][0][p_deg + 1].add(cI.mul(S, rderiv[n - j][0][p_deg]))
    rtay = [ec.wp_div_nat(L, rderiv[k], math.factorial(k)) for k in range(L + 1)]
    # eqT
    rows = [rtay]; sp1I = SI.of_int(S, 1)
    for q1 in range(L // 2):
        M_ = L - 2 * (q1 + 1); row1 = rows[q1]; row2 = rows[q1 - 1] if q1 > 0 else []
        yy1, twoq1, twoq2, piv = 2 * q1 * (2 * q1 - 1), 2 * q1, (2 * (q1 - 1) if q1 > 0 else 0), (q1 + 1) ** 2
        cur_row = []
        for m in range(M_ + 1):
            deg_m = 2 * (q1 + 1) + m; wp = ec.wpoly_zero(deg_m)
            p1_m1 = row1[m - 1] if m >= 1 else []; p1_m = row1[m] if m < len(row1) else []
            p1_p1 = row1[m + 1] if m + 1 < len(row1) else []; p1_p2 = row1[m + 2] if m + 2 < len(row1) else []
            p2_p1 = row2[m + 1] if m + 1 < len(row2) else []; p2_p2 = row2[m + 2] if m + 2 < len(row2) else []
            for i in range(deg_m // 2 + 1):
                for j in range(deg_m + 1 - 2 * i):
                    c1_m1 = ec.wp_coeff(p1_m1, i, j) if m >= 1 else SI(0, 0); c1_m = ec.wp_coeff(p1_m, i, j)
                    c1_mC = ec.wp_coeff(p1_m, i - 1, j) if i > 0 else SI(0, 0)
                    c1_p1 = ec.wp_coeff(p1_p1, i, j); c1_p2 = ec.wp_coeff(p1_p2, i, j)
                    c2_p1 = ec.wp_coeff(p2_p1, i, j); c2_p2 = ec.wp_coeff(p2_p2, i, j)
                    d2_10 = c1_p2.smul((m + 2) * (m + 1)); d2_11 = c1_p1.smul((m + 1) * m) if m >= 1 else SI(0, 0)
                    d2_12 = c1_m.smul(m * (m - 1)) if m >= 2 else SI(0, 0); d2_13 = c1_m1.smul((m - 1) * (m - 2)) if m >= 3 else SI(0, 0)
                    d2_20 = c2_p2.smul((m + 2) * (m + 1)); d2_21 = c2_p1.smul((m + 1) * m) if m >= 1 else SI(0, 0)
                    d1_10 = c1_p1.smul(m + 1); d1_11 = c1_m.smul(m) if m >= 1 else SI(0, 0); d1_12 = c1_m1.smul(m - 1) if m >= 2 else SI(0, 0)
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
    eqT = rows

    sMid, hsI = c3.rect_mid_i(S, sLoN, sHiN, Dr), c3.rect_half_i(S, sLoN, sHiN, Dr)
    eMid, heI = c3.rect_mid_i(S, eLoN, eHiN, Dr), c3.rect_half_i(S, eLoN, eHiN, Dr)
    sigMid = SI.of_rat(S, sLoN + sHiN + eLoN + eHiN, 4 * Dr)
    hsigI = SI.of_rat(S, (sHiN - sLoN) + (eHiN - eLoN), 4 * Dr)
    delMid = SI.of_rat(S, (eLoN + eHiN) - (sLoN + sHiN), 2 * Dr)
    hdelI = SI.of_rat(S, (eHiN - eLoN) + (sHiN - sLoN), 2 * Dr)

    m11C3 = c3.channel_pair_c3(S, L, keysO, alpha_int[0], sMid, hsI, eqT)
    m22C3 = c3.channel_pair_c3(S, L, keysO, alpha_int[1], eMid, heI, eqT)
    m12C3 = c3.wpoly_c3_div_nat(L, c3.wpoly_c3_add(L, c3.channel_pair_c3(S, L, keysO, alpha_int[3], sigMid, hsigI, eqT),
                                                  c3.channel_pair_c3(S, L, keysE, alpha_int[4], sigMid, hsigI, eqT)), 2)
    pmTC3, rpTC3 = t.build_pm_rp_c3(S, L, rtay, delMid, hdelI)
    o2Q2 = bi_to_q2_clean(L, t.channel_pair_bi(S, L, keysO, alpha_int[2], sigMid, hsigI, hdelI, pmTC3))
    o3Q2 = bi_to_q2_clean(L, t.channel_pair_bi(S, L, keysO, alpha_int[3], sigMid, hsigI, hdelI, rpTC3))
    o4Q2 = bi_to_q2_clean(L, t.channel_pair_bi(S, L, keysE, alpha_int[4], sigMid, hsigI, hdelI, rpTC3))
    rpDiffQ2 = t.wpoly_bi_sub(L, o3Q2, o4Q2)
    pPosQ2 = t.wpoly_bi_add(L, o2Q2, rpDiffQ2)
    pNegQ2 = t.wpoly_bi_sub(L, rpDiffQ2, o2Q2)
    print(f"  [2] Tables (eqT + pmTC3/rpTC3 + m11/12/22 C3 + pPos/pNeg Q2): {time.time()-t1:.2f}s")

    # [3] Cone
    t2 = time.time()
    Dw, wStart, wEnd = 3200, -1, 3200
    ws = [wStart]; cur = wStart
    while cur < wEnd:
        step = wEnd - cur
        while not check_cone_slice_q2(S, L, hsI, hsigI, heI, m11C3, m12C3, m22C3, pPosQ2, pNegQ2, cur, cur + step, p0, Dw, 1):
            step //= 2
            if step == 0: raise RuntimeError(f"Cone failed at w={cur}/{Dw}")
        cur += step; ws.append(cur)
    print(f"  [3] Cone (entrywise C3 + 9pt Bern Q2): {len(ws)-1} slices {ws} in {time.time()-t2:.2f}s -> PASS!")

    # [4] Iso Quad2
    t3 = time.time()
    roots = c3.build_dyadic_roots(S, M, sqrt2I)
    lnB = t.ln_iso_base_i(S, M, roots)
    rhoI = SI.of_int(S, 3).sub(sqrt2I.smul(2)); rho2I = rhoI.mul(S, rhoI)
    rho2_pows = [SI.of_int(S, 1)]
    for _ in range(35): rho2_pows.append(rho2_pows[-1].mul(S, rho2I))
    rho_pows = [SI.of_int(S, 1)]
    for _ in range(65): rho_pows.append(rho_pows[-1].mul(S, rhoI))

    def check_iso(nS, nE):
        DrC = Dr * nS * nE
        Keps = math.ceil((p0 - eLoN / Dr) / 2); Ksig = math.ceil(p0 - sLoN / Dr)
        one, z = SI.of_int(S, 1), SI(0, 0)
        for i in range(nS):
            csLo = (sLoN * nS + i * (sHiN - sLoN)) * nE; csHi = (sLoN * nS + (i + 1) * (sHiN - sLoN)) * nE
            sC, hsC = c3.rect_mid_i(S, csLo, csHi, DrC), c3.rect_half_i(S, csLo, csHi, DrC)
            for j in range(nE):
                ceLo = (eLoN * nE + j * (eHiN - eLoN)) * nS; ceHi = (eLoN * nE + (j + 1) * (eHiN - eLoN)) * nS
                eC, heC = c3.rect_mid_i(S, ceLo, ceHi, DrC), c3.rect_half_i(S, ceLo, ceHi, DrC)
                dsQ = Quad2(sC, one, z, z, z, z, z); deQ = Quad2(eC, z, one, z, z, z, z)
                tsGlob = Quad2(sC.sub(sMid), one, z, z, z, z, z); teGlob = Quad2(eC.sub(eMid), z, one, z, z, z, z)
                tSigGlob = Quad2(sC.add(eC).div_nat(2).sub(sigMid), SI.of_rat(S, 1, 2), SI.of_rat(S, 1, 2), z, z, z, z)
                cEpsQ = deQ.mul(S, hsC, heC, deQ.sub(Quad2.of_int(S, 3)))
                cSigQ = dsQ.mul(S, hsC, heC, dsQ.sub(Quad2.of_int(S, 3)))
                delQ = deQ.sub(dsQ); PQ = delQ.mul(S, hsC, heC, delQ).div_nat(4).neg()
                cPowsE = [Quad2.of_int(S, 1)]
                for _ in range(L // 2): cPowsE.append(cPowsE[-1].mul(S, hsC, heC, cEpsQ))
                cPowsS = [Quad2.of_int(S, 1)]
                for _ in range(L // 2): cPowsS.append(cPowsS[-1].mul(S, hsC, heC, cSigQ))
                csE, okE = t.diag_ode_even_q2(S, hsC, heC, deQ, cEpsQ, Quad2.zero(), 0, Keps)
                csS, okS = t.diag_ode_odd_q2(S, hsC, heC, dsQ, cSigQ, Quad2.zero(), PQ, 0, Ksig)
                if not (okE and okS): return False
                e11 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, tsGlob, deQ, cPowsE, rho2_pows, csE, Keps, m11C3)
                e12 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, tSigGlob, deQ, cPowsE, rho2_pows, csE, Keps, m12C3)
                e22 = t.eval_wpoly_c3_quad2_head(S, L, hsC, heC, teGlob, deQ, cPowsE, rho2_pows, csE, Keps, m22C3)
                sVal = eval_odd_q2_quad2_head(S, L, hsC, heC, tsGlob, teGlob, dsQ, cPowsS, rho_pows, csS, Ksig, pPosQ2, pNegQ2)
                kapQ = t.iso_kappa_quad2(S, M, roots, lnB, csLo, csHi, ceLo, ceHi, DrC, hsC, heC)
                a11 = e11.add(sVal.mul(S, hsC, heC, kapQ))
                detQ = a11.mul(S, hsC, heC, e22).sub(e12.mul(S, hsC, heC, e12))
                if not (a11.is_nonneg_bern(S, hsC, heC) and e22.is_nonneg_bern(S, hsC, heC) and detQ.is_nonneg_bern(S, hsC, heC)):
                    return False
        return True

    for (nS, nE) in [(1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (4, 4)]:
        if check_iso(nS, nE):
            print(f"  [4] Quad2 Iso ({nS}x{nE}={nS*nE} cells): PASS in {time.time()-t3:.2f}s!")
            break
    else:
        raise RuntimeError("Iso failed")

    # [5] Even Continuum Correlated TM2Quad2
    t4 = time.time()
    def eval_c3_4(hI, dTM, cPows, cs, K, W):
        return tuple(c3.even_head_scalar_go(S, hI, dTM, c3.collapse_with_cpows(S, L, hI, W[k], cPows), rho2_pows, cs, K)
                     for k in range(4))
    def check_even_box(ell, loN, hiN, Dd, K):
        hI = SI.of_rat(S, hiN - loN, Dd); dTM = TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = ec.diag_ode_even_tm2(S, hI, dTM, cTM, c4TM, ell, K)
        if not ok: return False
        a = eval_c3_4(hI, dTM, cPows, cs, K, m11C3)
        b = eval_c3_4(hI, dTM, cPows, cs, K, m12C3)
        c = eval_c3_4(hI, dTM, cPows, cs, K, m22C3)
        z = TM2.zero()
        Q11 = (a[0], a[1], z, a[2], z, z, a[3])
        Q22 = (c[0], z, c[1], z, z, c[2], c[3])
        b1h = tm2_div_nat(b[1], 2); b2q = tm2_div_nat(b[2], 4); b2h = tm2_div_nat(b[2], 2)
        Q12 = (b[0], b1h, b1h, b2q, b2h, b2q, b[3])
        m1 = tm2_quad_mul(S, hI, hsI, heI, Q11, Q22)
        m2 = tm2_quad_mul(S, hI, hsI, heI, Q12, Q12)
        detQ = tuple(m1[k].sub(m2[k]) for k in range(7))
        return (tm2_quad_is_nonneg(S, hI, hsI, heI, Q11) and
                tm2_quad_is_nonneg(S, hI, hsI, heI, Q22) and
                tm2_quad_is_nonneg(S, hI, hsI, heI, detQ))

    tot_e = 0
    for ell in range(0, p0, 2):
        dmin = 3 if ell == 0 else ell + 1
        cur = Fraction(dmin)
        n_ell = 0
        w = Fraction(1, 4) if ell == 0 else Fraction(2)
        while cur < p0:
            K = math.ceil((p0 - cur) / 2)
            w_max = Fraction(8) if cur >= dmin + 4 else Fraction(2)
            w = min(Fraction(p0) - cur, min(w * 2, w_max))
            while True:
                hi = min(Fraction(p0), cur + w)
                den = math.lcm(cur.denominator, hi.denominator)
                if check_even_box(ell, int(cur * den), int(hi * den), den, K):
                    if ell == 0 and n_ell < 15:
                        print(f"      e0 box {n_ell+1}: [{float(cur):.5f}, {float(hi):.5f}] w={w} ({time.time()-t4:.1f}s)")
                    cur = hi; tot_e += 1; n_ell += 1; break
                w /= 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"EVEN failed ell={ell} Delta={float(cur)}")
        if ell <= 4 or ell % 10 == 0:
            print(f"    even ell={ell}: {n_ell} boxes (cum={tot_e}, {time.time()-t4:.1f}s)")
    print(f"  [5] Even Continuum Correlated TM2Quad2: {tot_e} boxes in {time.time()-t4:.1f}s -> PASS!")

    # [6] Odd Continuum 9-pt Bernstein WPolyQ2 with TM2Lin (a0 + a1 * t_del + rem)
    t5 = time.time()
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

    def tl_zero(): return (TM2.zero(), TM2.zero(), TM2.zero())
    def tl_const(M): return (M, TM2.zero(), TM2.zero())
    def tl_add(A, B): return (A[0].add(B[0]), A[1].add(B[1]), A[2].add(B[2]))
    def tl_neg(A): return (A[0].neg(), A[1].neg(), A[2].neg())
    def tl_smul_tm2(hI, M, X): return (M.mul(S, hI, X[0]), M.mul(S, hI, X[1]), M.mul(S, hI, X[2]))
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

        if is_pole:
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

    def check_odd_box(ell, loN, hiN, Dd, K, is_pole):
        hI = SI.of_rat(S, hiN - loN, Dd)
        dTM = TM2.var(S, SI.of_int(S, ell + 1)) if is_pole else TM2.var(S, SI.of_rat(S, loN, Dd))
        cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
        twoC2 = cTM.smul_int(2)
        c4TM = dTM.sub(TM2.of_int(S, 1)).mul(S, hI, dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
        cPows = [TM2.of_int(S, 1)]
        for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))
        cs, ok = diag_ode_odd_tm2lin(hI, dTM, twoC2, c4TM, ell, K, is_pole)
        if not ok: return False
        qP = [c3.collapse_with_cpows(S, L, hI, pPosQ2[idx], cPows) for idx in range(7)]
        qN = [c3.collapse_with_cpows(S, L, hI, pNegQ2[idx], cPows) for idx in range(7)]
        accQ = [TM2.zero() for _ in range(7)]
        for k in range(K - 1, -1, -1):
            w0, w1, wr = tl_smul_i(rho_pows[k], cs[k])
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
        return tm2_quad_is_nonneg(S, hI, hsI, heI, tuple(accQ))

    tot_o = 0
    for ell in range(0, p0 - 1):
        dmin = 3 if ell == 0 else ell + 1
        cur = Fraction(dmin); first = True; n_ell = 0
        w = Fraction(1, 2) if ell >= 1 else Fraction(1, 2)
        while cur < p0:
            K = math.ceil(p0 - cur)
            is_pole = (first and ell >= 1)
            w_max = Fraction(4) if (not is_pole and cur >= dmin + 4) else (Fraction(1, 2) if is_pole else Fraction(2))
            w = min(Fraction(p0) - cur, min(w * 2, w_max))
            while True:
                hi = min(Fraction(p0), cur + w)
                den = math.lcm(cur.denominator, hi.denominator)
                if check_odd_box(ell, int(cur * den), int(hi * den), den, K, is_pole):
                    cur = hi; first = False; tot_o += 1; n_ell += 1; break
                w /= 2
                if w < Fraction(1, 1024):
                    raise RuntimeError(f"ODD failed ell={ell} Delta={float(cur)} pole={is_pole}")
        if ell <= 4 or ell % 10 == 0:
            print(f"    odd  ell={ell}: {n_ell} boxes (cum={tot_o}, {time.time()-t5:.1f}s)")
    print(f"  [6] Odd Continuum TM2Lin->TM2Quad2 9-pt Bern: {tot_o} boxes in {time.time()-t5:.1f}s -> PASS!")
    print(f"  >>> ALL 6 STAGES 100% GREEN! Cone={len(ws)-1}, Even={tot_e}, Odd={tot_o} ({time.time()-t0:.1f}s) <<<")


if __name__ == "__main__":
    base = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/0eaccc61-c967-4fd1-9487-ae17eda692eb/scratch"
    if len(sys.argv) > 1 and sys.argv[1] == "left_m1_cap":
        run_verify(f"{base}/left_m1_cap_L9.json", 501875, 503000, 1090000, 1097500, 1000000, p0=40)
    else:
        run_verify(f"{base}/edge_bot_mid_L15_cone.json", 51798, 51802, 139998, 140002, 100000)
