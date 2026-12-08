#!/usr/bin/env python3
"""
Fast-mode annotator and Lean 4 pure-kernel emitter targeting `Bootstrap3DFastKernelCert`:
  - `not_isingMixedODE_on_strip_single_fast` (`EvenFastBox`: mode 0/1/2 + split-tail K_tm)
  - `not_isingMixedODE_on_rect_bi_fast` & `not_isingMixedODE_on_rect_bi_fast_halfpole`
    (`EvenFastBox` mode 0/1/2, `OddFastBox` mode 0/1/2/3/4/5 + split-tail K_tm)

Mirrors `Bootstrap3DFastKernelCert.lean` bit-for-bit so every annotated `(mode, K_tm)` box
is guaranteed to pass `by decide +kernel` on the first build.
"""
import math, sys, time
from pathlib import Path

HERE = str(Path(__file__).resolve().parent)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
_RUNNER = "/home/antigravity/p46c1-runner-wt/p46c1_runner"
if Path(_RUNNER).is_dir() and _RUNNER not in sys.path:
    sys.path.append(_RUNNER)

import emit_l15_fast_cert as ec
import emit_c3_cert as c3
import verify_bi_q2_l15 as vbq
import emit_bi_q2_lean as E

SI, TM2 = ec.SI, ec.TM2


# ---------------------------------------------------------------------------
# Bit-for-bit mirrors of `WPolyC3.collapse` & `WPolyQ2.collapse`
# ---------------------------------------------------------------------------

def wpoly_linear_comb(S: int, L: int, terms):
    """Exact mirror of `WPolyI.linearCombF S L terms`."""
    out = ec.wpoly_zero(L)
    for i in range(L // 2 + 1):
        for j in range(L + 1 - 2 * i):
            acc = SI(0, 0)
            for (cI, W) in terms:
                acc = acc.add(cI.mul(S, ec.wp_coeff(W, i, j)))
            out[i][j] = acc
    return out


def wpoly_c3_collapse(S: int, L: int, hI: SI, W):
    """Exact mirror of `WPolyC3.collapse S L hI W`."""
    oneI = SI.of_int(S, 1)
    symH = c3.si_sym_half(hI)
    sqH = c3.si_sq_half(S, hI)
    return wpoly_linear_comb(S, L, [
        (oneI, W[0]), (symH, W[1]), (sqH, W[2]), (oneI, W[3])
    ])


def wpoly_q2_collapse(S: int, L: int, hsI: SI, heI: SI, W):
    """Exact mirror of `WPolyQ2.collapse S L hsI heI W`."""
    oneI = SI.of_int(S, 1)
    symS = c3.si_sym_half(hsI)
    symE = c3.si_sym_half(heI)
    sqS = c3.si_sq_half(S, hsI)
    sqE = c3.si_sq_half(S, heI)
    hse = hsI.mul(S, heI)
    symSE = SI(-hse.hi, hse.hi)
    return wpoly_linear_comb(S, L, [
        (oneI, W[0]), (symS, W[1]), (symE, W[2]),
        (sqS, W[3]), (symSE, W[4]), (sqE, W[5]), (oneI, W[6]),
    ])


# ---------------------------------------------------------------------------
# Bit-for-bit mirrors of `FastOps`, `SplitEvenODE`, `SplitOddODE`
# ---------------------------------------------------------------------------

def si_ne_zero(iv: SI) -> bool:
    return iv.lo > 0 or iv.hi < 0


def si_div(S: int, a: SI, b: SI) -> SI:
    return a.div(S, b)


def tm2_add_rem(M: TM2, rI: SI) -> TM2:
    return TM2(M.c0, M.c1, M.c2, M.rem.add(rI))


def tm2_of_rem(rI: SI) -> TM2:
    return TM2(SI(0, 0), SI(0, 0), SI(0, 0), rI)


def tm2_mul_fast(S: int, hI: SI, h3I: SI, h4I: SI, M: TM2, N: TM2) -> TM2:
    # Exact mirror of `TM2.mulFast`: identical to `M.mul(S, hI, N)` with precomputed h3I, h4I
    c0 = M.c0.mul(S, N.c0)
    c1 = M.c0.mul(S, N.c1).add(M.c1.mul(S, N.c0))
    c2 = M.c0.mul(S, N.c2).add(M.c1.mul(S, N.c1)).add(M.c2.mul(S, N.c0))
    d3 = M.c1.mul(S, N.c2).add(M.c2.mul(S, N.c1)).mul(S, h3I)
    d4 = M.c2.mul(S, N.c2).mul(S, h4I)
    zeroH = SI(0, hI.hi)
    def poly_rng(X: TM2) -> SI:
        return X.c0.add(X.c1.add(X.c2.mul(S, zeroH)).mul(S, zeroH))
    def zguard(I: SI, getJ):
        if I.lo == 0 and I.hi == 0:
            return SI(0, 0)
        return I.mul(S, getJ())
    t1 = zguard(N.rem, lambda: poly_rng(M))
    t2 = zguard(M.rem, lambda: poly_rng(N))
    t3 = SI(0, 0) if ((M.rem.lo == 0 and M.rem.hi == 0) or (N.rem.lo == 0 and N.rem.hi == 0)) else M.rem.mul(S, N.rem)
    rem = d3.add(d4).add(t1.add(t2)).add(t3)
    return TM2(c0, c1, c2, rem)


def tm2_div_fast(S: int, hI: SI, h3I: SI, h4I: SI, M: TM2, N: TM2):
    rN = N.range(S, hI)
    if not (si_ne_zero(N.c0) and si_ne_zero(rN)):
        return TM2.zero(), False
    q0 = M.c0.div(S, N.c0)
    q1 = M.c1.sub(q0.mul(S, N.c1)).div(S, N.c0)
    q2 = M.c2.sub(q0.mul(S, N.c2)).sub(q1.mul(S, N.c1)).div(S, N.c0)
    Q0 = TM2(q0, q1, q2, SI(0, 0))
    diff = M.sub(tm2_mul_fast(S, hI, h3I, h4I, Q0, N))
    rem = diff.range(S, hI).div(S, rN)
    return TM2(q0, q1, q2, rem), True


def tm2_horner_lin_fast(S: int, h3I: SI, p0I: SI, pRng: SI, qRev):
    """Exact mirror of `TM2.hornerLinFast_go` on pre-reversed `qRev`."""
    acc = TM2.zero()
    for q in qRev:
        ac0 = acc.c0.mul(S, p0I)
        ac1 = acc.c0.add(acc.c1.mul(S, p0I))
        ac2 = acc.c1.add(acc.c2.mul(S, p0I))
        aR = acc.c2.mul(S, h3I).add(SI(0, 0) if (acc.rem.lo == 0 and acc.rem.hi == 0) else acc.rem.mul(S, pRng))
        acc = TM2(ac0, ac1, ac2, aR).add(q)
    return acc


def si_horner_fast(S: int, pI: SI, qRevI) -> SI:
    acc = SI(0, 0)
    for q in qRevI:
        acc = acc.mul(S, pI).add(q)
    return acc


def collapse_rev_tm2(S: int, L: int, W, cPows):
    rows = []
    for j in range(L + 1):
        acc = TM2.zero()
        for k in range((L - j) // 2, -1, -1):
            acc = acc.add(cPows[k].smul_i(S, ec.wp_coeff(W, k, j)))
        rows.append(acc)
    rows.reverse()
    return rows


def collapse_rev_i(S: int, L: int, W, cPowsI):
    rows = []
    for j in range(L + 1):
        acc = SI(0, 0)
        for k in range((L - j) // 2, -1, -1):
            acc = acc.add(ec.wp_coeff(W, k, j).mul(S, cPowsI[k]))
        rows.append(acc)
    rows.reverse()
    return rows


# --- Split Even ODE ---

def diag_r0_i(S, r, twoC2, c4):
    r1 = r.sub(SI.of_int(S, 1)); r2 = r.sub(SI.of_int(S, 2)); r3 = r.sub(SI.of_int(S, 3))
    r12 = r1.mul(S, r2)
    return r.mul(S, r3).mul(S, r12).sub(twoC2.mul(S, r12)).add(c4)


def diag_r2_i(S, r, twoC2, c4):
    u = r.mul(S, r.sub(SI.of_int(S, 1)))
    t1 = u.mul(S, u.add(SI.of_int(S, 2))).smul(-3)
    t2 = twoC2.mul(S, u.smul(3).add(SI.of_int(S, 2)))
    return t1.add(t2).sub(c4.smul(3))


def diag_piv_i(S, dI, ell, n):
    f2 = dI.smul(2).add(SI.of_int(S, n - 3))
    f3 = dI.add(SI.of_int(S, n - ell - 2))
    f4 = dI.add(SI.of_int(S, n + ell - 1))
    return f2.mul(S, f3).mul(S, f4).smul(n)


def diag_r0_tm2_fast(S, hI, h3I, h4I, r, twoC2, c4):
    r1 = r.sub(TM2.of_int(S, 1)); r2 = r.sub(TM2.of_int(S, 2)); r3 = r.sub(TM2.of_int(S, 3))
    r12 = tm2_mul_fast(S, hI, h3I, h4I, r1, r2)
    r03c = tm2_mul_fast(S, hI, h3I, h4I, r, r3).sub(twoC2)
    return tm2_mul_fast(S, hI, h3I, h4I, r03c, r12).add(c4)


def diag_r2_tm2_fast(S, hI, h3I, h4I, r, twoC2, c4):
    u = tm2_mul_fast(S, hI, h3I, h4I, r, r.sub(TM2.of_int(S, 1)))
    t1 = tm2_mul_fast(S, hI, h3I, h4I, u, u.add(TM2.of_int(S, 2))).smul_int(-3)
    t2 = tm2_mul_fast(S, hI, h3I, h4I, twoC2, u.smul_int(3).add(TM2.of_int(S, 2)))
    return t1.add(t2).sub(c4.smul_int(3))


def diag_piv_tm2_fast(S, hI, h3I, h4I, dTM, ell, n):
    f2 = dTM.smul_int(2).add(TM2.of_int(S, n - 3))
    f3 = dTM.add(TM2.of_int(S, n - ell - 2))
    f4 = dTM.add(TM2.of_int(S, n + ell - 1))
    return tm2_mul_fast(S, hI, h3I, h4I, tm2_mul_fast(S, hI, h3I, h4I, f2, f3), f4).smul_int(n)


def even_ode_i_go(S, dI, twoC2I, c4I, ell, Kp, rem, acc):
    for r in range(rem, 0, -1):
        cur = Kp - (r - 1)
        piv = diag_piv_i(S, dI, ell, 2 * cur)
        if not si_ne_zero(piv):
            return [], False
        t1 = diag_r2_i(S, dI.add(SI.of_int(S, 2 * cur - 2)), twoC2I, c4I).mul(S, acc[0] if len(acc) > 0 else SI(0, 0))
        t2 = diag_r2_i(S, dI.add(SI.of_int(S, 2 * cur - 4)).neg(), twoC2I, c4I).neg().mul(S, acc[1] if len(acc) > 1 else SI(0, 0)) if cur >= 2 else SI(0, 0)
        t3 = diag_r0_i(S, dI.add(SI.of_int(S, 2 * cur - 6)).neg(), twoC2I, c4I).neg().mul(S, acc[2] if len(acc) > 2 else SI(0, 0)) if cur >= 3 else SI(0, 0)
        rhs = t1.add(t2).add(t3)
        ck = rhs.neg().div(S, piv)
        acc = [ck] + acc
    return acc, True


def even_ode_split(S, hI, h3I, h4I, dTM, twoC2, c4, dI, twoC2I, c4I, ell, K, ktIn):
    kt = min(ktIn, K)
    if kt == 0:
        if K == 0:
            return [], [], True
        acc, ok = even_ode_i_go(S, dI, twoC2I, c4I, ell, K - 1, K - 1, [SI.of_int(S, 1)])
        if not ok:
            return [], [], False
        acc.reverse()
        return [], acc, True
    # TM2 head 0..kt-1
    tmRev = [TM2.of_int(S, 1)]
    for cur in range(1, kt):
        t1 = tm2_mul_fast(S, hI, h3I, h4I, diag_r2_tm2_fast(S, hI, h3I, h4I, dTM.add(TM2.of_int(S, 2 * cur - 2)), twoC2, c4), tmRev[0])
        t2 = tm2_mul_fast(S, hI, h3I, h4I, diag_r2_tm2_fast(S, hI, h3I, h4I, dTM.add(TM2.of_int(S, 2 * cur - 4)).neg(), twoC2, c4).neg(), tmRev[1]) if cur >= 2 else TM2.zero()
        t3 = tm2_mul_fast(S, hI, h3I, h4I, diag_r0_tm2_fast(S, hI, h3I, h4I, dTM.add(TM2.of_int(S, 2 * cur - 6)).neg(), twoC2, c4).neg(), tmRev[2]) if cur >= 3 else TM2.zero()
        rhs = t1.add(t2).add(t3)
        piv = diag_piv_tm2_fast(S, hI, h3I, h4I, dTM, ell, 2 * cur)
        ck, ok = tm2_div_fast(S, hI, h3I, h4I, rhs.neg(), piv)
        if not ok:
            return [], [], False
        tmRev = [ck] + tmRev
    csTM = list(reversed(tmRev))
    if kt == K:
        return csTM, [], True
    seed = [m.range(S, hI) for m in tmRev[:3]]
    tailRev, ok2 = even_ode_i_go(S, dI, twoC2I, c4I, ell, K - 1, K - kt, seed)
    if not ok2:
        return [], [], False
    csTail = list(reversed(tailRev[:K - kt]))
    return csTM, csTail, True


# --- Split Odd ODE (I, TM2, TM2Lin) ---

def odd_rhs_i(S, dI, twoC2I, c4I, PI, n, acc):
    def g(i): return acc[i] if i < len(acc) else SI(0, 0)
    r1 = dI.add(SI.of_int(S, n - 1)); r1m1 = r1.sub(SI.of_int(S, 1))
    tot = diag_r0_i(S, r1, twoC2I, c4I).neg().add(PI.smul(16).mul(S, r1m1.mul(S, r1m1))).mul(S, g(0))
    if n >= 2:
        r2 = dI.add(SI.of_int(S, n - 2))
        tot = tot.add(diag_r2_i(S, r2, twoC2I, c4I).add(PI.smul(16).mul(S, r2.mul(S, r2).sub(SI.of_int(S, 1)))).mul(S, g(1)))
    if n >= 3:
        r3 = dI.add(SI.of_int(S, n - 3))
        q3 = r3.mul(S, r3).sub(r3).add(SI.of_int(S, 2))
        tot = tot.add(diag_r2_i(S, r3, twoC2I, c4I).neg().sub(PI.smul(32).mul(S, q3)).mul(S, g(2)))
    if n >= 4:
        r4 = dI.add(SI.of_int(S, n - 4))
        q4 = r4.mul(S, r4).add(r4).add(SI.of_int(S, 2))
        tot = tot.add(diag_r2_i(S, r4.neg(), twoC2I, c4I).neg().sub(PI.smul(32).mul(S, q4)).mul(S, g(3)))
    if n >= 5:
        r5 = dI.add(SI.of_int(S, n - 5))
        q5 = r5.mul(S, r5).sub(SI.of_int(S, 1))
        tot = tot.add(diag_r2_i(S, r5.neg(), twoC2I, c4I).add(PI.smul(16).mul(S, q5)).mul(S, g(4)))
    if n >= 6:
        r6 = dI.add(SI.of_int(S, n - 6)); r6p1 = r6.add(SI.of_int(S, 1))
        tot = tot.add(diag_r0_i(S, r6.neg(), twoC2I, c4I).neg().add(PI.smul(16).mul(S, r6p1.mul(S, r6p1))).mul(S, g(5)))
    if n >= 7:
        r7 = dI.add(SI.of_int(S, n - 7))
        tot = tot.add(diag_r0_i(S, r7.neg(), twoC2I, c4I).mul(S, g(6)))
    return tot


def odd_ode_i_go(S, dI, twoC2I, c4I, PI, ell, Kp, rem, acc):
    for r in range(rem, 0, -1):
        n = Kp - (r - 1)
        piv = diag_piv_i(S, dI, ell, n)
        if not si_ne_zero(piv):
            return [], False
        rhs = odd_rhs_i(S, dI, twoC2I, c4I, PI, n, acc)
        acc = [rhs.neg().div(S, piv)] + acc
    return acc, True


def odd_rhs_tm2_fast(S, hI, h3I, h4I, dTM, twoC2, c4, PI, n, acc):
    def g(i): return acc[i] if i < len(acc) else TM2.zero()
    def m(x, y): return tm2_mul_fast(S, hI, h3I, h4I, x, y)
    r1 = dTM.add(TM2.of_int(S, n - 1)); r1m1 = r1.sub(TM2.of_int(S, 1))
    tot = m(diag_r0_tm2_fast(S, hI, h3I, h4I, r1, twoC2, c4).neg().add(m(r1m1, r1m1).smul_i(S, PI.smul(16))), g(0))
    if n >= 2:
        r2 = dTM.add(TM2.of_int(S, n - 2))
        tot = tot.add(m(diag_r2_tm2_fast(S, hI, h3I, h4I, r2, twoC2, c4).add(m(r2, r2).sub(TM2.of_int(S, 1)).smul_i(S, PI.smul(16))), g(1)))
    if n >= 3:
        r3 = dTM.add(TM2.of_int(S, n - 3))
        q3 = m(r3, r3).sub(r3).add(TM2.of_int(S, 2))
        tot = tot.add(m(diag_r2_tm2_fast(S, hI, h3I, h4I, r3, twoC2, c4).neg().sub(q3.smul_i(S, PI.smul(32))), g(2)))
    if n >= 4:
        r4 = dTM.add(TM2.of_int(S, n - 4))
        q4 = m(r4, r4).add(r4).add(TM2.of_int(S, 2))
        tot = tot.add(m(diag_r2_tm2_fast(S, hI, h3I, h4I, r4.neg(), twoC2, c4).neg().sub(q4.smul_i(S, PI.smul(32))), g(3)))
    if n >= 5:
        r5 = dTM.add(TM2.of_int(S, n - 5))
        q5 = m(r5, r5).sub(TM2.of_int(S, 1))
        tot = tot.add(m(diag_r2_tm2_fast(S, hI, h3I, h4I, r5.neg(), twoC2, c4).add(q5.smul_i(S, PI.smul(16))), g(4)))
    if n >= 6:
        r6 = dTM.add(TM2.of_int(S, n - 6)); r6p1 = r6.add(TM2.of_int(S, 1))
        tot = tot.add(m(diag_r0_tm2_fast(S, hI, h3I, h4I, r6.neg(), twoC2, c4).neg().add(m(r6p1, r6p1).smul_i(S, PI.smul(16))), g(5)))
    if n >= 7:
        r7 = dTM.add(TM2.of_int(S, n - 7))
        tot = tot.add(m(diag_r0_tm2_fast(S, hI, h3I, h4I, r7.neg(), twoC2, c4), g(6)))
    return tot


def odd_ode_tm2_split(S, hI, h3I, h4I, dTM, twoC2, c4, dI, twoC2I, c4I, PI, ell, K, ktIn, kind):
    """kind in ('direct', 'pole', 'U', 'V')."""
    min_kt = 1 if kind == "direct" else 2
    kt = min(max(ktIn, min_kt), K)
    if K == 0:
        return [], [], True
    if kind == "direct":
        tmRev = [TM2.of_int(S, 1)]
        start = 1
    elif kind == "pole":
        u0 = dTM.sub(TM2.of_int(S, ell + 1))
        if K == 1: return [u0], [], True
        u1, ok1 = tm2_div_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, 1)).smul_i(S, PI.smul(-8)), dTM.add(TM2.of_int(S, ell)))
        if not ok1: return [], [], False
        tmRev = [u1, u0]
        start = 2
    elif kind == "U":
        if K == 1: return [TM2.of_int(S, 1)], [], True
        tmRev = [TM2.zero(), TM2.of_int(S, 1)]
        start = 2
    else:  # "V"
        if K == 1: return [TM2.zero()], [], True
        v1, ok1 = tm2_div_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, 1)).smul_int(8), dTM.add(TM2.of_int(S, ell)))
        if not ok1: return [], [], False
        tmRev = [v1, TM2.zero()]
        start = 2
    for n in range(start, kt):
        rhs = odd_rhs_tm2_fast(S, hI, h3I, h4I, dTM, twoC2, c4, PI, n, tmRev)
        piv = diag_piv_tm2_fast(S, hI, h3I, h4I, dTM, ell, n)
        cn, ok = tm2_div_fast(S, hI, h3I, h4I, rhs.neg(), piv)
        if not ok: return [], [], False
        tmRev = [cn] + tmRev
    csTM = list(reversed(tmRev))
    if kt == K:
        return csTM, [], True
    seed = [m.range(S, hI) for m in tmRev[:7]]
    tailRev, ok2 = odd_ode_i_go(S, dI, twoC2I, c4I, PI, ell, K - 1, K - kt, seed)
    if not ok2: return [], [], False
    return csTM, list(reversed(tailRev[:K - kt])), True


def odd_ode_lin_split(S, hI, h3I, h4I, p0I, p1I, premI, p1hDel2, pFullI, hDelSym,
                      dTM, twoC2, c4, dI, twoC2I, c4I, ell, K, ktIn, kind):
    """kind in ('direct', 'pole', 'U', 'V')."""
    def m(x, y): return tm2_mul_fast(S, hI, h3I, h4I, x, y)
    def tl_const(M): return (M, TM2.zero(), TM2.zero())
    def tl_add(A, B): return (A[0].add(B[0]), A[1].add(B[1]), A[2].add(B[2]))
    def tl_neg(A): return (A[0].neg(), A[1].neg(), A[2].neg())
    def tl_smul_tm2(M, X): return (m(M, X[0]), m(M, X[1]), m(M, X[2]))
    def tl_mul_plin(X):
        a0, a1, rm = X
        b0 = a0.smul_i(S, p0I)
        b1 = a1.smul_i(S, p0I).add(a0.smul_i(S, p1I))
        r1 = a1.smul_i(S, p1hDel2)
        r2 = a0.add(a1.smul_i(S, hDelSym)).smul_i(S, premI)
        r3 = rm.smul_i(S, pFullI)
        return (b0, b1, r1.add(r2).add(r3))
    def tl_range(X):
        return X[0].range(S, hI).add(X[1].range(S, hI).mul(S, hDelSym)).add(X[2].range(S, hI))
    def rhs_lin(n, acc):
        def g(i): return acc[i] if i < len(acc) else (TM2.zero(), TM2.zero(), TM2.zero())
        r1 = dTM.add(TM2.of_int(S, n - 1)); r1m1 = r1.sub(TM2.of_int(S, 1))
        x1 = g(0)
        tot = tl_add(tl_smul_tm2(diag_r0_tm2_fast(S, hI, h3I, h4I, r1, twoC2, c4).neg(), x1),
                     tl_smul_tm2(m(r1m1, r1m1).smul_int(16), tl_mul_plin(x1)))
        if n >= 2:
            r2 = dTM.add(TM2.of_int(S, n - 2)); x2 = g(1)
            tot = tl_add(tot, tl_add(tl_smul_tm2(diag_r2_tm2_fast(S, hI, h3I, h4I, r2, twoC2, c4), x2),
                                     tl_smul_tm2(m(r2, r2).sub(TM2.of_int(S, 1)).smul_int(16), tl_mul_plin(x2))))
        if n >= 3:
            r3 = dTM.add(TM2.of_int(S, n - 3)); x3 = g(2)
            q3 = m(r3, r3).sub(r3).add(TM2.of_int(S, 2)).smul_int(-32)
            tot = tl_add(tot, tl_add(tl_smul_tm2(diag_r2_tm2_fast(S, hI, h3I, h4I, r3, twoC2, c4).neg(), x3),
                                     tl_smul_tm2(q3, tl_mul_plin(x3))))
        if n >= 4:
            r4 = dTM.add(TM2.of_int(S, n - 4)); x4 = g(3)
            q4 = m(r4, r4).add(r4).add(TM2.of_int(S, 2)).smul_int(-32)
            tot = tl_add(tot, tl_add(tl_smul_tm2(diag_r2_tm2_fast(S, hI, h3I, h4I, r4.neg(), twoC2, c4).neg(), x4),
                                     tl_smul_tm2(q4, tl_mul_plin(x4))))
        if n >= 5:
            r5 = dTM.add(TM2.of_int(S, n - 5)); x5 = g(4)
            q5 = m(r5, r5).sub(TM2.of_int(S, 1)).smul_int(16)
            tot = tl_add(tot, tl_add(tl_smul_tm2(diag_r2_tm2_fast(S, hI, h3I, h4I, r5.neg(), twoC2, c4), x5),
                                     tl_smul_tm2(q5, tl_mul_plin(x5))))
        if n >= 6:
            r6 = dTM.add(TM2.of_int(S, n - 6)); r6p1 = r6.add(TM2.of_int(S, 1)); x6 = g(5)
            q6 = m(r6p1, r6p1).smul_int(16)
            tot = tl_add(tot, tl_add(tl_smul_tm2(diag_r0_tm2_fast(S, hI, h3I, h4I, r6.neg(), twoC2, c4).neg(), x6),
                                     tl_smul_tm2(q6, tl_mul_plin(x6))))
        if n >= 7:
            r7 = dTM.add(TM2.of_int(S, n - 7))
            tot = tl_add(tot, tl_smul_tm2(diag_r0_tm2_fast(S, hI, h3I, h4I, r7.neg(), twoC2, c4), g(6)))
        return tot

    min_kt = 1 if kind == "direct" else 2
    kt = min(max(ktIn, min_kt), K)
    if K == 0:
        return [], [], True
    if kind == "direct":
        tmRev = [tl_const(TM2.of_int(S, 1))]
        start = 1
    elif kind == "pole":
        u0 = tl_const(dTM.sub(TM2.of_int(S, ell + 1)))
        if K == 1: return [u0], [], True
        f1, ok1 = tm2_div_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, 1)).smul_int(-8), dTM.add(TM2.of_int(S, ell)))
        if not ok1: return [], [], False
        u1 = (f1.smul_i(S, p0I), f1.smul_i(S, p1I), f1.smul_i(S, premI))
        tmRev = [u1, u0]
        start = 2
    elif kind == "U":
        if K == 1: return [tl_const(TM2.of_int(S, 1))], [], True
        tmRev = [(TM2.zero(), TM2.zero(), TM2.zero()), tl_const(TM2.of_int(S, 1))]
        start = 2
    else:
        if K == 1: return [(TM2.zero(), TM2.zero(), TM2.zero())], [], True
        f1, ok1 = tm2_div_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, 1)).smul_int(8), dTM.add(TM2.of_int(S, ell)))
        if not ok1: return [], [], False
        tmRev = [tl_const(f1), (TM2.zero(), TM2.zero(), TM2.zero())]
        start = 2
    for n in range(start, kt):
        rhs = rhs_lin(n, tmRev)
        piv = diag_piv_tm2_fast(S, hI, h3I, h4I, dTM, ell, n)
        invPiv, ok = tm2_div_fast(S, hI, h3I, h4I, TM2.of_int(S, 1), piv)
        if not ok: return [], [], False
        tmRev = [tl_smul_tm2(invPiv, tl_neg(rhs))] + tmRev
    csTM = list(reversed(tmRev))
    if kt == K:
        return csTM, [], True
    seed = [tl_range(x) for x in tmRev[:7]]
    tailRev, ok2 = odd_ode_i_go(S, dI, twoC2I, c4I, pFullI, ell, K - 1, K - kt, seed)
    if not ok2: return [], [], False
    return csTM, list(reversed(tailRev[:K - kt])), True


# ---------------------------------------------------------------------------
# Fast box checkers mirroring `checkSingleBoxFast`, `checkEvenBoxFast`, `checkOddBoxFast`
# ---------------------------------------------------------------------------

def even_head_tm2_fast(S, hI, h3I, h4I, d0I, qRev, rho2Pows, csTM, kt):
    acc = TM2.zero()
    for kp in range(kt - 1, -1, -1):
        w = csTM[kp].smul_i(S, rho2Pows[kp])
        p0I = d0I.add(SI.of_int(S, 2 * kp))
        pRng = p0I.add(SI(0, hI.hi))
        v = tm2_horner_lin_fast(S, h3I, p0I, pRng, qRev)
        acc = acc.add(tm2_mul_fast(S, hI, h3I, h4I, w, v))
    return acc


def even_range_i_fast(S, dI, qRevI, rho2Pows, csI, base, rem):
    acc = SI(0, 0)
    for rp in range(rem - 1, -1, -1):
        j = base + rp
        w = csI[rp].mul(S, rho2Pows[j])
        pI = dI.add(SI.of_int(S, 2 * j))
        v = si_horner_fast(S, pI, qRevI)
        acc = acc.add(w.mul(S, v))
    return acc


def is_nonneg_lin2_tm2(S, hI, hsI, e0, e1, erI):
    c0r = tm2_add_rem(e0, erI)
    a1 = e1.smul_i(S, hsI)
    return c0r.sub(a1).is_nonneg(S, hI) and c0r.add(a1).is_nonneg(S, hI)


def is_nonneg_bern3_tm2(S, hI, hsI, a0, a1, a2, rem):
    c0r = a0.add(rem)
    ah = a1.smul_i(S, hsI)
    a2h = a2.smul_i(S, hsI.mul(S, hsI))
    return (c0r.sub(ah).add(a2h).is_nonneg(S, hI)
            and c0r.sub(a2h).is_nonneg(S, hI)
            and c0r.add(ah).add(a2h).is_nonneg(S, hI))


def det_lin_fast(S, hI, h3I, h4I, hsSym, heSym, hsigSym, a0, a1, b0, b1, c0, c1, arI, brI, crI):
    def m(x, y): return tm2_mul_fast(S, hI, h3I, h4I, x, y)
    b1h = vbq.tm2_div_nat(b1, 2)
    b01 = m(b0, b1)
    b1h2 = m(b1h, b1h)
    d0 = m(a0, c0).sub(m(b0, b0))
    ds = m(a1, c0).sub(b01)
    de = m(a0, c1).sub(b01)
    dss = b1h2.neg()
    dse = m(a1, c1).sub(b1h2.smul_int(2))
    aRng = a0.range(S, hI).add(a1.range(S, hI).mul(S, hsSym))
    cRng = c0.range(S, hI).add(c1.range(S, hI).mul(S, heSym))
    bRng = b0.range(S, hI).add(b1.range(S, hI).mul(S, hsigSym))
    remI = (aRng.mul(S, crI).add(cRng.mul(S, arI)).add(arI.mul(S, crI))
            .sub(bRng.smul(2).mul(S, brI).add(brI.mul(S, brI))))
    return (d0, ds, de, dss, dse, dss, tm2_of_rem(remI))


def check_single_box_fast(S, L, rho2Pows, m11C3, m11Col, hsI, ell, loN, hiN, Dd, K, K_tm, mode):
    d0I = SI.of_rat(S, loN, Dd)
    hI = SI.of_rat(S, hiN - loN, Dd)
    h2I = hI.mul(S, hI)
    h3I = SI(0, h2I.mul(S, hI).hi)
    h4I = SI(0, h2I.mul(S, h2I).hi)
    dTM = TM2.var(S, d0I)
    cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
    c4TM = tm2_mul_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, 1)), dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
    dI = d0I.add(SI(0, hI.hi))
    cI = cTM.range(S, hI)
    c4I = c4TM.range(S, hI)
    kt = min(K_tm, K)
    csTM, csTail, ok = even_ode_split(S, hI, h3I, h4I, dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm)
    if not ok: return False
    cPows = [TM2.of_int(S, 1)]
    for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))
    if mode == 0:
        qCol = collapse_rev_tm2(S, L, m11Col, cPows)
        qColI = [x.range(S, hI) for x in qCol]
        head = even_head_tm2_fast(S, hI, h3I, h4I, d0I, qCol, rho2Pows, csTM, kt)
        tail = even_range_i_fast(S, dI, qColI, rho2Pows, csTail, kt, K - kt)
        return tm2_add_rem(head, tail).is_nonneg(S, hI)
    cPowsI = [SI.of_int(S, 1)]
    for _ in range(L // 2): cPowsI.append(cPowsI[-1].mul(S, cI))
    if mode == 1:
        csHeadI = [x.range(S, hI) for x in csTM]
        q0 = collapse_rev_tm2(S, L, m11C3[0], cPows)
        q1 = collapse_rev_tm2(S, L, m11C3[1], cPows)
        q2I = collapse_rev_i(S, L, m11C3[2], cPowsI)
        qrI = collapse_rev_i(S, L, m11C3[3], cPowsI)
        qColI = collapse_rev_i(S, L, m11Col, cPowsI)
        e0 = even_head_tm2_fast(S, hI, h3I, h4I, d0I, q0, rho2Pows, csTM, kt)
        e1 = even_head_tm2_fast(S, hI, h3I, h4I, d0I, q1, rho2Pows, csTM, kt)
        r2 = even_range_i_fast(S, dI, q2I, rho2Pows, csHeadI, 0, kt).mul(S, c3.si_sq_half(S, hsI))
        rr = even_range_i_fast(S, dI, qrI, rho2Pows, csHeadI, 0, kt)
        rt = even_range_i_fast(S, dI, qColI, rho2Pows, csTail, kt, K - kt)
        return is_nonneg_lin2_tm2(S, hI, hsI, e0, e1, r2.add(rr).add(rt))
    q0 = collapse_rev_tm2(S, L, m11C3[0], cPows)
    q1 = collapse_rev_tm2(S, L, m11C3[1], cPows)
    q2 = collapse_rev_tm2(S, L, m11C3[2], cPows)
    qr = collapse_rev_tm2(S, L, m11C3[3], cPows)
    qColI = collapse_rev_i(S, L, m11Col, cPowsI)
    e0 = even_head_tm2_fast(S, hI, h3I, h4I, d0I, q0, rho2Pows, csTM, kt)
    e1 = even_head_tm2_fast(S, hI, h3I, h4I, d0I, q1, rho2Pows, csTM, kt)
    e2 = even_head_tm2_fast(S, hI, h3I, h4I, d0I, q2, rho2Pows, csTM, kt)
    er = even_head_tm2_fast(S, hI, h3I, h4I, d0I, qr, rho2Pows, csTM, kt)
    rt = even_range_i_fast(S, dI, qColI, rho2Pows, csTail, kt, K - kt)
    return is_nonneg_bern3_tm2(S, hI, hsI, e0, e1, e2, tm2_add_rem(er, rt))


def check_even_box_fast(S, L, rho2Pows, m11C3, m12C3, m22C3, m11Col, m12Col, m22Col,
                        hsI, hsigI, heI, ell, loN, hiN, Dd, K, K_tm, mode):
    d0I = SI.of_rat(S, loN, Dd)
    hI = SI.of_rat(S, hiN - loN, Dd)
    h2I = hI.mul(S, hI)
    h3I = SI(0, h2I.mul(S, hI).hi)
    h4I = SI(0, h2I.mul(S, h2I).hi)
    dTM = TM2.var(S, d0I)
    cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
    c4TM = tm2_mul_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, 1)), dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
    dI = d0I.add(SI(0, hI.hi))
    cI = cTM.range(S, hI)
    c4I = c4TM.range(S, hI)
    kt = min(K_tm, K)
    csTM, csTail, ok = even_ode_split(S, hI, h3I, h4I, dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm)
    if not ok: return False
    cPows = [TM2.of_int(S, 1)]
    for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))
    if mode == 0:
        q11 = collapse_rev_tm2(S, L, m11Col, cPows)
        q12 = collapse_rev_tm2(S, L, m12Col, cPows)
        q22 = collapse_rev_tm2(S, L, m22Col, cPows)
        h11 = tm2_add_rem(even_head_tm2_fast(S, hI, h3I, h4I, d0I, q11, rho2Pows, csTM, kt),
                          even_range_i_fast(S, dI, [x.range(S, hI) for x in q11], rho2Pows, csTail, kt, K - kt))
        h12 = tm2_add_rem(even_head_tm2_fast(S, hI, h3I, h4I, d0I, q12, rho2Pows, csTM, kt),
                          even_range_i_fast(S, dI, [x.range(S, hI) for x in q12], rho2Pows, csTail, kt, K - kt))
        h22 = tm2_add_rem(even_head_tm2_fast(S, hI, h3I, h4I, d0I, q22, rho2Pows, csTM, kt),
                          even_range_i_fast(S, dI, [x.range(S, hI) for x in q22], rho2Pows, csTail, kt, K - kt))
        return (h11.is_nonneg(S, hI) and h22.is_nonneg(S, hI)
                and tm2_mul_fast(S, hI, h3I, h4I, h11, h22).sub(tm2_mul_fast(S, hI, h3I, h4I, h12, h12)).is_nonneg(S, hI))
    cPowsI = [SI.of_int(S, 1)]
    for _ in range(L // 2): cPowsI.append(cPowsI[-1].mul(S, cI))
    if mode == 1:
        csHeadI = [x.range(S, hI) for x in csTM]
        def eval_lin(W, WCol, sqI):
            q0 = collapse_rev_tm2(S, L, W[0], cPows)
            q1 = collapse_rev_tm2(S, L, W[1], cPows)
            q2I = collapse_rev_i(S, L, W[2], cPowsI)
            qrI = collapse_rev_i(S, L, W[3], cPowsI)
            qColI = collapse_rev_i(S, L, WCol, cPowsI)
            e0 = even_head_tm2_fast(S, hI, h3I, h4I, d0I, q0, rho2Pows, csTM, kt)
            e1 = even_head_tm2_fast(S, hI, h3I, h4I, d0I, q1, rho2Pows, csTM, kt)
            r2 = even_range_i_fast(S, dI, q2I, rho2Pows, csHeadI, 0, kt).mul(S, sqI)
            rr = even_range_i_fast(S, dI, qrI, rho2Pows, csHeadI, 0, kt)
            rt = even_range_i_fast(S, dI, qColI, rho2Pows, csTail, kt, K - kt)
            return e0, e1, r2.add(rr).add(rt)
        a0, a1, arI = eval_lin(m11C3, m11Col, c3.si_sq_half(S, hsI))
        b0, b1, brI = eval_lin(m12C3, m12Col, c3.si_sq_half(S, hsigI))
        c0, c1, crI = eval_lin(m22C3, m22Col, c3.si_sq_half(S, heI))
        if not (is_nonneg_lin2_tm2(S, hI, hsI, a0, a1, arI) and is_nonneg_lin2_tm2(S, hI, heI, c0, c1, crI)):
            return False
        detQ = det_lin_fast(S, hI, h3I, h4I, c3.si_sym_half(hsI), c3.si_sym_half(heI), c3.si_sym_half(hsigI),
                            a0, a1, b0, b1, c0, c1, arI, brI, crI)
        return vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, detQ)
    # mode == 2
    def eval_full(W, WCol):
        qs = [collapse_rev_tm2(S, L, W[k], cPows) for k in range(4)]
        qColI = collapse_rev_i(S, L, WCol, cPowsI)
        es = [even_head_tm2_fast(S, hI, h3I, h4I, d0I, qs[k], rho2Pows, csTM, kt) for k in range(4)]
        rt = even_range_i_fast(S, dI, qColI, rho2Pows, csTail, kt, K - kt)
        return es[0], es[1], es[2], tm2_add_rem(es[3], rt)
    a = eval_full(m11C3, m11Col)
    b = eval_full(m12C3, m12Col)
    c = eval_full(m22C3, m22Col)
    z = TM2.zero()
    Q11 = (a[0], a[1], z, a[2], z, z, a[3])
    Q22 = (c[0], z, c[1], z, z, c[2], c[3])
    Q12 = (b[0], vbq.tm2_div_nat(b[1], 2), vbq.tm2_div_nat(b[1], 2),
           vbq.tm2_div_nat(b[2], 4), vbq.tm2_div_nat(b[2], 2), vbq.tm2_div_nat(b[2], 4), b[3])
    m1 = vbq.tm2_quad_mul(S, hI, hsI, heI, Q11, Q22)
    m2 = vbq.tm2_quad_mul(S, hI, hsI, heI, Q12, Q12)
    detQ = tuple(m1[k].sub(m2[k]) for k in range(7))
    return (vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, Q11)
            and vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, Q22)
            and vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, detQ))


def odd_head_col_tm2_fast(S, hI, h3I, h4I, d0I, ell, qP, qN, rhoPows, csTM, kt):
    acc = TM2.zero()
    for kp in range(kt - 1, -1, -1):
        w = csTM[kp].smul_i(S, rhoPows[kp])
        p0I = d0I.add(SI.of_int(S, kp))
        pRng = p0I.add(SI(0, hI.hi))
        v = tm2_horner_lin_fast(S, h3I, p0I, pRng, qP if ((ell + kp) % 2 == 0) else qN)
        acc = acc.add(tm2_mul_fast(S, hI, h3I, h4I, w, v))
    return acc


def odd_tail_i_fast(S, dI, ell, qPI, qNI, rhoPows, csTail, base, rem):
    acc = SI(0, 0)
    for rp in range(rem - 1, -1, -1):
        j = base + rp
        w = csTail[rp].mul(S, rhoPows[j])
        pI = dI.add(SI.of_int(S, j))
        v = si_horner_fast(S, pI, qPI if ((ell + j) % 2 == 0) else qNI)
        acc = acc.add(w.mul(S, v))
    return acc


def q2_add_rem_i(Q, rI):
    return (Q[0], Q[1], Q[2], Q[3], Q[4], Q[5], tm2_add_rem(Q[6], rI))


def q2_add(A, B):
    return tuple(A[i].add(B[i]) for i in range(7))


def q2_smul_tm2_fast(S, hI, h3I, h4I, M, A):
    return tuple(tm2_mul_fast(S, hI, h3I, h4I, M, A[i]) for i in range(7))


def check_odd_box_fast(S, L, rhoPows, pPosQ2, pNegQ2, pPosCol, pNegCol,
                       sLoN, sHiN, eLoN, eHiN, Dr, ell, loN, hiN, Dd, K, K_tm, mode, isPole):
    if mode >= 3 and not isPole:
        return False
    d0I = SI.of_rat(S, loN, Dd)
    hI = SI.of_rat(S, hiN - loN, Dd)
    h2I = hI.mul(S, hI)
    h3I = SI(0, h2I.mul(S, hI).hi)
    h4I = SI(0, h2I.mul(S, h2I).hi)
    dTM = TM2.var(S, d0I)
    cTM = dTM.mul(S, hI, dTM.sub(TM2.of_int(S, 3))).add(TM2.of_int(S, ell * (ell + 1)))
    c4TM = tm2_mul_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, 1)), dTM.sub(TM2.of_int(S, 2))).smul_int(ell * (ell + 1))
    dI = d0I.add(SI(0, hI.hi))
    cI = cTM.range(S, hI)
    c4I = c4TM.range(S, hI)
    sMid = c3.rect_mid_i(S, sLoN, sHiN, Dr)
    eMid = c3.rect_mid_i(S, eLoN, eHiN, Dr)
    hsI = c3.rect_half_i(S, sLoN, sHiN, Dr)
    heI = c3.rect_half_i(S, eLoN, eHiN, Dr)
    del0I = eMid.sub(sMid)
    hDelI = hsI.add(heI)
    hDelSym = SI(-hDelI.hi, hDelI.hi)
    hDel2 = SI(0, hDelI.mul(S, hDelI).hi)
    p0I = del0I.mul(S, del0I).div_nat(4).neg()
    p1I = del0I.div_nat(2).neg()
    premI = hDel2.div_nat(4).neg()
    p1hDel2 = p1I.mul(S, hDel2)
    pFullI = p0I.add(p1I.mul(S, hDelSym)).add(premI)
    cPows = [TM2.of_int(S, 1)]
    for _ in range(L // 2): cPows.append(cPows[-1].mul(S, hI, cTM))

    if mode == 0:
        kt = min(max(K_tm, 2 if isPole else 1), K)
        csTM, csTail, ok = odd_ode_tm2_split(S, hI, h3I, h4I, dTM, cTM, c4TM, dI, cI, c4I, pFullI, ell, K, K_tm, "pole" if isPole else "direct")
        if not ok: return False
        qP = collapse_rev_tm2(S, L, pPosCol, cPows)
        qN = collapse_rev_tm2(S, L, pNegCol, cPows)
        qPI = [x.range(S, hI) for x in qP]
        qNI = [x.range(S, hI) for x in qN]
        head = odd_head_col_tm2_fast(S, hI, h3I, h4I, d0I, ell, qP, qN, rhoPows, csTM, kt)
        tail = odd_tail_i_fast(S, dI, ell, qPI, qNI, rhoPows, csTail, kt, K - kt)
        return tm2_add_rem(head, tail).is_nonneg(S, hI)

    if mode == 3:
        kt = min(max(K_tm, 2), K)
        uTM, uTail, okU = odd_ode_tm2_split(S, hI, h3I, h4I, dTM, cTM, c4TM, dI, cI, c4I, pFullI, ell, K, K_tm, "U")
        vTM, vTail, okV = odd_ode_tm2_split(S, hI, h3I, h4I, dTM, cTM, c4TM, dI, cI, c4I, pFullI, ell, K, K_tm, "V")
        if not (okU and okV): return False
        qP = collapse_rev_tm2(S, L, pPosCol, cPows)
        qN = collapse_rev_tm2(S, L, pNegCol, cPows)
        qPI = [x.range(S, hI) for x in qP]
        qNI = [x.range(S, hI) for x in qN]
        accU = tm2_add_rem(odd_head_col_tm2_fast(S, hI, h3I, h4I, d0I, ell, qP, qN, rhoPows, uTM, kt),
                           odd_tail_i_fast(S, dI, ell, qPI, qNI, rhoPows, uTail, kt, K - kt))
        accV = tm2_add_rem(odd_head_col_tm2_fast(S, hI, h3I, h4I, d0I, ell, qP, qN, rhoPows, vTM, kt),
                           odd_tail_i_fast(S, dI, ell, qPI, qNI, rhoPows, vTail, kt, K - kt))
        if accU.is_nonneg(S, hI) and accV.is_nonneg(S, hI):
            return True
        comb = tm2_mul_fast(S, hI, h3I, h4I, accU, dTM.sub(TM2.of_int(S, ell + 1))).add(accV.smul_i(S, pFullI.neg()))
        return comb.is_nonneg(S, hI)

    hsSym = SI(-hsI.hi, hsI.hi)
    heSym = SI(-heI.hi, heI.hi)
    hs2I = SI(0, hsI.mul(S, hsI).hi)
    he2I = SI(0, heI.mul(S, heI).hi)
    hseSym = SI(-hsI.mul(S, heI).hi, hsI.mul(S, heI).hi)
    cPowsI = [SI.of_int(S, 1)]
    for _ in range(L // 2): cPowsI.append(cPowsI[-1].mul(S, cI))
    qPColI = collapse_rev_i(S, L, pPosCol, cPowsI)
    qNColI = collapse_rev_i(S, L, pNegCol, cPowsI)
    qDel2 = (TM2.const(p0I.neg()), TM2.const(p1I), TM2.const(p1I.neg()),
             TM2.const(SI.of_rat(S, 1, 4)), TM2.const(SI.of_rat(S, -1, 2)),
             TM2.const(SI.of_rat(S, 1, 4)), TM2.zero())

    def m(x, y): return tm2_mul_fast(S, hI, h3I, h4I, x, y)

    if mode in (1, 4):
        qP0 = collapse_rev_tm2(S, L, pPosQ2[0], cPows); qPs = collapse_rev_tm2(S, L, pPosQ2[1], cPows); qPe = collapse_rev_tm2(S, L, pPosQ2[2], cPows)
        qPssI = collapse_rev_i(S, L, pPosQ2[3], cPowsI); qPseI = collapse_rev_i(S, L, pPosQ2[4], cPowsI)
        qPeeI = collapse_rev_i(S, L, pPosQ2[5], cPowsI); qPrI = collapse_rev_i(S, L, pPosQ2[6], cPowsI)
        qN0 = collapse_rev_tm2(S, L, pNegQ2[0], cPows); qNs = collapse_rev_tm2(S, L, pNegQ2[1], cPows); qNe = collapse_rev_tm2(S, L, pNegQ2[2], cPows)
        qNssI = collapse_rev_i(S, L, pNegQ2[3], cPowsI); qNseI = collapse_rev_i(S, L, pNegQ2[4], cPowsI)
        qNeeI = collapse_rev_i(S, L, pNegQ2[5], cPowsI); qNrI = collapse_rev_i(S, L, pNegQ2[6], cPowsI)
        def eval_head_lin(csLin, kt_):
            acc = tuple(TM2.zero() for _ in range(7))
            for kp in range(kt_ - 1, -1, -1):
                w0, w1, wr = (csLin[kp][0].smul_i(S, rhoPows[kp]),
                              csLin[kp][1].smul_i(S, rhoPows[kp]),
                              csLin[kp][2].smul_i(S, rhoPows[kp]))
                p0_ = d0I.add(SI.of_int(S, kp)); pRng = p0_.add(SI(0, hI.hi)); pI_ = dI.add(SI.of_int(S, kp))
                if (ell + kp) % 2 == 0:
                    v0 = tm2_horner_lin_fast(S, h3I, p0_, pRng, qP0)
                    vs = tm2_horner_lin_fast(S, h3I, p0_, pRng, qPs)
                    ve = tm2_horner_lin_fast(S, h3I, p0_, pRng, qPe)
                    rI = (si_horner_fast(S, pI_, qPssI).mul(S, hs2I).add(si_horner_fast(S, pI_, qPseI).mul(S, hseSym))
                          .add(si_horner_fast(S, pI_, qPeeI).mul(S, he2I).add(si_horner_fast(S, pI_, qPrI))))
                else:
                    v0 = tm2_horner_lin_fast(S, h3I, p0_, pRng, qN0)
                    vs = tm2_horner_lin_fast(S, h3I, p0_, pRng, qNs)
                    ve = tm2_horner_lin_fast(S, h3I, p0_, pRng, qNe)
                    rI = (si_horner_fast(S, pI_, qNssI).mul(S, hs2I).add(si_horner_fast(S, pI_, qNseI).mul(S, hseSym))
                          .add(si_horner_fast(S, pI_, qNeeI).mul(S, he2I).add(si_horner_fast(S, pI_, qNrI))))
                u1v0 = m(w1, v0); u1vs = m(w1, vs); u1ve = m(w1, ve)
                c0 = m(w0, v0); cs_ = m(w0, vs).sub(u1v0); ce_ = m(w0, ve).add(u1v0)
                css = u1vs.neg(); cse = u1vs.sub(u1ve); cee = u1ve
                uLinRng = w0.range(S, hI).add(w1.range(S, hI).mul(S, hDelSym))
                vFullRng = v0.range(S, hI).add(vs.range(S, hI).mul(S, hsSym)).add(ve.range(S, hI).mul(S, heSym)).add(rI)
                remI = uLinRng.mul(S, rI).add(wr.range(S, hI).mul(S, vFullRng))
                acc = q2_add(acc, (c0, cs_, ce_, css, cse, cee, tm2_of_rem(remI)))
            return acc
        if mode == 1:
            kt = min(max(K_tm, 2 if isPole else 1), K)
            csTM, csTail, ok = odd_ode_lin_split(S, hI, h3I, h4I, p0I, p1I, premI, p1hDel2, pFullI, hDelSym,
                                                 dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm, "pole" if isPole else "direct")
            if not ok: return False
            tot = q2_add_rem_i(eval_head_lin(csTM, kt), odd_tail_i_fast(S, dI, ell, qPColI, qNColI, rhoPows, csTail, kt, K - kt))
            return vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, tot)
        else:  # mode == 4
            kt = min(max(K_tm, 2), K)
            uTM, uTail, okU = odd_ode_lin_split(S, hI, h3I, h4I, p0I, p1I, premI, p1hDel2, pFullI, hDelSym,
                                                dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm, "U")
            vTM, vTail, okV = odd_ode_lin_split(S, hI, h3I, h4I, p0I, p1I, premI, p1hDel2, pFullI, hDelSym,
                                                dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm, "V")
            if not (okU and okV): return False
            accU = q2_add_rem_i(eval_head_lin(uTM, kt), odd_tail_i_fast(S, dI, ell, qPColI, qNColI, rhoPows, uTail, kt, K - kt))
            accV = q2_add_rem_i(eval_head_lin(vTM, kt), odd_tail_i_fast(S, dI, ell, qPColI, qNColI, rhoPows, vTail, kt, K - kt))
            if vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, accU) and vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, accV):
                return True
            comb = q2_add(q2_smul_tm2_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, ell + 1)), accU),
                          vbq.tm2_quad_mul(S, hI, hsI, heI, qDel2, accV))
            return vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, comb)

    # mode in (2, 5)
    qP = [collapse_rev_tm2(S, L, pPosQ2[i], cPows) for i in range(7)]
    qN = [collapse_rev_tm2(S, L, pNegQ2[i], cPows) for i in range(7)]
    def eval_head_q2(csLin, kt_):
        acc = tuple(TM2.zero() for _ in range(7))
        for kp in range(kt_ - 1, -1, -1):
            w0, w1, wr = (csLin[kp][0].smul_i(S, rhoPows[kp]),
                          csLin[kp][1].smul_i(S, rhoPows[kp]),
                          csLin[kp][2].smul_i(S, rhoPows[kp]))
            p0_ = d0I.add(SI.of_int(S, kp)); pRng = p0_.add(SI(0, hI.hi))
            qSet = qP if ((ell + kp) % 2 == 0) else qN
            v0, vs, ve, vss, vse, vee, vr = [tm2_horner_lin_fast(S, h3I, p0_, pRng, qSet[i]) for i in range(7)]
            c0 = m(w0, v0); cs_ = m(w0, vs).sub(m(w1, v0)); ce_ = m(w0, ve).add(m(w1, v0))
            css = m(w0, vss).sub(m(w1, vs)); cse = m(w0, vse).add(m(w1, vs.sub(ve))); cee = m(w0, vee).add(m(w1, ve))
            vq = vss.smul_i(S, hs2I).add(vse.smul_i(S, hseSym)).add(vee.smul_i(S, he2I))
            r_deg3 = m(w1, vq.smul_i(S, hDelSym))
            r_vr = m(w0.add(w1.smul_i(S, hDelSym)), vr)
            v_full = v0.add(vs.smul_i(S, hsSym)).add(ve.smul_i(S, heSym)).add(vq).add(vr)
            r_wr = m(wr, v_full)
            acc = q2_add(acc, (c0, cs_, ce_, css, cse, cee, r_deg3.add(r_vr).add(r_wr)))
        return acc

    if mode == 2:
        kt = min(max(K_tm, 2 if isPole else 1), K)
        csTM, csTail, ok = odd_ode_lin_split(S, hI, h3I, h4I, p0I, p1I, premI, p1hDel2, pFullI, hDelSym,
                                             dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm, "pole" if isPole else "direct")
        if not ok: return False
        tot = q2_add_rem_i(eval_head_q2(csTM, kt), odd_tail_i_fast(S, dI, ell, qPColI, qNColI, rhoPows, csTail, kt, K - kt))
        return vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, tot)
    else:  # mode == 5
        kt = min(max(K_tm, 2), K)
        uTM, uTail, okU = odd_ode_lin_split(S, hI, h3I, h4I, p0I, p1I, premI, p1hDel2, pFullI, hDelSym,
                                            dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm, "U")
        vTM, vTail, okV = odd_ode_lin_split(S, hI, h3I, h4I, p0I, p1I, premI, p1hDel2, pFullI, hDelSym,
                                            dTM, cTM, c4TM, dI, cI, c4I, ell, K, K_tm, "V")
        if not (okU and okV): return False
        accU = q2_add_rem_i(eval_head_q2(uTM, kt), odd_tail_i_fast(S, dI, ell, qPColI, qNColI, rhoPows, uTail, kt, K - kt))
        accV = q2_add_rem_i(eval_head_q2(vTM, kt), odd_tail_i_fast(S, dI, ell, qPColI, qNColI, rhoPows, vTail, kt, K - kt))
        if vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, accU) and vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, accV):
            return True
        comb = q2_add(q2_smul_tm2_fast(S, hI, h3I, h4I, dTM.sub(TM2.of_int(S, ell + 1)), accU),
                      vbq.tm2_quad_mul(S, hI, hsI, heI, qDel2, accV))
        return vbq.tm2_quad_is_nonneg(S, hI, hsI, heI, comb)


# ---------------------------------------------------------------------------
# Fast-Mode Plan Annotators
# ---------------------------------------------------------------------------

def _find_min_kt(min_kt: int, K: int, pred) -> int | None:
    lo = min(max(min_kt, 0), K)
    if pred(lo):
        return lo
    if lo == K:
        return None
    if not pred(K):
        return None
    # Binary search on (lo, K] where pred(lo)=False, pred(K)=True
    hi = K
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if pred(mid):
            hi = mid
        else:
            lo = mid
    return hi


def annotate_single_plan(plan: dict, eq_data: dict) -> dict:
    S, L = plan["S"], plan["L"]
    sLoN, sHiN, Dr = plan["sLoN"], plan["sHiN"], plan["Dr"]
    hsI = c3.rect_half_i(S, sLoN, sHiN, Dr)
    m11Col = wpoly_c3_collapse(S, L, hsI, plan["m11C3"])
    rhoI = SI.of_int(S, 3).sub(eq_data["sqrt2I"].smul(2))
    rho2I = rhoI.mul(S, rhoI)
    p0 = plan["p0N"]
    max_K = max([b[3] for b in plan["scalar_boxes"]] + [b[3] for bs in plan["spin_boxes"] for b in bs], default=p0 // 2)
    rho2Pows = [SI.of_int(S, 1)]
    for _ in range(max(p0 // 2 + 6, max_K + 2)):
        rho2Pows.append(rho2Pows[-1].mul(S, rho2I))

    stats = {0: 0, 1: 0, 2: 0}
    def pick(ell, box):
        loN, hiN, Dd, K = box
        for mode in (0, 1, 2):
            min_kt = 0 if mode == 0 else 1
            kt = _find_min_kt(min_kt, K, lambda kt_: check_single_box_fast(
                S, L, rho2Pows, plan["m11C3"], m11Col, hsI, ell, loN, hiN, Dd, K, kt_, mode))
            if kt is not None:
                stats[mode] += 1
                return (loN, hiN, Dd, K, kt, mode)
        raise RuntimeError(f"Single fast annotator failed on ell={ell} box={box}")

    sc_fast = [pick(0, b) for b in plan["scalar_boxes"]]
    sp_fast = [[pick(2 * (idx + 1), b) for b in bs] for idx, bs in enumerate(plan["spin_boxes"])]
    out = dict(plan)
    out["m11Col"] = m11Col
    out["scalar_fast_boxes"] = sc_fast
    out["spin_fast_boxes"] = sp_fast
    out["fast_stats"] = stats
    return out


def annotate_mixed_plan(plan: dict, eq_data: dict) -> dict:
    S, L = plan["S"], plan["L"]
    sLoN, sHiN, eLoN, eHiN, Dr = plan["sLoN"], plan["sHiN"], plan["eLoN"], plan["eHiN"], plan["Dr"]
    hsI = c3.rect_half_i(S, sLoN, sHiN, Dr)
    heI = c3.rect_half_i(S, eLoN, eHiN, Dr)
    hsigI = SI.of_rat(S, (sHiN - sLoN) + (eHiN - eLoN), 4 * Dr)

    m11Col = wpoly_c3_collapse(S, L, hsI, plan["m11C3"])
    m12Col = wpoly_c3_collapse(S, L, hsigI, plan["m12C3"])
    m22Col = wpoly_c3_collapse(S, L, heI, plan["m22C3"])
    pPosCol = wpoly_q2_collapse(S, L, hsI, heI, plan["pPosQ2"])
    pNegCol = wpoly_q2_collapse(S, L, hsI, heI, plan["pNegQ2"])

    rhoI = SI.of_int(S, 3).sub(eq_data["sqrt2I"].smul(2))
    rho2I = rhoI.mul(S, rhoI)
    p0 = plan["p0N"]
    max_ev_K = max((b[3] for bs in plan["even_spins"] for b in bs), default=p0 // 2)
    max_od_K = max((b[3] for bs in plan["odd_spins"] for b in bs), default=p0)
    rho2Pows = [SI.of_int(S, 1)]
    for _ in range(max(p0 // 2 + 6, max_ev_K + 2)):
        rho2Pows.append(rho2Pows[-1].mul(S, rho2I))
    rhoPows = [SI.of_int(S, 1)]
    for _ in range(max(p0 + 6, max_od_K + 2)):
        rhoPows.append(rhoPows[-1].mul(S, rhoI))

    ev_stats = {0: 0, 1: 0, 2: 0}
    def pick_even(ell, box):
        loN, hiN, Dd, K = box
        for mode in (0, 1, 2):
            min_kt = 0 if mode == 0 else 1
            kt = _find_min_kt(min_kt, K, lambda kt_: check_even_box_fast(
                S, L, rho2Pows, plan["m11C3"], plan["m12C3"], plan["m22C3"],
                m11Col, m12Col, m22Col, hsI, hsigI, heI, ell, loN, hiN, Dd, K, kt_, mode))
            if kt is not None:
                ev_stats[mode] += 1
                return (loN, hiN, Dd, K, kt, mode)
        raise RuntimeError(f"Even fast annotator failed on ell={ell} box={box}")

    od_stats = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0}
    def pick_odd(ell, box):
        loN, hiN, Dd, K, isPole = box
        modes = (0, 3, 1, 4, 2, 5) if isPole else (0, 1, 2)
        min_kt = 2 if isPole else 1
        for mode in modes:
            kt = _find_min_kt(min_kt, K, lambda kt_: check_odd_box_fast(
                S, L, rhoPows, plan["pPosQ2"], plan["pNegQ2"], pPosCol, pNegCol,
                sLoN, sHiN, eLoN, eHiN, Dr, ell, loN, hiN, Dd, K, kt_, mode, isPole))
            if kt is not None:
                od_stats[mode] += 1
                return (loN, hiN, Dd, K, kt, mode, isPole)
        raise RuntimeError(f"Odd fast annotator failed on ell={ell} box={box}")

    ev_fast = [[pick_even(2 * idx, b) for b in bs] for idx, bs in enumerate(plan["even_spins"])]
    od_fast = [[pick_odd(ell, b) for b in bs] for ell, bs in enumerate(plan["odd_spins"])]

    out = dict(plan)
    out["m11Col"] = m11Col
    out["m12Col"] = m12Col
    out["m22Col"] = m22Col
    out["pPosCol"] = pPosCol
    out["pNegCol"] = pNegCol
    out["even_fast_spins"] = ev_fast
    out["odd_fast_spins"] = od_fast
    out["ev_fast_stats"] = ev_stats
    out["od_fast_stats"] = od_stats
    return out


# ---------------------------------------------------------------------------
# Fast Lean 4 Emitters (strict <= 100 char lines)
# ---------------------------------------------------------------------------

def emit_single_strip_fast_cert(plan: dict, name: str, scale_prefix: str = "s35", tbl_prefix: str = "eqL15") -> str:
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
        + E.fmt_list_wrapped([str(x) for x in plan["alpha0"]], indent=2) + "\n"
    )
    out.append(E.fmt_wpoly_c3_def(f"{name}_m11", plan["m11C3"], priv=True))
    out.append(E.fmt_wpoly_def(f"{name}_m11Col", plan["m11Col"], priv=True))
    out.append(
        f"private def {name}_ws : List ℤ :=\n"
        + E.fmt_list_wrapped([str(x) for x in ws], indent=2) + "\n"
    )
    out.append(
        f"private def {name}_scBoxes : List EvenFastBox :=\n"
        + E.fmt_list_wrapped([f"⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩" for (a, b, d, k, kt, m) in plan["scalar_fast_boxes"]], indent=2) + "\n"
    )
    sp_defs = []
    for idx, boxes in enumerate(plan["spin_fast_boxes"]):
        ell = 2 * (idx + 1)
        sn = f"{name}_sp{ell}_boxes"
        out.append(
            f"private def {sn} : List EvenFastBox :=\n"
            + E.fmt_list_wrapped([f"⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩" for (a, b, d, k, kt, m) in boxes], indent=2) + "\n"
        )
        sp_defs.append(sn)
    out.append(
        f"private def {name}_spinSpins : List (List EvenFastBox) :=\n"
        + E.fmt_list_wrapped(sp_defs, indent=2) + "\n"
    )

    out.append(
        f"private def {name}_hsI : SInterval := rectHalfI {S_ref} {sLoN} {sHiN} {Dr}\n"
        f"private def {name}_boxOk (ℓ : ℕ) (b : EvenFastBox) : Bool :=\n"
        f"  checkSingleBoxFast {S_ref} {L} {sq_ref} {name}_m11 {name}_m11Col {name}_hsI ℓ {p0N} {Dp} b\n"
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
        + E._emit_cone_chain("allNonnegConePartitionC3_pair", "allNonnegConePartitionC3_cons", c_names) + "\n"
    )

    sc_names = []
    for idx, (a, b, d, k, kt, m) in enumerate(plan["scalar_fast_boxes"]):
        bn = f"{name}_sc_{idx}"
        out.append(
            f"private theorem {bn} :\n"
            f"    {name}_boxOk 0 ⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩ = true := by decide +kernel"
        )
        sc_names.append(bn)
    out.append(
        f"\nprivate theorem {name}_sc_ok :\n"
        f"    checkSingleSpinBoxesFast {S_ref} {L} {sq_ref} {name}_m11 {name}_m11Col {name}_hsI\n"
        f"      0 {p0N} {Dp} {eCutN} {De} {name}_scBoxes = true :=\n"
        + E._emit_box_chain("checkSingleSpinBoxesFast_cons", "checkSingleSpinBoxesFast_nil", sc_names, indent=2) + "\n"
    )

    spin_thms = []
    for idx, boxes in enumerate(plan["spin_fast_boxes"]):
        ell = 2 * (idx + 1)
        b_names = []
        for j, (a, b, d, k, kt, m) in enumerate(boxes):
            bn = f"{name}_sp{ell}_{j}"
            out.append(
                f"private theorem {bn} :\n"
                f"    {name}_boxOk {ell} ⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩ = true := by decide +kernel"
            )
            b_names.append(bn)
        st = f"{name}_sp{ell}_ok"
        out.append(
            f"private theorem {st} :\n"
            f"    checkSingleSpinBoxesFast {S_ref} {L} {sq_ref} {name}_m11 {name}_m11Col {name}_hsI\n"
            f"      {ell} {p0N} {Dp} {ell + 1} 1 {name}_sp{ell}_boxes = true :=\n"
            + E._emit_box_chain("checkSingleSpinBoxesFast_cons", "checkSingleSpinBoxesFast_nil", b_names, indent=2) + "\n"
        )
        spin_thms.append(st)

    n_sp = len(spin_thms)
    sp_match = [
        f"private theorem {name}_sp_all_ok :",
        f"    (List.range {name}_spinSpins.length).all (fun idx =>",
        f"      checkSingleSpinBoxesFast {S_ref} {L} {sq_ref} {name}_m11 {name}_m11Col {name}_hsI",
        f"        (2 * (idx + 1)) {p0N} {Dp} ((2 * (idx + 1) + 1 : ℕ) : ℤ) 1",
        f"        ({name}_spinSpins.getD idx [])) = true := by",
        f"  simp only [List.all_eq_true, List.mem_range]",
        f"  intro idx hidx",
        f"  match idx with",
    ]
    for idx, st in enumerate(spin_thms):
        sp_match.append(f"  | {idx} => exact {st}")
    sp_match.append(f"  | _ + {n_sp} => simp [{name}_spinSpins] at hidx\n")
    out.append("\n".join(sp_match))

    out.append(
        f"theorem {name}_excluded.{{u, v}} {{ds de : ℝ}}\n"
        f"    (hs0 : ({sLoN} : ℝ) / {Dr} ≤ ds) (hs1 : ds ≤ ({sHiN} : ℝ) / {Dr})\n"
        f"    (he0 : ({eCutN} : ℝ) / {De} ≤ de) :\n"
        f"    ¬ isingMixedODE.{{u, v}} {L} (by decide) ds de :=\n"
        f"  not_isingMixedODE_on_strip_single_fast {S_ref} {L} (by decide) (by decide)\n"
        f"    {sq_mem}\n"
        f"    {plan['D_alpha']} (by decide) {name}_alpha0 {eq_ref} {name}_m11 {name}_m11Col\n"
        f"    {sLoN} {sHiN} {Dr} (by decide) (by decide)\n"
        f"    ({wStart}) {wEnd} {p0N} {Dw} {Dp} {name}_ws\n"
        f"    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl\n"
        f"    {eCutN} {De} (by decide) (by decide)\n"
        f"    {name}_scBoxes {name}_spinSpins\n"
        f"    {eq_enc} {name}_mat_ok {name}_m11Col_ok {name}_cone_ok {name}_id_ok\n"
        f"    {name}_sc_ok (by decide) {name}_sp_all_ok\n"
        f"    (by push_cast; exact hs0) (by push_cast; exact hs1) (by push_cast; exact he0)\n"
    )
    return "\n".join(out)


def emit_mixed_rect_fast_cert(plan: dict, name: str, scale_prefix: str = "s20", tbl_prefix: str = "eqL7") -> str:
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

    out.append(E.fmt_wpoly_c3_def(f"{name}_m11", plan["m11C3"], priv=True))
    out.append(E.fmt_wpoly_c3_def(f"{name}_m12", plan["m12C3"], priv=True))
    out.append(E.fmt_wpoly_c3_def(f"{name}_m22", plan["m22C3"], priv=True))
    out.append(E.fmt_wpoly_q2_def(f"{name}_pPos", plan["pPosQ2"], priv=True))
    out.append(E.fmt_wpoly_q2_def(f"{name}_pNeg", plan["pNegQ2"], priv=True))

    out.append(E.fmt_wpoly_def(f"{name}_m11Col", plan["m11Col"], priv=True))
    out.append(E.fmt_wpoly_def(f"{name}_m12Col", plan["m12Col"], priv=True))
    out.append(E.fmt_wpoly_def(f"{name}_m22Col", plan["m22Col"], priv=True))
    out.append(E.fmt_wpoly_def(f"{name}_pPosCol", plan["pPosCol"], priv=True))
    out.append(E.fmt_wpoly_def(f"{name}_pNegCol", plan["pNegCol"], priv=True))

    out.append(
        f"private def {name}_ws : List ℤ :=\n"
        + E.fmt_list_wrapped([str(x) for x in ws], indent=2) + "\n"
    )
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

    ev_defs = []
    for idx, boxes in enumerate(plan["even_fast_spins"]):
        ell = 2 * idx
        sn = f"{name}_ev{ell}_boxes"
        out.append(
            f"private def {sn} : List EvenFastBox :=\n"
            + E.fmt_list_wrapped([f"⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩" for (a, b, d, k, kt, m) in boxes], indent=2) + "\n"
        )
        ev_defs.append(sn)
    out.append(
        f"private def {name}_evenSpins : List (List EvenFastBox) :=\n"
        + E.fmt_list_wrapped(ev_defs, indent=2) + "\n"
    )

    od_defs = []
    for ell, boxes in enumerate(plan["odd_fast_spins"]):
        sn = f"{name}_od{ell}_boxes"
        out.append(
            f"private def {sn} : List OddFastBox :=\n"
            + E.fmt_list_wrapped(
                [f"⟨{a}, {b}, {d}, {k}, {kt}, {m}, {'true' if ip else 'false'}⟩"
                 for (a, b, d, k, kt, m, ip) in boxes],
                indent=2
            ) + "\n"
        )
        od_defs.append(sn)
    out.append(
        f"private def {name}_oddSpins : List (List OddFastBox) :=\n"
        + E.fmt_list_wrapped(od_defs, indent=2) + "\n"
    )

    # Table & matrix checks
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
        f"      {name}_alpha {eq_ref} {name}_m11 {name}_m12 {name}_m22 = true := by\n  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_psi_ok :\n"
        f"    checkOddPsiQ2 {S_ref} {L} {sLoN} {sHiN} {eLoN} {eHiN} {Dr}\n"
        f"      {name}_alpha {name}_pmT {name}_rpT {name}_pPos {name}_pNeg = true := by\n"
        f"  decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_m11Col_ok :\n"
        f"    WPolyI.checkEncloses {L} ({name}_m11.collapse {S_ref} {L} {name}_hsI)\n"
        f"      {name}_m11Col = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_m12Col_ok :\n"
        f"    WPolyI.checkEncloses {L} ({name}_m12.collapse {S_ref} {L} {name}_hσI)\n"
        f"      {name}_m12Col = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_m22Col_ok :\n"
        f"    WPolyI.checkEncloses {L} ({name}_m22.collapse {S_ref} {L} {name}_heI)\n"
        f"      {name}_m22Col = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_pPosCol_ok :\n"
        f"    WPolyI.checkEncloses {L} ({name}_pPos.collapse {S_ref} {L} {name}_hsI {name}_heI)\n"
        f"      {name}_pPosCol = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_pNegCol_ok :\n"
        f"    WPolyI.checkEncloses {L} ({name}_pNeg.collapse {S_ref} {L} {name}_hsI {name}_heI)\n"
        f"      {name}_pNegCol = true := by decide +kernel\n"
    )
    out.append(
        f"private theorem {name}_id_ok :\n"
        f"    checkIdRectC3 {S_ref} {L} {name}_alpha {sLoN} {sHiN} {eLoN} {eHiN} {Dr} = true := by\n"
        f"  decide +kernel\n"
    )

    # Cone slices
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

    # Iso cells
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
            out.append(
                f"private theorem {name}_iso_{i}_{j} :\n"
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

    # Even fast continuum
    out.append(
        f"private def {name}_evBoxOk (ℓ : ℕ) (b : EvenFastBox) : Bool :=\n"
        f"  checkEvenBoxFast {S_ref} {L} {sq_ref} {name}_m11 {name}_m12 {name}_m22\n"
        f"    {name}_m11Col {name}_m12Col {name}_m22Col {name}_hsI {name}_hσI {name}_heI\n"
        f"    ℓ {p0N} {Dp} b\n"
    )
    ev_spin_thms = []
    for idx, boxes in enumerate(plan["even_fast_spins"]):
        ell = 2 * idx
        dmin = 3 if ell == 0 else ell + 1
        b_names = []
        for j, (a, b, d, k, kt, m) in enumerate(boxes):
            bn = f"{name}_ev{ell}_{j}"
            out.append(
                f"private theorem {bn} :\n"
                f"    {name}_evBoxOk {ell} ⟨{a}, {b}, {d}, {k}, {kt}, {m}⟩ = true := by decide +kernel"
            )
            b_names.append(bn)
        st = f"{name}_ev{ell}_ok"
        out.append(
            f"private theorem {st} :\n"
            f"    checkEvenSpinBoxesFast {S_ref} {L} {sq_ref} {name}_m11 {name}_m12 {name}_m22\n"
            f"      {name}_m11Col {name}_m12Col {name}_m22Col {name}_hsI {name}_hσI {name}_heI\n"
            f"      {ell} {p0N} {Dp} {dmin} 1 {name}_ev{ell}_boxes = true :=\n"
            + E._emit_box_chain("checkEvenSpinBoxesFast_cons", "checkEvenSpinBoxesFast_nil", b_names, indent=2) + "\n"
        )
        ev_spin_thms.append(st)

    n_ev = len(ev_spin_thms)
    ev_match = [
        f"private theorem {name}_even_ok :",
        f"    checkEvenContinuumFast {S_ref} {L} {sq_ref} {name}_m11 {name}_m12 {name}_m22",
        f"      {name}_m11Col {name}_m12Col {name}_m22Col {sLoN} {sHiN} {eLoN} {eHiN} {Dr}",
        f"      {p0N} {Dp} {name}_evenSpins = true := by",
        f"  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_",
        f"  match idx with",
    ]
    for idx, st in enumerate(ev_spin_thms):
        ev_match.append(f"  | {idx} => exact {st}")
    ev_match.append(f"  | _ + {n_ev} => simp [{name}_evenSpins] at hidx\n")
    out.append("\n".join(ev_match))

    # Odd fast continuum
    out.append(
        f"private def {name}_odBoxOk (ℓ : ℕ) (b : OddFastBox) : Bool :=\n"
        f"  checkOddBoxFast {S_ref} {L} {sq_ref} {name}_pPos {name}_pNeg\n"
        f"    {name}_pPosCol {name}_pNegCol {sLoN} {sHiN} {eLoN} {eHiN} {Dr} ℓ {p0N} {Dp} b\n"
    )
    od_spin_thms = []
    for ell, boxes in enumerate(plan["odd_fast_spins"]):
        dmin = 3 if ell == 0 else ell + 1
        b_names = []
        for j, (a, b, d, k, kt, m, ip) in enumerate(boxes):
            bn = f"{name}_od{ell}_{j}"
            ips = "true" if ip else "false"
            out.append(
                f"private theorem {bn} :\n"
                f"    {name}_odBoxOk {ell} ⟨{a}, {b}, {d}, {k}, {kt}, {m}, {ips}⟩ = true := by\n"
                f"  decide +kernel"
            )
            b_names.append(bn)
        st = f"{name}_od{ell}_ok"
        out.append(
            f"private theorem {st} :\n"
            f"    checkOddSpinBoxesFast {S_ref} {L} {sq_ref} {name}_pPos {name}_pNeg\n"
            f"      {name}_pPosCol {name}_pNegCol {sLoN} {sHiN} {eLoN} {eHiN} {Dr} {ell}\n"
            f"      {p0N} {Dp} {dmin} 1 {name}_od{ell}_boxes = true :=\n"
            + E._emit_box_chain("checkOddSpinBoxesFast_cons", "checkOddSpinBoxesFast_nil", b_names, indent=2) + "\n"
        )
        od_spin_thms.append(st)

    n_od = len(od_spin_thms)
    od_match = [
        f"private theorem {name}_odd_ok :",
        f"    checkOddContinuumFast {S_ref} {L} {sq_ref} {name}_pPos {name}_pNeg",
        f"      {name}_pPosCol {name}_pNegCol {sLoN} {sHiN} {eLoN} {eHiN} {Dr}",
        f"      {p0N} {Dp} {name}_oddSpins = true := by",
        f"  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_",
        f"  match ℓ with",
    ]
    for ell, st in enumerate(od_spin_thms):
        od_match.append(f"  | {ell} => exact {st}")
    od_match.append(f"  | _ + {n_od} => simp [{name}_oddSpins] at hℓ\n")
    out.append("\n".join(od_match))

    thm_name = "not_isingMixedODE_on_rect_bi_fast_halfpole" if use_hp else "not_isingMixedODE_on_rect_bi_fast"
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
        f"    {name}_m11Col {name}_m12Col {name}_m22Col {name}_pPosCol {name}_pNegCol\n"
        f"    {sLoN} {sHiN} {eLoN} {eHiN} {Dr} (by decide) (by decide) (by decide)\n"
        f"    ({wStart}) {wEnd} {p0N} {Dw} {Dp} {name}_ws\n"
        f"    (by decide) (by decide) (by decide) (by decide) (by norm_num) rfl rfl\n"
        f"    {Keps} {Ksig} {nS} {nE}{hp_args} {name}_evenSpins {name}_oddSpins\n"
        f"    {eq_enc} hpmT hrpT {name}_mat_ok {name}_psi_ok\n"
        f"    {name}_m11Col_ok {name}_m12Col_ok {name}_m22Col_ok\n"
        f"    {name}_pPosCol_ok {name}_pNegCol_ok\n"
        f"    {name}_coneE_ok {name}_coneP_ok {name}_coneN_ok {name}_id_ok\n"
        f"    {name}_iso_ok {name}_even_ok {name}_odd_ok\n"
        f"    (by push_cast; exact hs0) (by push_cast; exact hs1)\n"
        f"    (by push_cast; exact he0) (by push_cast; exact he1)\n"
    )
    return "\n".join(out)
