"""Swap the emitter's hot path (horner_tm2, even_head_scalar_go) for the GMP extension fasttm.
FASTTM_CHECK=1 runs both and raises on any difference (bit-for-bit)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fasttm
import emit_l15_fast_cert as ec, emit_c3_cert as c3
SI, TM2 = ec.SI, ec.TM2
CHECK = os.environ.get("FASTTM_CHECK") == "1"
_oh, _oe = ec.horner_tm2, c3.even_head_scalar_go
def _fl(t): return (t.c0.lo, t.c0.hi, t.c1.lo, t.c1.hi, t.c2.lo, t.c2.hi, t.rem.lo, t.rem.hi)
def _tm(v): return TM2(SI(v[0], v[1]), SI(v[2], v[3]), SI(v[4], v[5]), SI(v[6], v[7]))
def horner_tm2(S, hI, qs, pTM):
    flat = [x for q in qs for x in _fl(q)]
    r = _tm(fasttm.horner(S, hI.lo, hI.hi, flat, _fl(pTM)))
    if CHECK and _fl(r) != _fl(_oh(S, hI, qs, pTM)):
        raise AssertionError("fasttm.horner mismatch")
    return r
def even_head_scalar_go(S, hI, dTM, qs, rho2Pows, cs, K):
    if K == 0:
        return TM2.zero()
    r = _tm(fasttm.even_head(S, hI.lo, hI.hi, _fl(dTM), [x for q in qs for x in _fl(q)],
                             [x for p in rho2Pows[:K] for x in (p.lo, p.hi)], [x for c in cs[:K] for x in _fl(c)], K))
    if CHECK and _fl(r) != _fl(_oe(S, hI, dTM, qs, rho2Pows, cs, K)):
        raise AssertionError("fasttm.even_head mismatch")
    return r
ec.horner_tm2 = horner_tm2
c3.even_head_scalar_go = even_head_scalar_go


# ---- stage 2: ODE recursion + collapse ----
_od, _oc = ec.diag_ode_even_tm2, c3.collapse_with_cpows
def diag_ode_even_tm2(S, hI, dTM, twoC2, c4, ell, K):
    if K == 0:
        return [], True
    v = fasttm.diag_even(S, hI.lo, hI.hi, _fl(dTM), _fl(twoC2), _fl(c4), ell, K)
    r = ([], False) if v is None else ([_tm(v[8 * k:8 * k + 8]) for k in range(len(v) // 8)], True)
    if CHECK:
        o = _od(S, hI, dTM, twoC2, c4, ell, K)
        if o[1] != r[1] or [_fl(x) for x in o[0]] != [_fl(x) for x in r[0]]:
            raise AssertionError("fasttm.diag_even mismatch")
    return r
_WF = {}
def _wflat(L, W):
    hit = _WF.get(id(W))
    if hit is not None and hit[0] is W:
        return hit[1]
    f = []
    for i in range(L // 2 + 1):
        for j in range(L + 1):
            c = ec.wp_coeff(W, i, j); f += (c.lo, c.hi)
    if len(_WF) > 4096: _WF.clear()
    _WF[id(W)] = (W, f)
    return f
def collapse_with_cpows(S, L, hI, W, cPows):
    v = fasttm.collapse(S, L, _wflat(L, W), [x for c in cPows for x in _fl(c)])
    r = [_tm(v[8 * k:8 * k + 8]) for k in range(L + 1)]
    if CHECK and [_fl(x) for x in r] != [_fl(x) for x in _oc(S, L, hI, W, cPows)]:
        raise AssertionError("fasttm.collapse mismatch")
    return r
ec.diag_ode_even_tm2 = diag_ode_even_tm2
c3.collapse_with_cpows = collapse_with_cpows

# ---- stage 3: tm2_quad_mul ----
import verify_bi_q2_l15 as vbq
_oq = vbq.tm2_quad_mul
def tm2_quad_mul(S, hD, hs, he, A, B):
    v = fasttm.quad_mul(S, hD.lo, hD.hi, hs.lo, hs.hi, he.lo, he.hi,
                        [x for a in A for x in _fl(a)], [x for b in B for x in _fl(b)])
    r = tuple(_tm(v[8 * k:8 * k + 8]) for k in range(7))
    if CHECK and [_fl(x) for x in r] != [_fl(x) for x in _oq(S, hD, hs, he, A, B)]:
        raise AssertionError("fasttm.quad_mul mismatch")
    return r
if os.environ.get("FASTTM_STAGES", "123").find("3") >= 0:
    vbq.tm2_quad_mul = tm2_quad_mul
