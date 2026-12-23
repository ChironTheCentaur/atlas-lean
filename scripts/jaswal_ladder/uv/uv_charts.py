#!/usr/bin/env python3
"""Pair charts with a u*v term: JSON pair row -> Lean module proving Charts.PairChartsUVK by one
`decide +kernel` on UVRow.ok (MarkedBound/Bridge/ChartsUVKernel.lean).

Input JSON (one row per file; every number an integer or a string "p/q", exact):
  {"name": "S2250_p01",                  Lean identifier, [A-Za-z0-9_]
   "A": [...], "B1": [...], "B2": [...], "W": [...],   coefficients in y, lowest degree first
   "h1": ..., "h2": ..., "c0": ..., "w1": ..., "w2": ..., "L": ...,
   "kappa": ...}                         optional: the cosine ceiling; absent = no ceiling
The row is R(y, a, b) = A(y) + B1(y) a + B2(y) b + W(y) a b; the claim is R <= L at
  corners  a in {0, h1}, b in {0, h2}, -1 <= y <= min(c0 + w1 a + w2 b, kappa)
  cap face 0 <= a <= h1, 0 <= b <= h2, y = c0 + w1 a + w2 b <= kappa.
Usage: uv_charts.py ROW.json OUT.lean [--ns NAMESPACE] [--fmax 14] [--scale M]
Every Bernstein test below mirrors D4Packing.Scalar.chk2 (WeightedFlags/Bern.lean, Bern2.lean) and
the integer charts mirror UVRow.cornerPoly / strip0Poly / strip1Poly list op for list op, so the
kernel decides what this script predicts; the kernel is the check, this script only proposes.
"""
import sys, json, re
from fractions import Fraction as F
from math import lcm
sys.setrecursionlimit(100000)

# ---- mirror of Bern.lean / Bern2.lean -------------------------------------------------------
def addL(add, l, m):
    out = []
    n = max(len(l), len(m))
    for i in range(n):
        if i >= len(l): out.extend(m[i:]); break
        if i >= len(m): out.extend(l[i:]); break
        out.append(add(l[i], m[i]))
    return out
zadd = lambda a, b: a + b
radd = lambda l, m: addL(zadd, l, m)
rsmul = lambda k, r: [k * x for x in r]
zsmul = lambda k, a: k * a
def mul1x(add, zero, l): return addL(add, l, [zero] + l)
def tsh(add, zero, l):
    if not l: return []
    return addL(add, [l[0]], mul1x(add, zero, tsh(add, zero, l[1:])))
def scl(smul, k, l):
    out = []
    for a in l:
        out.append(smul(2 ** k, a)); k = max(k - 1, 0)
    return out
def addHd(add, a, l): return [a] if not l else [add(a, l[0])] + l[1:]
def mulXW(add, zero, l):
    if not l: return [zero]
    return [l[0]] + addHd(add, l[0], mulXW(add, zero, l[1:]))
def toB(add, zero, a):
    R = []
    for c in a: R = addHd(add, c, mulXW(add, zero, R))
    return R
def bern2(P): return all(all(c >= 0 for c in toB(zadd, 0, r)) for r in toB(radd, [], P))
def maxLen(P): return max((len(r) for r in P), default=0)
def hxL(P): return scl(rsmul, max(len(P) - 1, 0), P)
def hxR(P): return tsh(radd, [], hxL(P))
def hyL(P): k = max(maxLen(P) - 1, 0); return [scl(zsmul, k, r) for r in P]
def hyR(P): k = max(maxLen(P) - 1, 0); return [tsh(zadd, 0, scl(zsmul, k, r)) for r in P]
def chk2(f, d, P):
    if bern2(P): return True
    if f == 0: return False
    if d: return chk2(f - 1, False, hxL(P)) and chk2(f - 1, False, hxR(P))
    return chk2(f - 1, True, hyL(P)) and chk2(f - 1, True, hyR(P))

# ---- mirror of ChartsUVKernel.lean ----------------------------------------------------------
def mul1(p, q):
    if not p: return []
    return radd(rsmul(p[0], q), [0] + mul1(p[1:], q))
add2 = lambda P, Q: addL(radd, P, Q)
smul2 = lambda k, P: [rsmul(k, r) for r in P]
def mul2(P, Q):
    if not P: return []
    return add2([mul1(P[0], r) for r in Q], [[]] + mul2(P[1:], Q))
def homU(U, D, X, k):
    if not X: return []
    return add2([[X[0] * D ** k]], mul2(U, homU(U, D, X[1:], max(k - 1, 0))))
def chartPoly(r, Aa, Ea, Bb, Eb, U, Ey):
    N = r['N']
    return add2(smul2(r['Lz'] * Ea * Eb, [[Ey ** N]]),
                smul2(-1, add2(add2(smul2(Ea * Eb, homU(U, Ey, r['A'], N)),
                                    smul2(Eb, mul2(Aa, homU(U, Ey, r['B1'], N)))),
                               add2(smul2(Ea, mul2(Bb, homU(U, Ey, r['B2'], N))),
                                    mul2(mul2(Aa, Bb), homU(U, Ey, r['W'], N))))))
def cornerY(r, al, be):
    E = r['E']; return max(min(r['C'] * E + r['W1'] * al + r['W2'] * be, r['K']), 1 - E ** 2)
def cornerPoly(r, al, be):
    E = r['E']
    return chartPoly(r, [[al]], E, [[be]], E, [[-E ** 2], [cornerY(r, al, be) + E ** 2]], E ** 2)
def phi0(r, st): return r['K'] - r['C'] * r['E'] - r['W1'] * st[0]
def strip0Poly(r, st):
    E = r['E']; a0, a1 = st[0], st[1]
    return chartPoly(r, [[a0], [a1]], E, [[0, r['H2']]], E,
                     [[r['C'] * E + r['W1'] * a0, r['W2'] * r['H2']], [r['W1'] * a1]], E ** 2)
def strip1Poly(r, st):
    E = r['E']; a0, a1 = st[0], st[1]; p = phi0(r, st)
    return chartPoly(r, [[a0], [a1]], E, [[0, p], [0, -(r['W1'] * a1)]], E * r['W2'],
                     [[r['C'] * E + r['W1'] * a0, p], [r['W1'] * a1, -(r['W1'] * a1)]], E ** 2)
def stripOK(r, st):
    a0, a1, kind, f = st
    if not a1 >= 0: return False
    if kind == 0: return chk2(f, True, strip0Poly(r, st))
    if kind == 1: return r['W2'] > 0 and chk2(f, True, strip1Poly(r, st))
    return r['W2'] > 0 and phi0(r, st) < 0 and phi0(r, st) - r['W1'] * a1 < 0
def tiles(x, l, H):
    for st in l:
        if not (st[0] == x and st[1] >= 0): return False
        x = x + st[1]
    return x == H
def ok(r, strips, fc):
    N = r['N']
    lenok = all(len(r[k]) <= N + 1 for k in ('A', 'B1', 'B2', 'W'))
    return (r['q'] > 0 and r['E'] > 0 and lenok and r['H1'] >= 0 and r['H2'] >= 0 and
            all(chk2(fc, True, cornerPoly(r, al, be)) for al, be in
                [(0, 0), (0, r['H2']), (r['H1'], 0), (r['H1'], r['H2'])]) and
            len(strips) > 0 and tiles(0, strips, r['H1']) and all(stripOK(r, s) for s in strips))

# ---- input, scaling, search -----------------------------------------------------------------
def Q(v): return F(v) if isinstance(v, int) else F(str(v))
def to_row(J, scale=1):
    polys = {k: [Q(c) for c in J[k]] for k in ('A', 'B1', 'B2', 'W')}
    Lq = Q(J['L'])
    q = 1
    for k in polys:
        for c in polys[k]: q = lcm(q, c.denominator)
    q = lcm(q, Lq.denominator)
    P = {k: [int(c * q) for c in polys[k]] for k in polys}
    for k in P:
        while P[k] and P[k][-1] == 0: P[k].pop()
    N = max(1, max(len(P[k]) for k in P) - 1)
    prm = {k: Q(J[k]) for k in ('h1', 'h2', 'c0', 'w1', 'w2')}
    E = 1
    for v in prm.values(): E = lcm(E, v.denominator)
    kap = Q(J['kappa']) if J.get('kappa') is not None else None
    if kap is not None: E = lcm(E, kap.denominator)
    E *= scale
    H1, H2 = int(prm['h1'] * E), int(prm['h2'] * E)
    C, W1, W2 = int(prm['c0'] * E), int(prm['w1'] * E), int(prm['w2'] * E)
    if kap is None:
        K = max(C * E + W1 * al + W2 * be for al in (0, H1) for be in (0, H2))
    else:
        K = int(kap * E * E)
    r = dict(q=q, Lz=int(Lq * q), A=P['A'], B1=P['B1'], B2=P['B2'], W=P['W'], N=N, E=E,
             H1=H1, H2=H2, C=C, W1=W1, W2=W2, K=K)
    # exactness: every parameter is reproduced by the integers
    assert F(H1, E) == prm['h1'] and F(H2, E) == prm['h2'] and F(C, E) == prm['c0']
    assert F(W1, E) == prm['w1'] and F(W2, E) == prm['w2'] and F(r['Lz'], q) == Lq
    if kap is not None: assert F(K, E * E) == kap
    return r

def min_depth(test, fmax):
    for f in range(fmax + 1):
        if test(f): return f
    return None

def plan_strips(r, fmax, log):
    """Cut [0, H1] where the cap meets the ceiling (phi = 0) and where the ceiling line leaves the box
    (phi = W2 H2); bisect a failing strip. Returns the strip list or None."""
    H1, W1, W2, H2 = r['H1'], r['W1'], r['W2'], r['H2']
    cuts = {0, H1}
    if W1 != 0:
        for target in (0, W2 * H2):
            v = F(r['K'] - r['C'] * r['E'] - target, W1)
            for c in (int(v), int(v) + 1):
                if 0 < c < H1: cuts.add(c)
    pts = sorted(cuts)
    todo = [(pts[i], pts[i + 1] - pts[i]) for i in range(len(pts) - 1)] or [(0, 0)]
    out = []
    while todo:
        a0, a1 = todo.pop(0)
        p0 = phi0(r, (a0, a1)); p1 = p0 - W1 * a1
        if W2 > 0 and p0 < 0 and p1 < 0:
            out.append((a0, a1, 2, 0)); continue
        kind = 0 if (W2 <= 0 or min(p0, p1) >= W2 * H2) else 1
        f = min_depth(lambda f: stripOK(r, (a0, a1, kind, f)), fmax)
        if f is not None:
            out.append((a0, a1, kind, f)); continue
        if a1 < 2:
            log('strip [%d, %d] kind %d fails at depth %d and cannot be split (use --scale)' %
                (a0, a0 + a1, kind, fmax))
            return None
        h = a1 // 2
        todo[0:0] = [(a0, h), (a0 + h, a1 - h)]
    out.sort()
    return out

def lean_int_list(l): return '[' + ', '.join('(%d)' % x if x < 0 else str(x) for x in l) + ']'
def lean_int(x): return '(%d)' % x if x < 0 else str(x)

def emit(r, strips, fc, name, ns, src_sha):
    S = ',\n    '.join('⟨%s, %s, %d, %d⟩' % (lean_int(a), lean_int(b), k, f) for a, b, k, f in strips)
    return f'''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel

@[expose] public section

/-!
# Pair charts for the row `{name}` (generated)

Generated by `scripts/jaswal_ladder/uv/uv_charts.py` from a JSON row with sha256 `{src_sha}`.
`charts` is `Charts.PairChartsUVK` for the row, by one `decide +kernel` on `UVRow.ok`.
-/

namespace {ns}.{name}

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK

/-- The row in integers. -/
def row : UVRow where
  q := {r['q']}
  Lz := {lean_int(r['Lz'])}
  A := {lean_int_list(r['A'])}
  B1 := {lean_int_list(r['B1'])}
  B2 := {lean_int_list(r['B2'])}
  W := {lean_int_list(r['W'])}
  N := {r['N']}
  E := {r['E']}
  H1 := {r['H1']}
  H2 := {r['H2']}
  C := {lean_int(r['C'])}
  W1 := {lean_int(r['W1'])}
  W2 := {lean_int(r['W2'])}
  K := {lean_int(r['K'])}

/-- The cap-face strips. -/
def strips : List UVRow.Strip :=
  [{S}]

theorem ok : row.ok strips {fc} = true := by decide +kernel

/-- **The pair charts of the row.** -/
theorem charts : Charts.PairChartsUVK ((row.H1 : ℝ) / row.E) ((row.H2 : ℝ) / row.E)
    ((row.C : ℝ) / row.E) ((row.W1 : ℝ) / row.E) ((row.W2 : ℝ) / row.E)
    ((row.K : ℝ) / (row.E : ℝ) ^ 2) ((row.Lz : ℝ) / row.q) row.R :=
  row.pairChartsUVK_of strips {fc} ok

end {ns}.{name}
'''

def main():
    a = sys.argv[1:]
    src, out = a[0], a[1]
    ns = 'D4Packing.MarkedBridge.UVK.Gen'; fmax = 14; scale = 1
    if '--ns' in a: ns = a[a.index('--ns') + 1]
    if '--fmax' in a: fmax = int(a[a.index('--fmax') + 1])
    if '--scale' in a: scale = int(a[a.index('--scale') + 1])
    import hashlib
    raw = open(src, 'rb').read(); sha = hashlib.sha256(raw).hexdigest()
    J = json.loads(raw)
    name = J['name']; assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name), name
    log = lambda m: print('[%s] %s' % (name, m), file=sys.stderr)
    r = to_row(J, scale)
    fc = min_depth(lambda f: all(chk2(f, True, cornerPoly(r, al, be)) for al, be in
                                 [(0, 0), (0, r['H2']), (r['H1'], 0), (r['H1'], r['H2'])]), fmax)
    if fc is None:
        log('a corner fails at depth %d' % fmax); print('UV_FAIL corner %s' % name); sys.exit(2)
    strips = plan_strips(r, fmax, log)
    if strips is None:
        print('UV_FAIL face %s' % name); sys.exit(2)
    assert ok(r, strips, fc)
    open(out, 'w').write(emit(r, strips, fc, name, ns, sha))
    print('UV_OK %s corners_depth=%d strips=%d kinds=%s max_strip_depth=%d src_sha256=%s' % (
        name, fc, len(strips), ''.join(str(s[2]) for s in strips), max(s[3] for s in strips), sha))

if __name__ == '__main__':
    main()
