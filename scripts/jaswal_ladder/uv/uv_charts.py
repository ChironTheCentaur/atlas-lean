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
Usage: uv_charts.py ROW.json OUT.lean [--ns NAMESPACE] [--fmax 6] [--fcmax 1] [--scale M] [--round BITS]
       [--sum]   (rows with h1 + h2 > 1, on the marks with a + b <= 1 only: UVRow.pairBoundS_of of
                  ChartsUVSum.lean; the corner (h1, h2) is replaced by the edge a + b = 1, and a cap-face
                  strip may end at b = 1 - a, kind 3; charts / charts0 are then Charts.PairBoundS)
       [--flat]  (every strip tries the box top b = h2 before the ceiling line: lower degree, cheaper in the kernel)
       [--split] [--split-strips K]   (piece modules; strips of depth >= max(K, 6) cut K levels into 2^K pieces)
Every Bernstein test below mirrors D4Packing.Scalar.chk2 (WeightedFlags/Bern.lean, Bern2.lean) and
the integer charts mirror UVRow.cornerPoly / strip0Poly / strip1Poly list op for list op, so the
kernel decides what this script predicts; the kernel is the check, this script only proposes.
"""
import sys, json, re, os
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
def homC(U, D, Cs, k):
    if not Cs: return []
    return add2(smul2(D ** k, Cs[0]), mul2(U, homC(U, D, Cs[1:], max(k - 1, 0))))
def liftC(M, X): return [smul2(c, M) for c in X]
def addC(P, Q): return addL(add2, P, Q)
def chartCoefs(r, Aa, Ea, Bb, Eb):
    return addC(addC(liftC([[Ea * Eb]], r['A']), liftC(smul2(Eb, Aa), r['B1'])),
                addC(liftC(smul2(Ea, Bb), r['B2']), liftC(mul2(Aa, Bb), r['W'])))
def chartPoly(r, Aa, Ea, Bb, Eb, U, Ey):
    """Mirror of UVRow.chartPoly: one Horner pass with 2D coefficients."""
    return add2(smul2(r['Lz'] * Ea * Eb, [[Ey ** r['N']]]),
                smul2(-1, homC(U, Ey, chartCoefs(r, Aa, Ea, Bb, Eb), r['N'])))
def cornerY(r, al, be):
    E = r['E']; return max(min(r['C'] * E + r['W1'] * al + r['W2'] * be, r['K']), 1 - E ** 2)
def cornerPoly(r, al, be, p):
    E = r['E']
    return chartPoly(r, [[al]], E, [[be]], E, [[p[0]], [p[1]]], E ** 2)
def cornerOK(r, al, be, ps):
    return (len(ps) > 0 and tiles(-r['E'] ** 2, ps, cornerY(r, al, be)) and
            all(chk2(p[3], True, cornerPoly(r, al, be, p)) for p in ps))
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
def strip3Poly(r, st):
    E = r['E']; a0, a1 = st[0], st[1]
    return chartPoly(r, [[a0], [a1]], E, [[0, E - a0], [0, -a1]], E,
                     [[r['C'] * E + r['W1'] * a0, r['W2'] * (E - a0)], [r['W1'] * a1, -(r['W2'] * a1)]], E ** 2)
def stripOKS(r, st):
    if st[2] == 3: return st[1] >= 0 and chk2(st[3], True, strip3Poly(r, st))
    return stripOK(r, st)
def edgeY(r):
    E = r['E']; ce = r['C'] * E
    return max(min(max(ce + r['W1'] * (E - r['H2']) + r['W2'] * r['H2'], ce + r['W1'] * r['H1'] + r['W2'] * (E - r['H1'])),
                   r['K']), 1 - E ** 2)
def edgePoly(r, p):
    E = r['E']
    return chartPoly(r, [[E - r['H2'], r['H1'] + r['H2'] - E]], E, [[r['H2'], E - r['H1'] - r['H2']]], E,
                     [[p[0]], [p[1]]], E ** 2)
def tiles(x, l, H):
    for st in l:
        if not (st[0] == x and st[1] >= 0): return False
        x = x + st[1]
    return x == H
def corners(r): return [(0, 0), (0, r['H2']), (r['H1'], 0), (r['H1'], r['H2'])]
def okS(r, ks, edge, strips):
    """Mirror of the hypotheses of UVRow.pairBoundS_of; ks = pieces of (0, 0), (0, h2), (h1, 0)."""
    N = r['N']
    return (r['q'] > 0 and r['E'] > 0 and all(len(r[k]) <= N + 1 for k in ('A', 'B1', 'B2', 'W')) and
            r['H1'] >= 0 and r['H2'] >= 0 and r['E'] <= r['H1'] + r['H2'] and
            all(cornerOK(r, al, be, k) for (al, be), k in zip(corners(r)[:3], ks)) and
            len(edge) > 0 and tiles(-r['E'] ** 2, edge, edgeY(r)) and
            all(chk2(p[3], True, edgePoly(r, p)) for p in edge) and
            len(strips) > 0 and tiles(0, strips, r['H1']) and all(stripOKS(r, s) for s in strips))
def ok(r, ks, strips):
    N = r['N']
    lenok = all(len(r[k]) <= N + 1 for k in ('A', 'B1', 'B2', 'W'))
    return (r['q'] > 0 and r['E'] > 0 and lenok and r['H1'] >= 0 and r['H2'] >= 0 and
            all(cornerOK(r, al, be, k) for (al, be), k in zip(corners(r), ks)) and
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

def plan_corner(r, al, be, fmax, log, edge=False):
    """Cut [-E^2, Y] into pieces passing at depth <= fmax (bisecting); edge: the edge a + b = 1 instead."""
    lo, hi = -r['E'] ** 2, (edgeY(r) if edge else cornerY(r, al, be))
    poly = (lambda p: edgePoly(r, p)) if edge else (lambda p: cornerPoly(r, al, be, p))
    todo = [(lo, hi - lo)]; out = []
    while todo:
        a0, a1 = todo.pop(0)
        f = min_depth(lambda f: chk2(f, True, poly((a0, a1, 0, f))), fmax)
        if f is not None:
            out.append((a0, a1, 0, f)); continue
        if a1 < 2:
            log('corner (%d, %d) piece [%d, %d] fails and cannot be split' % (al, be, a0, a0 + a1))
            return None
        h = a1 // 2
        todo[0:0] = [(a0, h), (a0 + h, a1 - h)]
        if len(out) + len(todo) > 4096:
            log('corner (%d, %d): over 4096 pieces' % (al, be)); return None
    return sorted(out)

def plan_strips(r, fmax, log, summ=False, flat=False):
    """Cut [0, H1] where the cap meets the ceiling (phi = 0) and where the ceiling line leaves the box
    (phi = W2 H2); bisect a failing strip. Returns the strip list or None."""
    H1, W1, W2, H2 = r['H1'], r['W1'], r['W2'], r['H2']
    cuts = {0, H1}
    if W1 != 0:
        for target in (0, W2 * H2):
            v = F(r['K'] - r['C'] * r['E'] - target, W1)
            for c in (int(v), int(v) + 1):
                if 0 < c < H1: cuts.add(c)
    if summ:  # where b = 1 - a leaves the box, and where the cap on it meets the ceiling
        E = r['E']; vs = [F(E - H2)]
        if W1 != W2: vs.append(F(r['K'] - r['C'] * E - W2 * E, W1 - W2))
        for v in vs:
            for c in {int(v), int(v) + (v.denominator > 1)}:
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
        kinds = [kind] if W2 <= 0 else [kind, 1 - kind]
        if flat and kind == 1: kinds = [0, 1]
        if summ and min(r['E'] - a0, r['E'] - a0 - a1) < H2 and (W2 <= 0 or min(p0, p1) >= 0):
            kinds = [3] + kinds if W2 * (2 * r['E'] - 2 * a0 - a1) <= p0 + p1 else kinds + [3]
        found = None
        for kd in kinds:
            f = min_depth(lambda f: stripOKS(r, (a0, a1, kd, f)), fmax)
            if f is not None:
                found = (a0, a1, kd, f); break
        if found is not None:
            out.append(found); continue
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
def lean_strip(p): return '⟨%s, %s, %d, %d⟩' % (lean_int(p[0]), lean_int(p[1]), p[2], p[3])

def absSum(l): return sum(abs(c) for c in l)
def diffL(q1, X, q, X1): return radd(rsmul(q1, X), rsmul(-q, X1))
def round_row(r, bits, log):
    """A rounded row r' and scale c on the same box with UVRow.roundOK r r' c (mirrored), or None.
    R ~ c R' with the largest coefficient of R' about 2^bits."""
    M = max(abs(c) for k in ('A', 'B1', 'B2', 'W') for c in r[k])
    k = (M.bit_length() - r['q'].bit_length()) - bits
    if r['K'] > r['E'] ** 2:
        log('no rounding: kappa > 1'); return None
    q1, c = (1, 2 ** k) if k >= 0 else (2 ** (-k), 1)
    r1 = dict(r); r1['q'] = q1
    for key in ('A', 'B1', 'B2', 'W'):
        r1[key] = [int(round(F(x * q1, c * r['q']))) for x in r[key]]
        while r1[key] and r1[key][-1] == 0: r1[key].pop()
    E = r['E']; cq = c * r['q']
    D = (E ** 2 * absSum(diffL(q1, r['A'], cq, r1['A'])) +
         r['H1'] * E * absSum(diffL(q1, r['B1'], cq, r1['B1'])) +
         r['H2'] * E * absSum(diffL(q1, r['B2'], cq, r1['B2'])) +
         r['H1'] * r['H2'] * absSum(diffL(q1, r['W'], cq, r1['W'])))
    r1['Lz'] = (q1 * r['Lz'] * E ** 2 - D) // (cq * E ** 2)
    assert roundOK(r, r1, c)
    log('rounded: q\' = %d, c = 2^%d, L/c - L\' = %.3e (max coef/(cq) %.3e)' % (
        q1, max(k, 0), float(F(r['Lz'], cq) - F(r1['Lz'], q1)), float(F(M, cq))))
    return r1, c
def roundOK(r, r1, c):
    E = r['E']; cq = c * r['q']
    return (r['q'] > 0 and r1['q'] > 0 and c > 0 and E > 0 and r['H1'] >= 0 and r['H2'] >= 0 and
            r['K'] <= E ** 2 and all(r[k] == r1[k] for k in ('E', 'H1', 'H2', 'C', 'W1', 'W2', 'K')) and
            E ** 2 * absSum(diffL(r1['q'], r['A'], cq, r1['A'])) +
            r['H1'] * E * absSum(diffL(r1['q'], r['B1'], cq, r1['B1'])) +
            r['H2'] * E * absSum(diffL(r1['q'], r['B2'], cq, r1['B2'])) +
            r['H1'] * r['H2'] * absSum(diffL(r1['q'], r['W'], cq, r1['W'])) <=
            (r1['q'] * r['Lz'] - cq * r1['Lz']) * E ** 2)

def lean_row(nm, r, doc):
    return f"""/-- {doc} -/
def {nm} : UVRow where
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
"""

KIMP = 'public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel'
SIMP = 'public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVSplit'
GLUE_MARK = '/-! Strip tests assembled from their pieces (`ChartsUVSplit`). -/'

def split_strip(r, i, st, K):
    """The strip test `chk2 f true P` cut K levels down: 2^K piece theorems on the subtrees (checked here
    first) and the theorem s_i assembling them with chk2_x / chk2_y and stripOK_k0 / stripOK_k1."""
    a0, a1, kind, f = st
    assert f >= K and a1 >= 0 and (kind == 0 or r['W2'] > 0)
    P = strip0Poly(r, st) if kind == 0 else strip1Poly(r, st)
    base = 'row.strip%dPoly %s' % (kind, lean_strip(st))
    pieces, idx = [], [0]
    def node(Q, expr, lvl):
        if lvl == K:
            d = (K % 2 == 0)
            assert chk2(f - K, d, Q), 'piece %d of strip %d fails' % (idx[0], i)
            nm = 's_%d_%d' % (i, idx[0]); idx[0] += 1
            pieces.append('theorem %s : chk2 %d %s (%s) = true := by decide +kernel'
                          % (nm, f - K, 'true' if d else 'false', expr))
            return nm
        if lvl % 2 == 0: L, R, lf, rf, comb = hxL(Q), hxR(Q), 'hxL', 'hxR', 'chk2_x'
        else: L, R, lf, rf, comb = hyL(Q), hyR(Q), 'hyL', 'hyR', 'chk2_y'
        return '(%s %s %s)' % (comb, node(L, '%s (%s)' % (lf, expr), lvl + 1), node(R, '%s (%s)' % (rf, expr), lvl + 1))
    tree = node(P, base, 0)
    hyp = '(by decide +kernel) (by decide +kernel)' if kind == 1 else '(by decide +kernel)'
    glue = 'theorem s_%d : row.stripOK %s = true :=\n  row.stripOK_k%d _ %s rfl\n    %s' % (i, lean_strip(st), kind, hyp, tree)
    return pieces, glue

def emit(r, r0, cscale, ks, strips, name, ns, src_sha, ssplit=0, summ=False):
    """ks: the four corners' pieces; with summ, the pieces of the first three corners and of the edge."""
    LS = lambda l: '[' + ',\n    '.join(lean_strip(p) for p in l) + ']'
    cn = ['00', '02', '10', 'E' if summ else '12']
    ca = ['0 0', '0 row.H2', 'row.H1 0', 'row.H1 row.H2']
    out = [f"""/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel

@[expose] public section

/-!
# Pair charts for the row `{name}` (generated)

Generated by `scripts/jaswal_ladder/uv/uv_charts.py` from a JSON row with sha256 `{src_sha}`.
`charts` is `Charts.PairChartsUVK` for `row`{' (the rounded row), and `charts0` for `row0`, the row as given' if r0 else ''}; each sign test is
its own declaration.
-/

namespace {ns}.{name}

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar
"""]
    if r0: out.append(lean_row('row0', r0, 'The row as given, in integers.'))
    out.append(lean_row('row', r, 'The row the charts check' + (' (rounded).' if r0 else '.')))
    for c, k in zip(cn, ks):
        out.append('def k%s : List UVRow.Strip :=\n  %s\n' % (c, LS(k)))
    out.append('/-- The cap-face strips. -/\ndef strips : List UVRow.Strip :=\n  %s\n' % LS(strips))
    out.append('theorem base : row.okBase%s k00 k02 k10 k%s strips = true := by decide +kernel\n' % ('S' if summ else '', cn[3]))
    for c, a, k in zip(cn, ca, ks):
        for i, p in enumerate(k):
            out.append('theorem c%s_%d : chk2 %d true (row.%s %s) = true := by decide +kernel'
                       % (c, i, p[3], 'edgePoly' if c == 'E' else 'cornerPoly ' + a, lean_strip(p)))
    glue = []
    for i, st in enumerate(strips):
        if ssplit and st[2] in (0, 1) and st[3] >= max(ssplit, 6):
            pcs, gl = split_strip(r, i, st, ssplit); out.extend(pcs); glue.append(gl)
        else:
            out.append('theorem s_%d : row.stripOK%s %s = true := by decide +kernel' % (i, 'S' if summ else '', lean_strip(st)))
    if glue:
        out.append('\n' + GLUE_MARK + '\n' + '\n\n'.join(glue))
        out[0] = out[0].replace(KIMP, KIMP + '\n' + SIMP)
    def cover(lst, nm, facts):
        pat = ' | '.join(['rfl'] * len(lst))
        return ('(by intro p hp; simp only [%s, List.mem_cons, List.mem_nil_iff, or_false] at hp\n'
                '        rcases hp with %s\n        exacts [%s])' % (nm, pat, ', '.join(facts)))
    args = [cover(k, 'k' + c, ['c%s_%d' % (c, i) for i in range(len(k))]) for c, k in zip(cn, ks)]
    args.append(cover(strips, 'strips', ['s_%d' % i for i in range(len(strips))]))
    if summ:
        assert not glue, 'strip splitting is not available with --sum'
        return emit_sum(out, args, r0, cscale, name, ns)
    out.append('\ntheorem ok : row.ok k00 k02 k10 k12 strips = true :=\n  row.ok_of_pieces k00 k02 k10 k12 strips base\n    ' +
               '\n    '.join(args) + '\n')
    out.append("""/-- **The pair charts of the row.** -/
theorem charts : Charts.PairChartsUVK ((row.H1 : ℝ) / row.E) ((row.H2 : ℝ) / row.E)
    ((row.C : ℝ) / row.E) ((row.W1 : ℝ) / row.E) ((row.W2 : ℝ) / row.E)
    ((row.K : ℝ) / (row.E : ℝ) ^ 2) ((row.Lz : ℝ) / row.q) row.R :=
  row.pairChartsUVK_of k00 k02 k10 k12 strips ok
""")
    if r0:
        out.append("""theorem round : UVRow.roundOK row0 row %d = true := by decide +kernel

/-- **The pair charts of the row as given.** -/
theorem charts0 : Charts.PairChartsUVK ((row0.H1 : ℝ) / row0.E) ((row0.H2 : ℝ) / row0.E)
    ((row0.C : ℝ) / row0.E) ((row0.W1 : ℝ) / row0.E) ((row0.W2 : ℝ) / row0.E)
    ((row0.K : ℝ) / (row0.E : ℝ) ^ 2) ((row0.Lz : ℝ) / row0.q) row0.R :=
  UVRow.pairChartsUVK_of_round row0 row %d round charts
""" % (cscale, cscale))
    out.append('end %s.%s\n' % (ns, name))
    return '\n'.join(out)

SUMIMP = 'public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVSum'
def emit_sum(out, args, r0, cscale, name, ns):
    """The end of a --sum module: charts by UVRow.pairBoundS_of, charts0 through the rounding."""
    st = lambda x: """Charts.PairBoundS ((%s.H1 : ℝ) / %s.E) ((%s.H2 : ℝ) / %s.E)
    ((%s.C : ℝ) / %s.E) ((%s.W1 : ℝ) / %s.E) ((%s.W2 : ℝ) / %s.E)
    ((%s.K : ℝ) / (%s.E : ℝ) ^ 2) ((%s.Lz : ℝ) / %s.q) %s.R""" .replace('%s', x)
    out[0] = out[0].replace(KIMP, SUMIMP).replace('Charts.PairChartsUVK', 'Charts.PairBoundS')
    out.append('\n/-- **The bound of the row on the marks with `a + b ≤ 1`.** -/\ntheorem charts : ' + st('row') +
               ' :=\n  row.pairBoundS_of k00 k02 k10 kE strips base\n    ' + '\n    '.join(args) + '\n')
    if r0:
        out.append('theorem round : UVRow.roundOK row0 row %d = true := by decide +kernel\n' % cscale)
        out.append('/-- **The bound of the row as given.** -/\ntheorem charts0 : ' + st('row0') +
                   ' :=\n  UVRow.pairBoundS_of_round row0 row %d round charts\n' % cscale)
    out.append('end %s.%s\n' % (ns, name))
    return '\n'.join(out)

def modname(path):
    rel = os.path.relpath(os.path.abspath(path), os.getcwd())
    assert rel.endswith('.lean') and not rel.startswith('..'), rel
    return rel[:-5].replace('/', '.')

HEADER = """/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

%s

@[expose] public section
"""

def emit_split(r, r0, cscale, ks, strips, name, ns, src_sha, out, group=8, ssplit=0, summ=False):
    """Split form: OUT/<name>/Row.lean (data + base), OUT/<name>/P<i>.lean (piece theorems, one strip or
    up to `group` corner pieces each), and OUT (assembly). Returns {path: text} in build order."""
    full = emit(r, r0, cscale, ks, strips, name, ns, src_sha, ssplit, summ).split('\n')
    base_dir = out[:-5]
    files = {}
    # the data part: everything up to and including `theorem base`
    k = next(j for j, l in enumerate(full) if l.startswith('theorem base'))
    pre = full[:k + 1]
    body_start = next(j for j, l in enumerate(pre) if l.startswith('namespace '))
    imp = SUMIMP if summ else KIMP
    rowtxt = (HEADER % imp) + '\n/-! Data of the row `%s` (generated, split form; source sha256 `%s`). -/\n\n' % (name, src_sha) + \
        '\n'.join(pre[body_start:]) + '\n\nend %s.%s\n' % (ns, name)
    rowp = os.path.join(base_dir, 'Row.lean'); files[rowp] = rowtxt
    pieces = [l for l in full if re.match(r'theorem (c(?:\d\d|E)_\d+|s_\d+(_\d+)?) :', l)
              and l.endswith(':= by decide +kernel')]
    one = [l for l in full if re.match(r'theorem (c(?:\d\d|E)_\d+|s_\d+(_\d+)?) :', l)]
    assert len(one) == len(pieces) + sum(1 for l in full if re.match(r'theorem s_\d+ :', l) and not l.endswith('kernel'))
    groups = []; cur = []
    for l in pieces:
        if l.startswith('theorem s_'):
            if cur: groups.append(cur); cur = []
            groups.append([l])
        else:
            cur.append(l)
            if len(cur) >= group: groups.append(cur); cur = []
    if cur: groups.append(cur)
    openl = 'open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar'
    parts = []
    for gi, g in enumerate(groups):
        pp = os.path.join(base_dir, 'P%d.lean' % gi); parts.append(pp)
        files[pp] = (HEADER % ('public import ' + modname(rowp))) + '\nnamespace %s.%s\n\n%s\n\n%s\n\nend %s.%s\n' % (
            ns, name, openl, '\n'.join(g), ns, name)
    rest = full[next(j for j, l in enumerate(full) if l.startswith('theorem ok ') or l == GLUE_MARK or (summ and l.startswith('/-- **The bound of the row on'))):]
    topimp = [modname(pp) for pp in parts] + ([SIMP.split()[-1]] if GLUE_MARK in full else [])
    files[out] = (HEADER % '\n'.join('public import ' + m for m in topimp)) + \
        '\n/-!\n# Pair charts for the row `%s` (generated, split form)\n\nData in `%s`, sign tests in `P*`.\n-/\n\nnamespace %s.%s\n\n%s\n\n' % (
            name, modname(rowp), ns, name, openl) + '\n'.join(rest)
    return files

def main():
    a = sys.argv[1:]
    src, out = a[0], a[1]
    ns = 'D4Packing.MarkedBridge.UVK.Gen'; fmax = 6; fcmax = 1; scale = 1
    if '--ns' in a: ns = a[a.index('--ns') + 1]
    if '--fmax' in a: fmax = int(a[a.index('--fmax') + 1])
    rbits = int(a[a.index('--round') + 1]) if '--round' in a else 0
    if '--fcmax' in a: fcmax = int(a[a.index('--fcmax') + 1])
    if '--scale' in a: scale = int(a[a.index('--scale') + 1])
    ssplit = int(a[a.index('--split-strips') + 1]) if '--split-strips' in a else 0
    import hashlib
    raw = open(src, 'rb').read(); sha = hashlib.sha256(raw).hexdigest()
    J = json.loads(raw)
    name = J['name']; assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name), name
    log = lambda m: print('[%s] %s' % (name, m), file=sys.stderr)
    r = to_row(J, scale); r0 = None; cscale = 1
    if rbits:
        rr = round_row(r, rbits, log)
        if rr is not None: r0, r, cscale = r, rr[0], rr[1]
    summ = '--sum' in a
    ks = []
    for i, (al, be) in enumerate(corners(r)):
        k = plan_corner(r, al, be, fcmax if not (summ and i == 3) else max(fcmax, 3), log, edge=summ and i == 3)
        if k is None:
            print('UV_FAIL corner %s' % name); sys.exit(2)
        ks.append(k)
    strips = plan_strips(r, fmax, log, summ, '--flat' in a)
    if strips is None:
        print('UV_FAIL face %s' % name); sys.exit(2)
    assert okS(r, ks[:3], ks[3], strips) if summ else ok(r, ks, strips)
    if '--split' in a:
        files = emit_split(r, r0, cscale, ks, strips, name, ns, sha, out, ssplit=ssplit, summ=summ)
        import shutil
        if os.path.isdir(out[:-5]): shutil.rmtree(out[:-5])
        os.makedirs(out[:-5])
        for fp, txt in files.items(): open(fp, 'w').write(txt)
        print('UV_SPLIT %s parts=%s' % (name, ','.join(modname(fp) for fp in files)))  # dict order: Row, P0..Pn, top
    else:
        open(out, 'w').write(emit(r, r0, cscale, ks, strips, name, ns, sha, ssplit, summ))
    print('UV_OK %s corner_pieces=%s strips=%d kinds=%s max_strip_depth=%d src_sha256=%s' % (
        name, '/'.join(str(len(k)) for k in ks), len(strips), ''.join(str(s[2]) for s in strips),
        max(s[3] for s in strips), sha))

if __name__ == '__main__':
    main()
