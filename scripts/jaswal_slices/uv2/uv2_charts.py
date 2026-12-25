#!/usr/bin/env python3
"""Pair charts under two caps (bent slices): JSON pair row -> Lean module proving Charts.PairChartsUV2K by
`decide +kernel` on UV2Row.ok (MarkedBound/Bridge/ChartsUV2CapKernel.lean), one declaration per sign test.

Input: a JSON row of gen_bent_json.py: the keys of scripts/jaswal_ladder/uv/uv_charts.py (A, B1, B2, W, h1, h2,
c0, w1, w2, L, optional kappa) plus the second cap c0b, w1b, w2b. The claim is R <= L at
  corners  a in {0, h1}, b in {0, h2}, -1 <= y <= min(cap1, cap2, kappa),
  face 1   (a, b) in the box with cap1 <= cap2 and cap1 <= kappa, y = cap1,
  face 2   (a, b) in the box with cap2 <= cap1 and cap2 <= kappa, y = cap2.
Usage: uv2_charts.py ROW.json OUT.lean [--ns NS] [--fmax 8] [--fcmax 1] [--round BITS] [--scale M] [--grid D]
--grid D checks the charts on parameters over the denominator D (a box and caps at least the given ones, `coarse`)
and adds `bound`, BoundUV2 of the row as given on the given parameters (BoundUV2.mono, corners by norm_num).
The Bernstein tests, the integer rows, the corner charts and the rounding are uv_charts.py's own functions (imported,
not copied); the face charts mirror UV2K.facePoly / stripOK / faceBase list op for list op (faces cut along the
cosine Y = E^2 cap, the first mark between ends, b from the cap). The kernel is the check, this
script only proposes.
"""
import sys, os, json, re, hashlib
from fractions import Fraction as F
from math import lcm, floor, ceil
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'jaswal_ladder', 'uv'))
import uv_charts as U
sys.setrecursionlimit(100000)

# ---- the row in integers, two caps ------------------------------------------------------------
KEYS = ('h1', 'h2', 'c0', 'w1', 'w2', 'c0b', 'w1b', 'w2b')
def coarse(J, D):
    """Parameters over the denominator D with a box and caps at least the given ones on the given box:
    h' = ceil(h D)/D, w' = round(w D)/D, c' = ceil((c + max(0, w1 - w1') h1' + max(0, w2 - w2') h2') D)/D.
    (Lean: BoundUV2.mono with cap_le_of_corners at the four corners, checked there exactly.)"""
    q = {k: U.Q(J[k]) for k in KEYS}
    up = lambda x: F(ceil(x * D), D)
    out = dict(J)
    h1, h2 = up(q['h1']), up(q['h2'])
    out['h1'], out['h2'] = h1, h2
    for c, w1, w2 in (('c0', 'w1', 'w2'), ('c0b', 'w1b', 'w2b')):
        v1, v2 = F(round(q[w1] * D), D), F(round(q[w2] * D), D)
        out[w1], out[w2] = v1, v2
        out[c] = up(q[c] + max(F(0), q[w1] - v1) * h1 + max(F(0), q[w2] - v2) * h2)
    for k in KEYS:
        x = out[k]; out[k] = x.numerator if x.denominator == 1 else '%d/%d' % (x.numerator, x.denominator)
    return out

def to_row2(J, scale=1):
    E0 = U.to_row(J)['E']
    sec = [U.Q(J[k]) for k in ('c0b', 'w1b', 'w2b')]
    E1 = E0
    for v in sec: E1 = lcm(E1, v.denominator)
    r = U.to_row(J, scale * (E1 // E0))
    E = r['E']
    C2, W12, W22 = (int(v * E) for v in sec)
    assert all(F(x, E) == v for x, v in zip((C2, W12, W22), sec))
    if J.get('kappa') is None:   # the ceiling: the larger cap's top over the box corners (never binds)
        r['K'] = max(r['K'], max(C2 * E + W12 * al + W22 * be for al in (0, r['H1']) for be in (0, r['H2'])))
    return r, (C2, W12, W22)

def cornerEmpty(r, c2, al, be):
    """UV2Row.cornerEmpty (ChartsUV2CapEmpty.lean): min(E^2 cap1, E^2 cap2, K) < -E^2, no cosine at the corner."""
    E = r['E']; C2, W12, W22 = c2
    return min(r['C'] * E + r['W1'] * al + r['W2'] * be, C2 * E + W12 * al + W22 * be, r['K']) < -E ** 2
def cornerY2(r, c2, al, be):
    E = r['E']; C2, W12, W22 = c2
    return max(min(r['C'] * E + r['W1'] * al + r['W2'] * be, C2 * E + W12 * al + W22 * be, r['K']), 1 - E ** 2)

# ---- faces: mirror of UV2K.Face / Strip2 / facePoly / stripOK ------------------------------------
def faces(r, c2):
    E, C, W1, W2, K = r['E'], r['C'], r['W1'], r['W2'], r['K']; C2, W12, W22 = c2
    f1 = dict(Cc=C, V1=W1, V2=W2, rows=[(W1 - W12, W2 - W22, (C2 - C) * E), (W1, W2, K - C * E)])
    f2 = dict(Cc=C2, V1=W12, V2=W22, rows=[(W12 - W1, W22 - W2, (C - C2) * E), (W12, W22, K - C2 * E)])
    return f1, f2
# a strip: (Y0, Y1, lo, hi, empty, f): Y = E^2 cap in [Y0, Y0 + Y1]; lo / hi None or a row (P, Q, Rr) of rowsB
def rowsB(r, Fc): return [(0, -1, 0), (0, 1, r['H2'])] + Fc['rows']
def coef(Fc, ρ): return ρ[0] * Fc['V2'] - ρ[1] * Fc['V1']
def ql(Fc, st): return 1 if st[2] is None else -coef(Fc, st[2])
def qu(Fc, st): return 1 if st[3] is None else coef(Fc, st[3])
def nl0(Fc, st, E): return 0 if st[2] is None else st[2][1] * (st[0] - Fc['Cc'] * E) - st[2][2] * Fc['V2']
def nl1(st): return 0 if st[2] is None else st[2][1] * st[1]
def nu0(Fc, st, E, H1): return H1 if st[3] is None else st[3][2] * Fc['V2'] - st[3][1] * (st[0] - Fc['Cc'] * E)
def nu1(st): return 0 if st[3] is None else -(st[3][1] * st[1])
def Lc0(Fc, st, E): return nl0(Fc, st, E) * qu(Fc, st)
def Lc1(Fc, st): return nl1(st) * qu(Fc, st)
def Uc0(Fc, st, E, H1): return nu0(Fc, st, E, H1) * ql(Fc, st)
def Uc1(Fc, st): return nu1(st) * ql(Fc, st)
def memOK(r, Fc, o): return o is None or o in rowsB(r, Fc)
def facePoly(r, Fc, st, n, k):
    E, H1 = r['E'], r['H1']; a0, a1 = st[0], st[1]; q1, q2 = ql(Fc, st), qu(Fc, st)
    L0, L1, U0, U1 = Lc0(Fc, st, E), Lc1(Fc, st), Uc0(Fc, st, E, H1), Uc1(Fc, st)
    V1, V2, Cc = Fc['V1'], Fc['V2'], Fc['Cc']
    B01, B11 = -(V1 * (U0 - L0)), -(V1 * (U1 - L1))
    return U.chartPoly(r, [[n * L0 + k * (U0 - L0), U0 - L0], [n * L1 + k * (U1 - L1), U1 - L1]], n * (E * q1 * q2),
                       [[n * ((a0 - Cc * E) * q1 * q2 - V1 * L0) + k * B01, B01],
                        [n * (a1 * q1 * q2 - V1 * L1) + k * B11, B11]], n * (E * V2 * q1 * q2),
                       [[a0], [a1]], E ** 2)
def stripChk(r, Fc, st):
    n = st[6]
    return n > 0 and all(U.chk2(st[5], True, facePoly(r, Fc, st, n, k)) for k in range(n))
def stripBase(r, Fc, st):
    E, H1 = r['E'], r['H1']
    if not (st[1] >= 0 and ql(Fc, st) > 0 and qu(Fc, st) > 0 and memOK(r, Fc, st[2]) and memOK(r, Fc, st[3])):
        return False
    if st[4]:
        return Uc0(Fc, st, E, H1) < Lc0(Fc, st, E) and Uc0(Fc, st, E, H1) + Uc1(Fc, st) < Lc0(Fc, st, E) + Lc1(Fc, st)
    return True
def stripOK(r, Fc, st):
    return stripBase(r, Fc, st) and (st[4] or stripChk(r, Fc, st))
def range_of(r, Fc):
    """The cosine range (bot, top): rows along the cap (P V2 = Q V1); top Q > 0 with the lowest
    Y1 = Cc E + ceil(Rr V2 / Q); bot Q < 0 with the highest Y0 = Cc E + floor(Rr V2 / Q) if above Cc E."""
    CE = Fc['Cc'] * r['E']; V2 = Fc['V2']
    al = [ρ for ρ in Fc['rows'] if coef(Fc, ρ) == 0]
    Y1, ρt = min((CE + -((-ρ[2] * V2) // ρ[1]), ρ) for ρ in al if ρ[1] > 0)
    bs = [(CE + (ρ[2] * V2) // ρ[1], ρ) for ρ in al if ρ[1] < 0]
    bot = None
    if bs:
        Y0, ρb = max(bs)
        if Y0 > CE: bot = (ρb, Y0)
    return (bot, (ρt, Y1))
def ylo(r, Fc, rg): return Fc['Cc'] * r['E'] if rg[0] is None else rg[0][1]
def yrange(r, Fc, rg): return ylo(r, Fc, rg), max(ylo(r, Fc, rg), rg[1][1])
def faceBase(r, Fc, rg, strips):
    Y0, Y1 = yrange(r, Fc, rg); CE = Fc['Cc'] * r['E']; V1, V2 = Fc['V1'], Fc['V2']
    def along(ρ, Y, sgn):
        return ρ in Fc['rows'] and sgn * ρ[1] > 0 and ρ[0] * V2 == ρ[1] * V1 and ρ[2] * V2 <= ρ[1] * (Y - CE)
    return (V1 >= 0 and V2 > 0 and (rg[0] is None or along(rg[0][0], rg[0][1], -1)) and
            along(rg[1][0], rg[1][1], 1) and
            (rg[1][1] < Y0 or (len(strips) > 0 and U.tiles(Y0, [(s[0], s[1], 0, s[5]) for s in strips], rg[1][1]))))
def faceOK(r, Fc, rg, strips):
    return faceBase(r, Fc, rg, strips) and all(stripOK(r, Fc, s) for s in strips)
def ok2(r, c2, ks, s1, s2):
    N = r['N']
    lenok = all(len(r[k]) <= N + 1 for k in ('A', 'B1', 'B2', 'W'))
    f1, f2 = faces(r, c2)
    def corner_ok(al, be, ps):
        if ps is None: return cornerEmpty(r, c2, al, be)
        return len(ps) > 0 and U.tiles(-r['E'] ** 2, [(p[0], p[1], 0, p[5]) for p in ps], cornerY2(r, c2, al, be)) \
            and all(U.chk2(p[5], True, U.cornerPoly(r, al, be, (p[0], p[1], 0, p[5]))) for p in ps)
    return (r['q'] > 0 and r['E'] > 0 and lenok and r['H1'] >= 0 and r['H2'] >= 0 and
            all(corner_ok(al, be, k) for (al, be), k in zip(U.corners(r), ks)) and
            faceOK(r, f1, range_of(r, f1), s1) and faceOK(r, f2, range_of(r, f2), s2))

# ---- planning --------------------------------------------------------------------------------
def xval(r, Fc, cand, lower, Y):
    """a E at the cosine Y on the end `cand` (None: 0 / H1)."""
    if cand is None: return F(0) if lower else F(r['H1'])
    P, Q, Rr = cand
    return F(Rr * Fc['V2'] - Q * (Y - Fc['Cc'] * r['E']), coef(Fc, cand))
def plan_face(r, Fc, fmax, log):
    rg = range_of(r, Fc); Y0, Y1 = yrange(r, Fc, rg)
    if rg[1][1] < Y0: return []
    rows = rowsB(r, Fc)
    lows = [None] + [ρ for ρ in rows if coef(Fc, ρ) < 0]
    ups = [None] + [ρ for ρ in rows if coef(Fc, ρ) > 0]
    ends = [(c, True) for c in lows] + [(c, False) for c in ups]
    cuts = {Y0, Y1}
    for i in range(len(ends)):
        for j in range(i + 1, len(ends)):
            (c1, l1), (c2, l2) = ends[i], ends[j]
            d0 = xval(r, Fc, c1, l1, Y0) - xval(r, Fc, c2, l2, Y0)
            d1 = xval(r, Fc, c1, l1, Y0 + 1) - xval(r, Fc, c2, l2, Y0 + 1) - d0
            if d1 != 0:
                y = Y0 - d0 / d1
                for c in (floor(y), ceil(y)):
                    if Y0 < c < Y1: cuts.add(c)
    pts = sorted(cuts)
    todo = [(pts[i], pts[i + 1] - pts[i]) for i in range(len(pts) - 1)] or [(Y0, 0)]
    out = []
    while todo:
        a0, a1 = todo.pop(0)
        ys = (a0, a0 + a1)
        lo = max(lows, key=lambda c: min(xval(r, Fc, c, True, y) for y in ys))
        hi = min(ups, key=lambda c: max(xval(r, Fc, c, False, y) for y in ys))
        st = (a0, a1, lo, hi, True, 0, 1)
        if stripBase(r, Fc, st): out.append(st); continue
        emp = [(l_, h_) for l_ in lows for h_ in ups if stripBase(r, Fc, (a0, a1, l_, h_, True, 0, 1))]
        if emp: out.append((a0, a1, emp[0][0], emp[0][1], True, 0, 1)); continue
        got = None
        for n in (1, 2, 4, 8, 16, 32, 64):
            f = U.min_depth(lambda f: stripOK(r, Fc, (a0, a1, lo, hi, False, f, n)), min(fmax, 4))
            if f is not None: got = (a0, a1, lo, hi, False, f, n); break
        if got is not None: out.append(got); continue
        if a1 < 2:
            log('strip [%d, %d] fails at depth %d and cannot be split (use --scale)' % (a0, a0 + a1, fmax))
            return None
        h = a1 // 2
        todo[0:0] = [(a0, h), (a0 + h, a1 - h)]
        if len(out) + len(todo) > 4096: log('face: over 4096 strips'); return None
    return sorted(out)

# ---- Lean ------------------------------------------------------------------------------------
LI = U.lean_int
def lean_row3(ρ): return '(%s, %s, %s)' % (LI(ρ[0]), LI(ρ[1]), LI(ρ[2]))
def lean_end(o): return 'none' if o is None else 'some %s' % lean_row3(o)
def lean_strip2(s):
    return '⟨%s, %s, %s, %s, %s, %d, %d⟩' % (LI(s[0]), LI(s[1]), lean_end(s[2]), lean_end(s[3]),
                                             'true' if s[4] else 'false', s[5], s[6])
def lean_strip1(s): return '⟨%s, %s, 0, %d⟩' % (LI(s[0]), LI(s[1]), s[5])

def emit(r, r0, cscale, c2, ks, s1, s2, name, ns, src_sha, Jx=None):
    LS = lambda l: '[' + ',\n    '.join(lean_strip2(p) for p in l) + ']'
    cn = ['00', '02', '10', '12']
    ca = ['0 0', '0 row.H2', 'row.H1 0', 'row.H1 row.H2']
    C2, W12, W22 = c2
    E_ = any(k is None for k in ks)       # some corner empty: the okE route of ChartsUV2CapEmpty.lean
    imp = 'ChartsUV2CapEmpty' if E_ else 'ChartsUV2CapKernel'
    out = [f"""/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.{imp}

@[expose] public section

/-!
# Two-cap pair charts for the row `{name}` (generated)

Generated by `scripts/jaswal_slices/uv2/uv2_charts.py` from a JSON row with sha256 `{src_sha}`.
`charts` is `Charts.PairChartsUV2K` for `row`{' (the rounded row), and `charts0` for `row0`, the row as given' if r0 else ''}; each
sign test is its own declaration.
-/

namespace {ns}.{name}

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.MarkedBridge.UV2K D4Packing.Scalar
"""]
    if r0: out.append(U.lean_row('row0', r0, 'The row as given, in integers.'))
    out.append(U.lean_row('row', r, 'The row the charts check' + (' (rounded).' if r0 else '.')))
    out.append('/-- The row under its two caps. -/\ndef row2 : UV2Row := ⟨row, %s, %s, %s⟩\n' % (LI(C2), LI(W12), LI(W22)))
    t1, t2 = (range_of(r, Fc) for Fc in faces(r, c2))
    for i, t in enumerate((t1, t2), 1):
        bot = 'none' if t[0] is None else 'some (%s, %s)' % (lean_row3(t[0][0]), LI(t[0][1]))
        out.append('/-- The cosine range of face %d: rows along its cap and the bounds they keep. -/\n'
                   'def t%d : YRange := (%s, %s, %s)\n' % (i, i, bot, lean_row3(t[1][0]), LI(t[1][1])))
    for c, k in zip(cn, ks):
        if not E_: out.append('def k%s : List Strip2 :=\n  %s\n' % (c, LS(k)))
        elif k is None: out.append('/-- An empty corner (no admissible cosine). -/\ndef k%s : Option (List Strip2) := none\n' % c)
        else: out.append('def k%s : Option (List Strip2) :=\n  some %s\n' % (c, LS(k)))
    out.append('/-- The strips of the first cap face. -/\ndef strips1 : List Strip2 :=\n  %s\n' % LS(s1))
    out.append('/-- The strips of the second cap face. -/\ndef strips2 : List Strip2 :=\n  %s\n' % LS(s2))
    out.append('theorem base : row2.okBase%s t1 t2 k00 k02 k10 k12 strips1 strips2 = true := by decide +kernel\n' % ('E' if E_ else ''))
    for c, a, k in zip(cn, ca, ks):
        for i, p in enumerate(k or []):
            out.append('theorem c%s_%d : chk2 %d true (row.cornerPoly %s %s) = true := by decide +kernel'
                       % (c, i, p[5], a, lean_strip1(p)))
    for fi, (fn, ss) in enumerate((('face1', s1), ('face2', s2)), 1):
        for i, st in enumerate(ss):
            if not st[4]:
                out.append('theorem f%d_%d : stripChk row row2.%s %s = true := by decide +kernel'
                           % (fi, i, fn, lean_strip2(st)))
    def cover(lst, nm, facts):
        if not lst: return '(by intro p hp; simp [%s] at hp)' % nm
        pat = ' | '.join(['rfl'] * len(lst))
        return ('(by intro p hp; simp only [%s, List.mem_cons, List.mem_nil_iff, or_false] at hp\n'
                '        rcases hp with %s\n        exacts [%s])' % (nm, pat, ', '.join(facts)))
    def coverE(lst, nm, facts):
        if lst is None: return '(by unfold %s UV2Row.CornerChk; trivial)' % nm
        if not lst: return '(by unfold %s UV2Row.CornerChk; intro p hp; simp at hp)' % nm
        pat = ' | '.join(['rfl'] * len(lst))
        return ('(by unfold %s UV2Row.CornerChk; intro p hp\n        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp\n'
                '        rcases hp with %s\n        exacts [%s])' % (nm, pat, ', '.join(facts)))
    args = [(coverE if E_ else cover)(k, 'k' + c, ['c%s_%d' % (c, i) for i in range(len(k or []))]) for c, k in zip(cn, ks)]
    for fi, ss in ((1, s1), (2, s2)):
        args.append(cover(ss, 'strips%d' % fi,
                          ['fun h => absurd h (by decide)' if st[4] else 'fun _ => f%d_%d' % (fi, i)
                           for i, st in enumerate(ss)]))
    X = 'E' if E_ else ''
    out.append('\ntheorem ok : row2.ok%s t1 t2 k00 k02 k10 k12 strips1 strips2 = true :=\n'
               '  row2.ok%s_of_pieces t1 t2 k00 k02 k10 k12 strips1 strips2 base\n    ' % (X, X) + '\n    '.join(args) + '\n')
    out.append("""/-- **The two-cap pair charts of the row.** -/
theorem charts : Charts.PairChartsUV2K ((row.H1 : ℝ) / row.E) ((row.H2 : ℝ) / row.E)
    ((row.C : ℝ) / row.E) ((row.W1 : ℝ) / row.E) ((row.W2 : ℝ) / row.E) ((%s : ℤ) / (row.E : ℝ))
    ((%s : ℤ) / (row.E : ℝ)) ((%s : ℤ) / (row.E : ℝ)) ((row.K : ℝ) / (row.E : ℝ) ^ 2)
    ((row.Lz : ℝ) / row.q) row.R :=
  row2.pairChartsUV2K_of%s t1 t2 k00 k02 k10 k12 strips1 strips2 ok
""" % (LI(C2), LI(W12), LI(W22), X))
    if r0:
        out.append("""theorem round : UVRow.roundOK row0 row %d = true := by decide +kernel

/-- **The two-cap pair charts of the row as given.** -/
theorem charts0 : Charts.PairChartsUV2K ((row0.H1 : ℝ) / row0.E) ((row0.H2 : ℝ) / row0.E)
    ((row0.C : ℝ) / row0.E) ((row0.W1 : ℝ) / row0.E) ((row0.W2 : ℝ) / row0.E)
    ((%s : ℤ) / (row0.E : ℝ)) ((%s : ℤ) / (row0.E : ℝ)) ((%s : ℤ) / (row0.E : ℝ))
    ((row0.K : ℝ) / (row0.E : ℝ) ^ 2) ((row0.Lz : ℝ) / row0.q) row0.R :=
  pairChartsUV2K_of_round row0 row %s %s %s %d round charts
""" % (cscale, LI(C2), LI(W12), LI(W22), LI(C2), LI(W12), LI(W22), cscale))
    if Jx is not None:
        rr = 'row0' if r0 else 'row'; ch = 'charts0' if r0 else 'charts'
        q = {k: U.Q(Jx[k]) for k in KEYS}
        def R_(x): return '(%d : ℝ)' % x.numerator if x.denominator == 1 else '((%d : ℝ) / %d)' % (x.numerator, x.denominator)
        args = ' '.join(R_(q[k]) for k in KEYS)
        out.append("""/-- **The bound of the row as given, on the given (uncoarsened) box and caps.** -/
theorem bound : Charts.BoundUV2 %s %s %s %s %s %s %s %s ((%s.K : ℝ) / (%s.E : ℝ) ^ 2) ((%s.Lz : ℝ) / %s.q) %s.R := by
  refine (Charts.boundUV2_of_charts _ _ _ _ _ _ _ _ _ _ _ (R_bilP %s) %s).mono %s _ ?_ ?_ le_rfl ?_ ?_
  · simp only [%s]; norm_num
  · simp only [%s]; norm_num
  · exact Charts.cap_le_of_corners _ _ _ _ _ _ _ _ (by simp only [%s]; norm_num) (by simp only [%s]; norm_num)
      (by simp only [%s]; norm_num) (by simp only [%s]; norm_num)
  · exact Charts.cap_le_of_corners _ _ _ _ _ _ _ _ (by simp only [%s]; norm_num) (by simp only [%s]; norm_num)
      (by simp only [%s]; norm_num) (by simp only [%s]; norm_num)
""" % ((R_(q['h1']), R_(q['h2']), R_(q['c0']), R_(q['w1']), R_(q['w2']), R_(q['c0b']), R_(q['w1b']), R_(q['w2b']))
         + (rr, rr, rr, rr, rr, rr, ch, args) + (rr,) * 10))
    out.append('end %s.%s\n' % (ns, name))
    return '\n'.join(out)

def main():
    a = sys.argv[1:]
    src, outp = a[0], a[1]
    ns = 'D4Packing.MarkedBridge.UV2K.Gen'; fmax = 8; fcmax = 1; scale = 1
    if '--ns' in a: ns = a[a.index('--ns') + 1]
    if '--fmax' in a: fmax = int(a[a.index('--fmax') + 1])
    if '--fcmax' in a: fcmax = int(a[a.index('--fcmax') + 1])
    if '--scale' in a: scale = int(a[a.index('--scale') + 1])
    rbits = int(a[a.index('--round') + 1]) if '--round' in a else 0
    grid = int(a[a.index('--grid') + 1]) if '--grid' in a else 0
    raw = open(src, 'rb').read(); sha = hashlib.sha256(raw).hexdigest()
    J = json.loads(raw)
    name = J['name']; assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name), name
    log = lambda m: print('[%s] %s' % (name, m), file=sys.stderr)
    Jx = J
    if grid: J = coarse(J, grid)
    r, c2 = to_row2(J, scale); r0 = None; cscale = 1
    if rbits:
        rr = U.round_row(r, rbits, log)
        if rr is not None: r0, r, cscale = r, rr[0], rr[1]
    # corners: uv_charts' planner with the two-cap cosine top
    orig = U.cornerY
    U.cornerY = lambda rr_, al, be: cornerY2(rr_, c2, al, be)
    try:
        ks = []
        for al, be in U.corners(r):
            if cornerEmpty(r, c2, al, be):    # no admissible cosine: ChartsUV2CapEmpty's `none` corner
                ks.append(None); continue
            k = U.plan_corner(r, al, be, fcmax, log)
            if k is None: print('UV2_FAIL corner %s' % name); sys.exit(2)
            ks.append([(p[0], p[1], None, None, False, p[3], 1) for p in k])
    finally:
        U.cornerY = orig
    f1, f2 = faces(r, c2)
    s1 = plan_face(r, f1, fmax, log)
    if s1 is None: print('UV2_FAIL face1 %s' % name); sys.exit(2)
    s2 = plan_face(r, f2, fmax, log)
    if s2 is None: print('UV2_FAIL face2 %s' % name); sys.exit(2)
    assert ok2(r, c2, ks, s1, s2)
    open(outp, 'w').write(emit(r, r0, cscale, c2, ks, s1, s2, name, ns, sha, Jx if grid else None))
    print('UV2_OK %s corner_pieces=%s strips=%d/%d empty=%d/%d pieces=%d/%d max_depth=%d/%d src_sha256=%s' % (
        name, '/'.join('E' if k is None else str(len(k)) for k in ks), len(s1), len(s2), sum(s[4] for s in s1), sum(s[4] for s in s2),
        sum(s[6] for s in s1 if not s[4]), sum(s[6] for s in s2 if not s[4]),
        max([s[5] for s in s1] or [0]), max([s[5] for s in s2] or [0]), sha))

if __name__ == '__main__':
    main()
