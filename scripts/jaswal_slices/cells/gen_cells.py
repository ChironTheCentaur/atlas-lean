#!/usr/bin/env python3
"""BB7-T2f G4b: the vertex charts of one triple piece of a c2624 slice, as checked cell covers.

usage: gen_cells.py DEPOSIT SLICE_REL TYPE BRANCH CAPCOMBO OUT.json [--lean OUT.lean --ns NS --mod MOD]

The piece is read with the deposit's own checker (products_signs.mark_domains / cap_parts): its rows
(dom + region, the deposit's order) and its three caps (sides 01, 02, 12). For every triple i < j < k
of constraints (rows, then caps at n + e) whose normals have a nonzero determinant, the set
{u in the piece : the rows among i, j, k tight} is covered by cells (Ordinary/TripleCut `Cell`: each
mark between two affine bounds in the earlier marks), by a cylindrical decomposition in the marks
that the face sweeps. The cover is certified by a split tree (`CellCharts.CTree`) whose leaves carry
Farkas multipliers for the six bounds of their cell, computed by exact LP (vertex enumeration) over
the leaf's constraints. Everything is exact (fractions). The Lean module re-checks the cover, the
completeness of the table and the fit of every cell by `decide +kernel`; a wrong number here can
only make the build fail.
"""
import sys, os, json, argparse
from fractions import Fraction as Fr
from itertools import combinations, product

ap = argparse.ArgumentParser()
ap.add_argument('dep'); ap.add_argument('rel'); ap.add_argument('typ'); ap.add_argument('branch', type=int)
ap.add_argument('combo'); ap.add_argument('out')
ap.add_argument('--lean', default=''); ap.add_argument('--ns', default=''); ap.add_argument('--mod', default='')
ap.add_argument('--plant', default='')     # cert: one Farkas multiplier changed; cell: one cell bound moved
a = ap.parse_args()

sys.path.insert(0, os.path.join(a.dep, 'checker', 'marked', 'two_class'))
sys.path.insert(0, os.path.join(a.dep, 'checker', 'marked'))
cwd = os.getcwd(); os.chdir(a.dep)
import products as Pm, products_signs as PS                      # noqa: E402
os.chdir(cwd)
raw_b = open(os.path.join(a.dep, 'certificates', a.rel), 'rb').read()
cert = Pm.Certificate(json.loads(raw_b))
t = tuple(int(ch) for ch in a.typ.lstrip('t'))
doms = PS.mark_domains(cert, t)
dom = doms[a.branch]
choices = [PS.cap_parts(cert, t[i], t[j], i, j, 3) for i, j in PS.SIDES]
combo = [int(ch) for ch in a.combo]
parts = [choices[e][combo[e]] for e in range(3)]
rows = [(tuple(Fr(x) for x in co), Fr(c)) for co, c in dom] + \
       [(tuple(Fr(x) for x in co), Fr(c)) for reg, _ in parts for co, c in reg]
caps = [(Fr(cp[0]), tuple(Fr(x) for x in cp[1])) for _, cp in parts]
n = len(rows)
ENDS = [(0, 1), (0, 2), (1, 2)]
for e, (i, j) in enumerate(ENDS):
    k3 = 3 - i - j
    assert caps[e][1][k3] == 0, 'cap %d reads its third mark' % e

# ---------------------------------------------------------------- exact linear algebra
def dot(x, y): return sum(p * q for p, q in zip(x, y))

def solve(A, b):
    """Unique solution of the square system, or None."""
    m = len(A)
    M = [list(A[i]) + [b[i]] for i in range(m)]
    for col in range(m):
        piv = next((r for r in range(col, m) if M[r][col] != 0), None)
        if piv is None: return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]; M[r] = [v - f * w for v, w in zip(M[r], M[col])]
    return [M[r][m] for r in range(m)]

def rank(V):
    M = [list(v) for v in V]; rk = 0
    ncol = len(M[0]) if M else 0
    for col in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col] / M[rk][col]; M[r] = [v - f * w for v, w in zip(M[r], M[rk])]
        rk += 1
    return rk

def det3(x, y, z):
    return z[0] * (x[1] * y[2] - x[2] * y[1]) + z[1] * (x[2] * y[0] - x[0] * y[2]) + z[2] * (x[0] * y[1] - x[1] * y[0])

def vertices(cons):
    """Vertices of {u : a.u <= c for (a, c) in cons} (bounded), with their active index sets."""
    found = {}
    uc = []
    for k in cons:
        if k not in uc: uc.append(k)
    for S in combinations(range(len(uc)), 3):
        x = solve([uc[i][0] for i in S], [uc[i][1] for i in S])
        if x is None: continue
        x = tuple(x)
        if x in found: continue
        if all(dot(p, x) <= c for p, c in uc):
            found[x] = True
    return sorted(found)

def neg(k): return (tuple(-v for v in k[0]), -k[1])

# ---------------------------------------------------------------- Farkas certificates
def farkas(base, V, target):
    """Sparse y >= 0 with sum y_i base_i normal = target normal, sum y_i c_i <= target c.
    V: the vertices of the region of base (nonempty, bounded)."""
    ta, tc = target
    best = max(V, key=lambda v: dot(ta, v))
    m = dot(ta, best)
    assert m <= tc, 'target %s not valid: max %s' % (target, m)
    act = [i for i, (p, c) in enumerate(base) if dot(p, best) == c]
    for size in range(0, 4):
        for S in combinations(act, size):
            if size == 0:
                if all(v == 0 for v in ta) and tc >= 0: return []
                continue
            # solve sum_{i in S} y_i p_i = ta (3 equations, size unknowns): least squares exact via a square subsystem
            cols = [base[i][0] for i in S]
            for rws in combinations(range(3), size):
                A = [[cols[j][r] for j in range(size)] for r in rws]
                y = solve(A, [ta[r] for r in rws])
                if y is None: continue
                if any(v < 0 for v in y): continue
                if all(sum(y[j] * cols[j][r] for j in range(size)) == ta[r] for r in range(3)):
                    if sum(y[j] * base[S[j]][1] for j in range(size)) <= tc:
                        return [(S[j], y[j]) for j in range(size) if y[j] != 0]
    raise AssertionError('no Farkas certificate for %s' % (target,))

def infeasible(base):
    """Sparse y >= 0 with sum y_i p_i = 0 and sum y_i c_i <= -1 (the region is empty)."""
    uc = list(range(len(base)))
    for size in range(1, 5):
        for S in combinations(uc, size):
            P = [base[i][0] for i in S]
            # null space of the 3 x size matrix [p_i]
            M = [[P[j][r] for j in range(size)] for r in range(3)]
            # basis of {y : M y = 0}
            Mm = [row[:] for row in M]; piv = []; rk = 0
            for col in range(size):
                pr = next((r for r in range(rk, 3) if Mm[r][col] != 0), None)
                if pr is None: continue
                Mm[rk], Mm[pr] = Mm[pr], Mm[rk]
                pv = Mm[rk][col]; Mm[rk] = [v / pv for v in Mm[rk]]
                for r in range(3):
                    if r != rk and Mm[r][col] != 0:
                        f = Mm[r][col]; Mm[r] = [v - f * w for v, w in zip(Mm[r], Mm[rk])]
                piv.append(col); rk += 1
            free = [c for c in range(size) if c not in piv]
            if len(free) != 1: continue
            y = [Fr(0)] * size; y[free[0]] = Fr(1)
            for r, pc in enumerate(piv): y[pc] = -Mm[r][free[0]]
            if all(v >= 0 for v in y) or all(v <= 0 for v in y):
                if all(v <= 0 for v in y): y = [-v for v in y]
                s = sum(y[j] * base[S[j]][1] for j in range(size))
                if s < 0:
                    sc = Fr(-1) / s
                    return [(S[j], y[j] * sc) for j in range(size) if y[j] != 0]
    raise AssertionError('empty region without a small certificate')

# ---------------------------------------------------------------- cells
E3 = [tuple(Fr(int(i == a)) for i in range(3)) for a in range(3)]

def aff(c=Fr(0), a0=Fr(0), a1=Fr(0)): return (Fr(c), Fr(a0), Fr(a1))

def cell_cons(lo, hi):
    """The six constraints of a cell (CellCharts.cellCons)."""
    return [((Fr(-1), Fr(0), Fr(0)), -lo[0][0]), ((Fr(1), Fr(0), Fr(0)), hi[0][0]),
            ((lo[1][1], Fr(-1), Fr(0)), -lo[1][0]), ((-hi[1][1], Fr(1), Fr(0)), hi[1][0]),
            ((lo[2][1], lo[2][2], Fr(-1)), -lo[2][0]), ((-hi[2][1], -hi[2][2], Fr(1)), hi[2][0])]

def classify(V):
    """Swept marks (in order) and, for each dependent mark, its affine function of the earlier swept marks."""
    D = [tuple(x - y for x, y in zip(v, V[0])) for v in V[1:]]
    swept, dep = [], {}
    for m in range(3):
        if rank([[d[b] for b in swept + [m]] for d in D] or [[0]]) > len(swept):
            swept.append(m)
        else:
            # u_m = c + sum_b alpha_b u_b on the hull
            if swept:
                Bs = [d for d in D]
                # pick len(swept) rows of D independent on swept coords
                sel = []
                for d in Bs:
                    if rank([[x[b] for b in swept] for x in sel + [d]]) > len(sel): sel.append(d)
                    if len(sel) == len(swept): break
                alpha = solve([[d[b] for b in swept] for d in sel], [d[m] for d in sel])
            else:
                alpha = []
            c = V[0][m] - sum(al * V[0][b] for al, b in zip(alpha, swept))
            co = [Fr(0), Fr(0)]
            for al, b in zip(alpha, swept): co[b] = al
            dep[m] = aff(c, co[0], co[1])
    return swept, dep

def extreme(cons, sense, coord, fix):
    """min (sense=-1) or max (sense=+1) of u_coord over cons with u_b = x for (b, x) in fix."""
    extra = []
    for b, x in fix:
        extra.append((E3[b], x)); extra.append((tuple(-v for v in E3[b]), -x))
    V = vertices(cons + extra)
    assert V, 'empty section'
    vals = [v[coord] for v in V]
    return max(vals) if sense > 0 else min(vals)

def line_through(x0, y0, x1, y1):
    s = (y1 - y0) / (x1 - x0)
    return (y0 - s * x0, s)          # y = c + s x

def build(face, V):
    """(cells, tree-shape) of the face. tree-shape: ('leaf', cell) | ('node', a, c, l, r)."""
    swept, dep = classify(V)
    d = len(swept)

    def mk(bounds):
        """bounds: mark -> (lo aff, hi aff) for swept marks; dependent marks lo = hi = dep."""
        lo, hi = [], []
        for m in range(3):
            if m in dep: lo.append(dep[m]); hi.append(dep[m])
            else: lo.append(bounds[m][0]); hi.append(bounds[m][1])
        return (lo, hi)

    def affOf(m, c, slopes):
        """An affine bound of mark m: constant c plus slopes {b: s} on earlier marks."""
        co = [Fr(0), Fr(0)]
        for b, s in slopes.items():
            assert b < m; co[b] = s
        return aff(c, co[0], co[1])

    if d == 0:
        return ('leaf', mk({}))
    if d == 1:
        s0 = swept[0]
        vals = [v[s0] for v in V]
        return ('leaf', mk({s0: (aff(min(vals)), aff(max(vals)))}))
    if d == 2:
        p, q = swept
        xs = sorted(set(v[p] for v in V))
        lo_pts = [extreme(face, -1, q, [(p, x)]) for x in xs]
        hi_pts = [extreme(face, +1, q, [(p, x)]) for x in xs]
        # merge slabs where both chains are straight
        brk = [0]
        for i in range(1, len(xs) - 1):
            l1 = line_through(xs[brk[-1]], lo_pts[brk[-1]], xs[i], lo_pts[i])
            l2 = line_through(xs[i], lo_pts[i], xs[i + 1], lo_pts[i + 1])
            h1 = line_through(xs[brk[-1]], hi_pts[brk[-1]], xs[i], hi_pts[i])
            h2 = line_through(xs[i], hi_pts[i], xs[i + 1], hi_pts[i + 1])
            if l1 != l2 or h1 != h2: brk.append(i)
        brk.append(len(xs) - 1)
        leaves = []
        for i0, i1 in zip(brk, brk[1:]):
            lc, ls = line_through(xs[i0], lo_pts[i0], xs[i1], lo_pts[i1])
            hc, hs = line_through(xs[i0], hi_pts[i0], xs[i1], hi_pts[i1])
            b = {p: (affOf(p, xs[i0], {}), affOf(p, xs[i1], {})),
                 q: (affOf(q, lc, {p: ls}), affOf(q, hc, {p: hs}))}
            # an earlier dependent mark is constant (it can only depend on earlier swept marks)
            leaves.append((xs[i1], mk(b)))
        def chain(ls_):
            if len(ls_) == 1: return ('leaf', ls_[0][1])
            return ('node', E3[p], ls_[0][0], ('leaf', ls_[0][1]), chain(ls_[1:]))
        return chain(leaves)
    # d == 3: the whole piece
    def traj(x):
        """Cross-section vertices at u0 = x, each with its trajectory u1 = c + s u0 (from a defining pair)."""
        sec = face + [(E3[0], x), (tuple(-v for v in E3[0]), -x)]
        Vx = vertices(sec)
        out = []
        for v in Vx:
            act = [k for k in face if dot(k[0], v) == k[1]]
            tr = None
            for k1, k2 in combinations(act, 2):
                A = [[k1[0][1], k1[0][2]], [k2[0][1], k2[0][2]]]
                if A[0][0] * A[1][1] - A[0][1] * A[1][0] == 0: continue
                # u1(u0): solve for two values of u0
                s0 = solve(A, [k1[1] - k1[0][0] * 0, k2[1] - k2[0][0] * 0])
                s1 = solve(A, [k1[1] - k1[0][0] * 1, k2[1] - k2[0][0] * 1])
                cand = (s0[0], s1[0] - s0[0])
                if cand[0] + cand[1] * x == v[1]:
                    tr = cand if tr is None else tr
                    break
            assert tr is not None, 'no trajectory'
            out.append((v, tr))
        return out
    xs = sorted(set(v[0] for v in V))
    slabs = []
    todo = [(xs[i], xs[i + 1]) for i in range(len(xs) - 1)]
    while todo:
        x0, x1 = todo.pop(0)
        xm = (x0 + x1) / 2
        T = sorted(set(tr for _, tr in traj(xm)), key=lambda tr: tr[0] + tr[1] * xm)
        cross = None
        for t1, t2 in combinations(T, 2):
            if t1[1] != t2[1]:
                xc = (t2[0] - t1[0]) / (t1[1] - t2[1])
                if x0 < xc < x1: cross = xc; break
        if cross is not None:
            todo = [(x0, cross), (cross, x1)] + todo
            continue
        slabs.append((x0, x1, T))
    slabs.sort()
    slab_trees = []
    for x0, x1, T in slabs:
        xm = (x0 + x1) / 2
        lev = []
        for tr in T:
            if not lev or lev[-1][0] + lev[-1][1] * xm != tr[0] + tr[1] * xm: lev.append(tr)
        cells = []
        for f, g in zip(lev, lev[1:]):
            um = (f[0] + f[1] * xm + g[0] + g[1] * xm) / 2
            lowers = [k for k in face if k[0][2] < 0]
            uppers = [k for k in face if k[0][2] > 0]
            def bnd(k):   # u2 = (c - a0 u0 - a1 u1) / a2
                a0, a1, a2 = k[0]
                return (k[1] / a2, -a0 / a2, -a1 / a2)
            def at(bd): return bd[0] + bd[1] * xm + bd[2] * um
            lo2 = max((bnd(k) for k in lowers), key=at)
            hi2 = min((bnd(k) for k in uppers), key=at)
            b = {0: (aff(x0), aff(x1)), 1: (aff(f[0], f[1]), aff(g[0], g[1])),
                 2: (aff(*lo2), aff(*hi2))}
            cells.append((g, mk(b)))
        def chain(ls_):
            if len(ls_) == 1: return ('leaf', ls_[0][1])
            g = ls_[0][0]      # split u1 <= g(u0): (-s, 1, 0) . u <= c
            return ('node', (-g[1], Fr(1), Fr(0)), g[0], ('leaf', ls_[0][1]), chain(ls_[1:]))
        slab_trees.append((x1, chain(cells)))
    def schain(ls_):
        if len(ls_) == 1: return ls_[0][1]
        return ('node', E3[0], ls_[0][0], ls_[0][1], schain(ls_[1:]))
    return schain(slab_trees)

# ---------------------------------------------------------------- charts
def nrm(m):
    if m < n: return rows[m][0]
    e = m - n
    return tuple(-v for v in caps[e][1])

entries = []
stats = dict(entries=0, empty=0, cells=0, by_dim={})
for i, j, k in combinations(range(n + 3), 3):
    if det3(nrm(i), nrm(j), nrm(k)) == 0: continue
    S = [m for m in (i, j, k) if m < n]
    base = list(rows) + [x for m in S for x in (rows[m], neg(rows[m]))]
    V = vertices(base)
    cells, tree = [], None
    if not V:
        tree = ('empty', infeasible(base)); stats['empty'] += 1
    else:
        shape = build(base, V)
        def certify(sh, b):
            if sh[0] == 'leaf':
                lo, hi = sh[1]
                Vb = vertices(b)
                if not Vb:
                    return ('empty', infeasible(b))
                cells.append((lo, hi))
                return ('leaf', len(cells) - 1, [farkas(b, Vb, kk) for kk in cell_cons(lo, hi)])
            _, av, c, l, r = sh
            return ('node', av, c, certify(l, b + [(av, c)]), certify(r, b + [neg((av, c))]))
        tree = certify(shape, base)
        dim = len(classify(V)[0])
        stats['by_dim'][dim] = stats['by_dim'].get(dim, 0) + 1
    stats['entries'] += 1; stats['cells'] += len(cells)
    entries.append(dict(i=i, j=j, k=k, cells=cells, tree=tree))

if a.plant == 'cert':      # one multiplier of the first leaf certificate doubled
    def first_leaf(tr):
        if tr[0] == 'leaf': return tr
        if tr[0] == 'node': return first_leaf(tr[3]) or first_leaf(tr[4])
        return None
    for q in entries:
        lf = first_leaf(q['tree'])
        if lf and any(lf[2]):
            cs = next(c for c in lf[2] if c)
            cs[0] = (cs[0][0], cs[0][1] * 2 + 1); break
if a.plant == 'cell':      # the upper bound of mark 0 of the first cell lowered
    for q in entries:
        if q['cells']:
            lo, hi = q['cells'][0]
            hi[0] = (hi[0][0] - Fr(1, 1000), hi[0][1], hi[0][2]); break

def js(x):
    if isinstance(x, Fr): return [x.numerator, x.denominator]
    if isinstance(x, (list, tuple)): return [js(v) for v in x]
    if isinstance(x, dict): return {k: js(v) for k, v in x.items()}
    return x
json.dump(dict(slice=a.rel, type=a.typ, branch=a.branch, combo=a.combo, rows=js(rows), caps=js(caps),
               entries=js(entries), stats=stats), open(a.out, 'w'))
print(json.dumps(stats))

# ---------------------------------------------------------------- Lean
if a.lean:
    def q(x):
        x = Fr(x)
        if x.denominator == 1: return '(%d : ℚ)' % x.numerator
        return '((%d : ℤ) / (%d : ℤ) : ℚ)' % (x.numerator, x.denominator)
    def vec(v): return '![%s]' % ', '.join(q(x) for x in v)
    def con(k): return '(%s, %s)' % (vec(k[0]), q(k[1]))
    def affL(f): return '⟨%s, %s, %s⟩' % (q(f[0]), q(f[1]), q(f[2]))
    def cellL(c): return '{ lo := ![%s], hi := ![%s] }' % (', '.join(affL(f) for f in c[0]), ', '.join(affL(f) for f in c[1]))
    def cert(y): return '[%s]' % ', '.join('(%d, %s)' % (i, q(v)) for i, v in y)
    def treeL(tr):
        if tr[0] == 'leaf': return '(.leaf %d [%s])' % (tr[1], ', '.join(cert(y) for y in tr[2]))
        if tr[0] == 'empty': return '(.empty %s)' % cert(tr[1])
        return '(.node %s %s %s %s)' % (vec(tr[1]), q(tr[2]), treeL(tr[3]), treeL(tr[4]))
    L = []
    L.append('''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.CellCharts

/-!
# Cell charts of one triple piece of `%s`

Type `%s`, floor branch %d, cap parts %s. Generated by `scripts/jaswal_slices/cells/gen_cells.py`:
the piece's rows and caps (the deposit's `mark_domains` / `cap_parts`), and for each of its %d
vertex charts the cells of its tight set and the cover tree. Checked here by `decide +kernel`:
the table is complete, every cover tree checks, every cell fits.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace %s

open D4Packing.CasePairs.Ordinary.TripleEx D4Packing.CasePairs.T2f.CellCharts
''' % (a.rel, a.typ, a.branch, a.combo, len(entries), a.ns))
    L.append('/-- The rows of the piece. -/\ndef rowsQ : List Con :=\n  [%s]\n' % ',\n    '.join(con(r) for r in rows))
    L.append('/-- The cap constants. -/\ndef bq : Fin 3 → ℚ := ![%s]\n' % ', '.join(q(c[0]) for c in caps))
    wrows = []
    for e, (i, j) in enumerate(ENDS):
        wrows.append(vec(caps[e][1]))
    L.append('/-- The cap slopes. -/\ndef wq : Fin 3 → Fin 3 → ℚ := ![%s]\n' % ', '.join(wrows))
    L.append('/-- The charts. -/\ndef tab : List CEntry :=\n  [%s]\n' % ',\n    '.join(
        '⟨%d, %d, %d, [%s], %s⟩' % (e['i'], e['j'], e['k'], ', '.join(cellL(c) for c in e['cells']), treeL(e['tree']))
        for e in entries))
    L.append('''theorem comp : compOK rowsQ wq tab = true := by decide +kernel

theorem cov_all : (tab.all fun q => q.tree.ok q.cells (tightBase rowsQ (q.rowsT rowsQ.length))) = true := by
  decide +kernel

theorem fit_all : (tab.all fun q => q.cells.all fun cl => cl.fits (q.capJ rowsQ.length)) = true := by
  decide +kernel

theorem cov : ∀ q ∈ tab, q.tree.ok q.cells (tightBase rowsQ (q.rowsT rowsQ.length)) = true := by
  have := cov_all; rw [List.all_eq_true] at this; exact this

theorem fit : ∀ q ∈ tab, ∀ cl ∈ q.cells, cl.fits (q.capJ rowsQ.length) = true := by
  have := fit_all; rw [List.all_eq_true] at this
  exact fun q hq => by have h := this q hq; rw [List.all_eq_true] at h; exact h

end %s
''' % a.ns)
    open(a.lean, 'w').write('\n'.join(L))
