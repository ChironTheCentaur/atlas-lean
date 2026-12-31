"""BB7-T2d part 4: cells of the cut triple charts, and their coverage proofs.

usage: gen_cells.py H0 H1 H2 NS OUT.lean [OUT.json] [--plant cover]
  H0..H2  the mark box hA as exact rationals (e.g. 243747/500000, 1, 0)
  NS      the Lean namespace of the module

For every chart (F, J) of Charts.TripleChartsCut (F : Fin 3 -> Option Bool, J subset of {0,1,2,3}
(3 = the cut a+b+d <= 1), |J| = number of free marks) the marks run over
  { u in the box, u_a = 0 / hA_a as F says, sum u <= 1, and sum u = 1 if 3 in J }.
The free marks are, in order, swept marks and (if 3 in J) the last free mark, which is then
r - (sum of the others), r = 1 - (sum of the fixed marks). The swept marks' polytope is cut into
cells by Fourier-Motzkin elimination, last variable first: a cell picks, at each level, which lower
bound is the largest and which upper bound the smallest; that choice is a set of linear constraints
on the earlier variables, which are eliminated in turn. A cell is a TripleCut.Cell: lower and upper
bound of every mark, affine in the earlier marks.

The coverage proof (TripleCut.Cover) replays the same choices as case splits (le_total) on the
marks, and closes each leaf with the leaf's cell (all bounds by linarith) or by contradiction.

Writes a Lean module with: cells, tab, hcomp (decide), hfit (decide), hcov (per-chart theorems).
PLANT 'cover': leaves the last cell of the first chart with two swept marks out of its list;
PLANT 'bound': lowers one upper bound of the first swept cell by 1/1000 (hcov must fail in both).
"""
import sys, json
from fractions import Fraction as Fr
from itertools import product, combinations

args = [a for a in sys.argv[1:] if not a.startswith('--')]
BOX = None          # --box all | --box FILE (chart ids, one per line, e.g. cmmm_j012): those charts get one box cell
if '--box' in sys.argv:
    BOX = sys.argv[sys.argv.index('--box') + 1]
    args = [a for a in args if a != BOX]
    BOX = 'all' if BOX == 'all' else set(open(BOX).read().split())
POLE = None        # --pole A (c241 pole slices): only the charts with F A = some false (T2d/PoleCut.lean reduces
                   # the others to them at a vertex with hA A = 0); hcomp is stated for those charts only
if '--pole' in sys.argv:
    POLE = int(sys.argv[sys.argv.index('--pole') + 1])
    del args[args.index(sys.argv[sys.argv.index('--pole') + 1], 3)]   # the value after --pole (after H0..H2)
PLANT = ''
if '--plant' in sys.argv:
    PLANT = sys.argv[sys.argv.index('--plant') + 1]
    args = [a for a in args if a != PLANT]
hA = [Fr(a) for a in args[0:3]]
NS = args[3]
OUT = args[4]
OUTJ = args[5] if len(args) > 5 else None


def leq(c):
    """Lean rational literal"""
    c = Fr(c)
    if c.denominator == 1:
        return '(%d : ℚ)' % c.numerator
    return '((%d : ℚ) / %d)' % (c.numerator, c.denominator)


def lreal(c):
    c = Fr(c)
    if c.denominator == 1:
        return '(%d : ℝ)' % c.numerator
    return '((%d : ℝ) / %d)' % (c.numerator, c.denominator)


# ---------- affine forms over the marks u0,u1,u2: (const, (c0,c1,c2)) ----------
def aff(c, co=(0, 0, 0)):
    return (Fr(c), tuple(Fr(x) for x in co))


def asub(a, b):
    return (a[0] - b[0], tuple(x - y for x, y in zip(a[1], b[1])))


def aform(a):
    """Lean real expression of an affine form in u"""
    s = lreal(a[0])
    for i, x in enumerate(a[1]):
        if x:
            s += ' + %s * u %d' % (lreal(x), i)
    return s


def charts():
    for F in product([0, 1, None], repeat=3):
        if POLE is not None and F[POLE] != 0: continue
        k = sum(f is None for f in F)
        for J in combinations(range(4), k):
            yield F, J


def box_of(F, J):
    """one box cell: swept marks over [0, hA], the cut's mark r - (sum of the others), fixed marks fixed;
    the cover needs no split (the cell may stick out of the cut domain; the row must hold there too)"""
    out, tree, sw, eq, fixed = cells_of(F, J)
    if tree[0] == 'empty' or prune(tree)[0] == 'empty':
        return out, tree, sw, eq, fixed
    free = [a for a in range(3) if F[a] is None]
    r = 1 - sum(fixed.values())
    cl = []
    for a in range(3):
        if a in fixed:
            cl.append((aff(fixed[a]), aff(fixed[a])))
        elif a == eq:
            tot = aff(r, [-1 if i in sw else 0 for i in range(3)])
            cl.append((tot, tot))
        else:
            cl.append((aff(0), aff(hA[a])))
    return [cl], ('cell', 0), sw, eq, fixed


def cells_of(F, J):
    """-> (cells, proof-tree). A cell: list over marks of (lo, hi) affine forms; a tree node:
    ('split', lhs, rhs, left, right) meaning rcases le_total lhs rhs, or ('cell', i) or ('empty',)."""
    fixed = {a: (Fr(0) if F[a] == 0 else hA[a]) for a in range(3) if F[a] is not None}
    free = [a for a in range(3) if F[a] is None]
    cut = 3 in J
    r = 1 - sum(fixed.values())
    eq = free[-1] if cut else None
    sw = [a for a in free if a != eq]
    # constraints on the marks (affine forms f meaning f >= 0)
    cons = []
    for a in sw:
        cons.append(aff(0, [1 if i == a else 0 for i in range(3)]))                  # u_a >= 0
        cons.append(aff(hA[a], [-1 if i == a else 0 for i in range(3)]))            # hA_a - u_a >= 0
    tot = aff(r, [-1 if i in sw else 0 for i in range(3)])                         # r - sum sw
    if cut:
        cons.append(tot)                                                           # u_eq >= 0
        cons.append(asub(aff(hA[eq]), tot))                                        # hA_eq - u_eq >= 0
    else:
        cons.append(tot)                                                           # sum <= r (free others 0)
    out = []

    def finish(chosen):
        lo = {}
        hi = {}
        for a in range(3):
            if a in fixed:
                lo[a] = hi[a] = aff(fixed[a])
            elif a == eq:
                lo[a] = hi[a] = tot
        for a, (l, h) in chosen.items():
            lo[a], hi[a] = l, h
        out.append([(lo[a], hi[a]) for a in range(3)])
        return ('cell', len(out) - 1)

    def rec(level, cons, chosen):
        # level: index into sw (eliminate sw[level] .. down to 0); cons: f >= 0 on marks sw[:level+1]
        if not feasible([(f, False) for f in cons]):
            return ('empty',)
        if level < 0:
            return finish(chosen)
        a = sw[level]
        lows, ups, rest = [], [], []
        for f in cons:
            ca = f[1][a]
            if ca > 0:      # ca u_a + g >= 0  ->  u_a >= -g/ca
                g = (f[0], tuple(0 if i == a else x for i, x in enumerate(f[1])))
                lows.append((-g[0] / ca, tuple(-x / ca for x in g[1])))
            elif ca < 0:    # u_a <= g/(-ca)
                g = (f[0], tuple(0 if i == a else x for i, x in enumerate(f[1])))
                ups.append((g[0] / -ca, tuple(x / -ca for x in g[1])))
            else:
                rest.append(f)
        lows = list(dict.fromkeys(lows))
        ups = list(dict.fromkeys(ups))

        def pick(L, better, k, conds):
            # choose a winner of L by sequential comparisons; yields (winner, conds list, tree builder)
            pass

        def choose_low(i, cands, conds):
            # cands: remaining lower bounds; returns tree
            if len(cands) == 1:
                return choose_up(cands[0], list(ups), conds)
            x, y = cands[0], cands[1]
            R = cons + conds
            if implied(R, asub(y, x)):
                return choose_low(i, [y] + cands[2:], conds)
            if implied(R, asub(x, y)):
                return choose_low(i, [x] + cands[2:], conds)
            # le_total (x) (y): x <= y -> y wins so far ; y <= x -> x wins
            t1 = choose_low(i, [y] + cands[2:], conds + [asub(y, x)])
            t2 = choose_low(i, [x] + cands[2:], conds + [asub(x, y)])
            return ('split', x, y, t1, t2)

        def choose_up(lo, cands, conds):
            if len(cands) == 1:
                hi = cands[0]
                newc = rest + conds + [asub(hi, lo)]
                newc = [f for f in newc if any(f[1]) or f[0] != 0]
                ch = dict(chosen)
                ch[a] = (lo, hi)
                return rec(level - 1, newc, ch)
            x, y = cands[0], cands[1]
            R = cons + conds
            if implied(R, asub(y, x)):
                return choose_up(lo, [x] + cands[2:], conds)
            if implied(R, asub(x, y)):
                return choose_up(lo, [y] + cands[2:], conds)
            t1 = choose_up(lo, [x] + cands[2:], conds + [asub(y, x)])     # x <= y: x smaller
            t2 = choose_up(lo, [y] + cands[2:], conds + [asub(x, y)])     # y <= x
            return ('split', x, y, t1, t2)

        return choose_low(0, lows, [])

    tree = rec(len(sw) - 1, cons, {})
    return out, tree, sw, eq, fixed


def feasible(cs):
    """exact Fourier-Motzkin: is {f >= 0 (or > 0 if strict) for (f, strict) in cs} nonempty?"""
    cs = list(cs)
    for v in range(3):
        pos, neg, zer = [], [], []
        for f, st in cs:
            (pos if f[1][v] > 0 else neg if f[1][v] < 0 else zer).append((f, st))
        new = zer
        for fp, sp in pos:
            for fn, sn in neg:
                a, b = fp[1][v], -fn[1][v]
                g = (b * fp[0] + a * fn[0], tuple(b * x + a * y for x, y in zip(fp[1], fn[1])))
                new.append((g, sp or sn))
        cs = list(dict.fromkeys(new))
    return all(f[0] > 0 or (f[0] == 0 and not st) for f, st in cs)


def implied(cs, g):
    """does {cs >= 0} imply g >= 0 ?"""
    return not feasible([(f, False) for f in cs] + [((-g[0], tuple(-x for x in g[1])), True)])


def prune(tree):
    """drop splits whose both sides are empty"""
    if tree[0] != 'split':
        return tree
    a, b = prune(tree[3]), prune(tree[4])
    if a[0] == 'empty' and b[0] == 'empty':
        return ('empty',)
    return ('split', tree[1], tree[2], a, b)


def aff_lean(f):
    c, co = f
    assert co[2] == 0
    return '⟨%s, %s, %s⟩' % (leq(c), leq(co[0]), leq(co[1]))


L = []
L.append('''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleCut

/-!
# Cut triple charts of the mark box `(%s, %s, %s)`: cells and their coverage

Generated by `gen_cells.py` (BB7-T2d part 4); no number was typed. For every chart `(F, J)` of
`Charts.TripleChartsCut` the cells (Fourier–Motzkin, last mark first) and the proof that they cover
the chart's marks (`TripleCut.Cover`), by the same choices as case splits.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace %s

open D4Packing.CasePairs.Ordinary.TripleEx

/-- The mark box. -/
def hA : Fin 3 → ℚ := ![%s, %s, %s]
''' % (hA[0], hA[1], hA[2], NS, leq(hA[0]), leq(hA[1]), leq(hA[2])))

fl = {None: 'none', 0: 'some false', 1: 'some true'}
fz = {None: 'm', 0: '0', 1: 'h'}
entries = []
info = []
planted = False
for F, J in charts():
    cid = 'c%s_j%s' % (''.join(fz[f] for f in F), ''.join(map(str, J)) or 'n')
    isbox = BOX == 'all' or (BOX is not None and cid in BOX)
    cells, tree, sw, eq, fixed = (box_of if isbox else cells_of)(F, J)
    tree = prune(tree)
    drop = PLANT == 'cover' and not planted and len(cells) >= 1 and len(sw) >= 2
    if drop:
        planted = True
        L.append('-- PLANT cover: the last cell of this chart is left out of its list')
    if PLANT == 'bound' and not planted and sw:
        a0 = sw[0]
        lo0, hi0 = cells[0][a0]
        cells[0][a0] = (lo0, (hi0[0] - Fr(1, 1000), hi0[1]))
        planted = True
        L.append('-- PLANT bound: the upper bound of a swept mark of cell 0 is lowered by 1/1000')
    names = []
    for i, cl in enumerate(cells):
        nm = '%s_%d' % (cid, i)
        names.append(nm)
        L.append('/-- Cell %d of the chart `%s`. -/' % (i, cid))
        L.append('def %s : Cell :=\n  ⟨![%s],\n    ![%s]⟩\n' % (
            nm, ', '.join(aff_lean(lo) for lo, _ in cl), ', '.join(aff_lean(hi) for _, hi in cl)))
    Fl = '![%s]' % ', '.join(fl[f] for f in F)
    Jl = '{%s}' % ', '.join(map(str, J)) if J else '∅'
    L.append('/-- The cells of the chart `%s`. -/\ndef cells_%s : List Cell := [%s]\n' % (cid, cid, ', '.join(names[:-1] if drop else names)))

    # coverage proof
    P = []
    P.append('theorem cov_%s : Cover hA %s %s cells_%s := by' % (cid, Fl, Jl, cid))
    P.append('  intro u hb h0 h1 hs hc')
    P.append('  have b0 := hb 0\n  have b1 := hb 1\n  have b2 := hb 2')
    P.append('  simp only [hA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,')
    P.append('    Matrix.head_cons, Matrix.tail_cons] at b0 b1 b2')
    P.append('  push_cast at b0 b1 b2')
    P.append('  obtain ⟨b0, b0\'⟩ := b0\n  obtain ⟨b1, b1\'⟩ := b1\n  obtain ⟨b2, b2\'⟩ := b2')
    for a in range(3):
        if F[a] == 0:
            P.append('  have f%d : u %d = 0 := h0 %d rfl' % (a, a, a))
        elif F[a] == 1:
            P.append('  have f%d : u %d = %s := by have := h1 %d rfl; simp only [hA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this; push_cast at this; linarith' % (a, a, lreal(hA[a]), a))
    if 3 in J:
        P.append('  have hc\' := hc (by decide)')
    P.append('  clear hb h0 h1 hc')

    def emit(t):
        if t[0] == 'empty':
            return ['exfalso; linarith']
        if t[0] == 'cell':
            i = t[1]
            return ['refine ⟨%s, by simp [cells_%s], ?_⟩' % (names[i], cid),
                    'simp only [InCell, Aff.ev, %s, Matrix.cons_val_zero, Matrix.cons_val_one,' % names[i],
                    '  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]',
                    'push_cast',
                    'refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith']
        _, x, y, t1, t2 = t
        out = ['rcases le_total (%s) (%s) with hh | hh' % (aform(x), aform(y))]
        for s in (t1, t2):
            ls = emit(s)
            out.append('· ' + ls[0])
            out.extend('  ' + l for l in ls[1:])
        return out

    if cells and tree[0] == 'empty':
        tree = ('empty',)
    P.extend('  ' + l for l in emit(tree))
    L.extend(P)
    L.append('')
    entries.append((Fl, Jl, cid))
    info.append(dict(cid=cid, box=isbox, F=[f for f in F], J=list(J), sweep=sw, eq=eq, ncells=len(cells),
                     cells=[[[str(lo[0]), [str(x) for x in lo[1]], str(hi[0]), [str(x) for x in hi[1]]]
                             for lo, hi in cl] for cl in cells]))

L.append('/-- The table of cut charts. -/')
L.append('def tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell) := [\n  %s]\n' % ',\n  '.join(
    '(%s, %s, cells_%s)' % e for e in entries))
L.append('theorem hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)),\n'
         + ('    F %d = some false →\n' % POLE if POLE is not None else '') +
         '    J.card = D4Packing.MarkedBridge.Charts.nfree F → ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J := by\n'
         '  decide\n')
L.append('theorem hfit : ∀ q ∈ tab, ∀ c ∈ q.2.2, c.fits q.2.1 = true := by\n  decide +kernel\n')
L.append('theorem hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2 := by\n'
         '  simp only [tab, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,\n'
         '    and_true]\n'
         '  exact ⟨%s⟩\n' % ', '.join('cov_%s' % e[2] for e in entries))
L.append('end %s\n' % NS)
open(OUT, 'w').write('\n'.join(L))
if OUTJ:
    json.dump(dict(hA=[str(h) for h in hA], charts=info), open(OUTJ, 'w'), indent=1)
print('charts', len(entries), 'cells', sum(i['ncells'] for i in info), 'max', max(i['ncells'] for i in info))
