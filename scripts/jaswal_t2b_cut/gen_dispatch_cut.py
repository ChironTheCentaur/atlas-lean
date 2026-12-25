#!/usr/bin/env python3
"""Dispatch theorem `T000.bound` of a T2b file whose type 000 needs the cut `u0 + u1 + u2 <= 1` (F27_24A_5).

usage: gen_dispatch_cut.py FILE TYPE OUT.lean DEPOSIT SHA [--stub]

The statement is the one gen_dispatch.py emits, so Certs/Closed do not change. The proof (T2a.CutMix.tripleBound_mix):
  * charts with a mark at 0: the box charts Triples/FILE/T000_cNN (numbered as in gen_dispatch.py), by vertex swaps;
  * charts with every mark at h or free: the cut charts of Cut/FILE/C000 (cells Cut/FILE/K000_*), by the same swaps;
  * the chart with every mark at h is empty, since 3 h > 1.
--stub replaces every chart/cell module by a sorry (to test the dispatch before the cells are built)."""
import sys, os, re
from itertools import product
GEN = os.path.dirname(os.path.abspath(__file__))
stub = '--stub' in sys.argv
F_, T_, out, dep, sha = [x for x in sys.argv[1:] if x != '--stub']
assert T_ == '000'
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
PK = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs'
C = open('%s/%s/T2b/Cut/%s/C000.lean' % (ATL, PK.replace('.', '/'), F_)).read()
LEAN = {'0': 'some false', 'h': 'some true', 'm': 'none'}
fl = lambda F: '![%s]' % ', '.join(LEAN[f] for f in F)
jl = lambda J: '{%s}' % ', '.join(map(str, J)) if J else '∅'


def swF(s, F): return (F[1], F[0], F[2]) if s == '01' else (F[0], F[2], F[1])
def swJ(s, J):
    E = [0, 2, 1, 3] if s == '01' else [1, 0, 2, 3]
    return tuple(sorted(E[e] for e in J))


def words(c):
    seen, fr = {c: []}, [c]
    while fr:
        nf = []
        for u in fr:
            for s in ('01', '12'):
                v = (swF(s, u[0]), swJ(s, u[1]))
                if v not in seen: seen[v] = seen[u] + [s]; nf.append(v)
        fr = nf
    return seen


JS = {n: {0: [()], 1: [(a,) for a in range(n)], 2: [(a, b) for a in range(n) for b in range(a + 1, n)],
          3: [(a, b, c) for a in range(n) for b in range(a + 1, n) for c in range(b + 1, n)]} for n in (3, 4)}
box = [(F, J) for F in product('0hm', repeat=3) for J in JS[3][F.count('m')]]
bidx = {c: i for i, c in enumerate(box)}
assert len(box) == 63
cut = {}
for F, J, n in re.findall(r'^def cells_c([hm0]{3})_j(\d+) : List Cell := \[(.*?)\]', C, re.M | re.S):
    cut[(tuple(F), tuple(map(int, J)))] = ('c%s_j%s' % (F, J), [x.strip() for x in n.split(',')])


def steps(c, tgt, word, card, kind):
    """the swap steps from the chart c to tgt"""
    L, cur = [], c
    for s in word:
        nx = (swF(s, cur[0]), swJ(s, cur[1]))
        L += ['apply %s_swap%s hR%s' % (kind, s, s),
              'rw [show swap%sF %s = %s by' % (s, fl(cur[0]), fl(nx[0])), '      funext a; fin_cases a <;> rfl,',
              '    show swap%s%s %s = %s by decide]' % (s, 'J' if kind == 'chartOK' else 'J4', jl(cur[1]), jl(nx[1]))]
        cur = nx
    assert cur == tgt
    return L


SIDE = os.path.exists('%s/%s/T2b/Cut/%s/Side.lean' % (ATL, PK.replace('.', '/'), F_))   # all-tight chart from Side.lean
J012 = (('m', 'm', 'm'), (0, 1, 2))
used_box, used_cut = set(), set()


def leaf_box(c):
    w = words(c); rep = min(w, key=lambda v: bidx[v]); i = bidx[rep]; used_box.add((i, rep))
    return steps(c, rep, w[rep], None, 'chartOK') + ['exact box_c%02d' % i]


def leaf_cut(c):
    w = words(c); rep = [v for v in w if v in cut]
    assert len(rep) == 1, (c, rep)
    used_cut.add(rep[0])
    return steps(c, rep[0], w[rep[0]], None, 'cutOK') + ['exact cut_%s' % cut[rep[0]][0]]


def cases(n, leaf, skip):
    L = ['  rcases hF0 with h0 | h0 | h0 <;> rcases hF1 with h1 | h1 | h1 <;> rcases hF2 with h2 | h2 | h2']
    for F in product('0hm', repeat=3):
        k = F.count('m')
        L.append('  · have hFeq : F = %s := by\n      funext a; fin_cases a <;> assumption\n    subst hFeq' % fl(F))
        sk = skip(F)
        if sk: L.append('    ' + sk); continue
        name = 'finset_fin%d_card_%d' % (n, k) if (n, k) != (4, 0) else None
        L.append('    have hJeq := %s (hJ.trans (by decide))' % ('%s J' % name if name else 'Finset.card_eq_zero.1'))
        js = JS[n][k]
        if len(js) == 1: L.append('    subst hJeq')
        else: L.append('    rcases hJeq with ' + ' | '.join(['rfl'] * len(js)))
        for J in js:
            ls = leaf((F, J))
            if len(js) == 1: L += ['    ' + l for l in ls]
            else: L += ['    · ' + ls[0]] + ['      ' + l for l in ls[1:]]
    return L


HF = ['  have hF%d : F %d = some false ∨ F %d = some true ∨ F %d = none := by\n'
      '    cases F %d with | none => simp | some b => cases b <;> simp' % ((i,) * 5) for i in range(3)]
bz = cases(3, leaf_box, lambda F: None if '0' in F else
           'exact absurd hz (by rintro ⟨a, ha⟩; fin_cases a <;> simp at ha)')
cz = cases(4, leaf_cut, lambda F: 'exact absurd rfl (hz %d)' % F.index('0') if '0' in F else
           'exact cutOK_ones h3 (by intro a; fin_cases a <;> rfl)' if F == ('h',) * 3 else None)
assert used_cut == set(cut), 'cut charts not used: %s' % (set(cut) - used_cut)
CNS, TNS = 'D4Packing.CasePairs.T2b.Cut.%s' % F_, 'D4Packing.CasePairs.T2b.Triples.%s' % F_
imp = ['%s.T2a.CutMix' % PK, '%s.T2b.Cut.%s.C000' % (PK, F_), '%s.T2b.Cut.%s.CutTab' % (PK, F_)]
if not stub:
    imp += ['%s.T2b.Triples.%s.T000_c%02d' % (PK, F_, i) for i, _ in sorted(used_box)]
    imp += ['%s.T2b.Cut.%s.K000_%s_j%s_c%s' % ((PK, F_) + re.match(r'c([hm0]{3})_j(\d+)_(\d+)$', cl).groups())
            for c in sorted(used_cut) if not (SIDE and c == J012) for cl in cut[c][1]]
    if SIDE: imp.append('%s.T2b.Cut.%s.Side' % (PK, F_))
D = dict(F=F_, T='Tab.t000', dep=dep, sha=sha, nb=len(used_box), nc=len(used_cut), ncell=sum(4 if SIDE and c == J012 else len(cut[c][1]) for c in used_cut))
L = ['''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module
'''] + ['public import ' + x for x in imp] + ['''
/-!
# Dispatch theorem `bound` for the triple `t000` of `%(F)s`, with the cut

The mark box of this triple goes over `u0 + u1 + u2 = 1`, and there the row is false. So the charts
with every mark at its cap or free are closed on the cut domain `u0 + u1 + u2 ≤ 1` (%(nc)d charts up to
symmetry, %(ncell)d cells); the charts with a mark at `0` are %(nb)d box charts up to symmetry.
Generated by `gen_dispatch_cut.py`.

Deposit file: `%(dep)s`
sha256: `%(sha)s`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b.Triples.%(F)s.T000

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.CutMix
open D4Packing.CasePairs.T2b D4Packing.CasePairs.T2b.Triples.%(F)s
open D4Packing.CasePairs.T2b.Cut.%(F)s

/-- The mark cap of the class. -/
noncomputable def hR : ℝ := (%(F)s.ubar 0 : ℝ)
/-- The constant of the caps. -/
noncomputable def bR : ℝ := (Tab.bQ 0 0 : ℝ)
/-- The slope of the caps. -/
noncomputable def wR : ℝ := (Tab.wQ 0 0 : ℝ)
/-- The row. -/
noncomputable def row : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  rowT sys_%(F)s %(F)s.tab.fd %(F)s.tab.md %(T)s

theorem two_h : 2 * hR < 1 := by
  have h : 2 * %(F)s.ubar 0 < 1 := by decide +kernel
  unfold hR; exact_mod_cast h

theorem h3 : 1 < 3 * hR := by
  have h : 1 < 3 * %(F)s.ubar 0 := by decide +kernel
  unfold hR; exact_mod_cast h

theorem hR01 : ∀ X Y Z A B D : ℝ, row X Z Y B A D = row X Y Z A B D :=
  rowT_swap01 %(F)s.tab sys_%(F)s (t := %(T)s) rfl Tab.flow_sym_000_01

theorem hR12 : ∀ X Y Z A B D : ℝ, row Y X Z A D B = row X Y Z A B D :=
  rowT_swap12 %(F)s.tab sys_%(F)s (t := %(T)s) rfl Tab.flow_sym_000_12

/-! ## The box charts used -/
''' % D]
for i, (F, J) in sorted(used_box):
    L.append('theorem box_c%02d : ChartOK ![hR, hR, hR] ![bR, bR, bR] (triW wR wR wR wR wR wR) (Tab.L000 : ℝ) row\n'
             '    %s %s := %s\n' % (i, fl(F), jl(J), 'by sorry' if stub else 'T000_c%02d.c%02d' % (i, i)))
L.append('''/-! ## The cut charts -/

theorem L_eq : CutTab.L Tab.t000 = Tab.L000 := by decide +kernel

/-- The shared data of the cut cells, in the form of the dispatch. -/
theorem cut_of {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}
    (h : CutOK (fun a => (C000.hA a : ℝ)) (fun e => (CutTab.bq Tab.t000 e : ℝ))
      (fun e a => (CutTab.wq Tab.t000 e a : ℝ)) (CutTab.L Tab.t000 : ℝ) row F J) :
    CutOK (fun _ => hR) (fun _ => bR) (fun _ _ => wR) (Tab.L000 : ℝ) row F J := by
  have e1 : (fun a => (C000.hA a : ℝ)) = fun _ => hR := by
    have : ∀ a, C000.hA a = %(F)s.ubar 0 := by decide +kernel
    funext a; rw [this a]; rfl
  have e2 : ∀ e, CutTab.bq Tab.t000 e = Tab.bQ 0 0 := by decide +kernel
  have e3 : ∀ e, CutTab.wq Tab.t000 e (TripleEx.ends e).1 = Tab.wQ 0 0 ∧
      CutTab.wq Tab.t000 e (TripleEx.ends e).2 = Tab.wQ 0 0 := by decide +kernel
  have hc : ∀ u e, capS (fun e => (CutTab.bq Tab.t000 e : ℝ))
      (fun e a => (CutTab.wq Tab.t000 e a : ℝ)) u e = capS (fun _ => bR) (fun _ _ => wR) u e :=
    fun u e => by simp only [capS, e2 e, (e3 e).1, (e3 e).2, bR, wR]
  rw [e1, L_eq] at h
  intro x u hu h0 h1 hx hJx
  exact h x u hu h0 h1 (fun e => by rw [hc]; exact hx e) (fun e he => by rw [hc]; exact hJx e he)
''' % D)
for c in sorted(used_cut):
    n, cl = cut[c]
    if SIDE and c == J012 and not stub:
        L.append('theorem cut_%s : CutOK (fun _ => hR) (fun _ => bR) (fun _ _ => wR) (Tab.L000 : ℝ) row\n    %s %s := by\n'
                 '  rw [← L_eq]; exact Side.cut_mmm_j012\n' % (n, fl(c[0]), jl(c[1])))
        continue
    pr = []
    for i, x in enumerate(cl):
        pr.append('sorry' if stub else 'K000_%s_j%s_c%s.cell' % re.match(r'c([hm0]{3})_j(\d+)_(\d+)$', x).groups())
    L.append('theorem cut_%s : CutOK (fun _ => hR) (fun _ => bR) (fun _ _ => wR) (Tab.L000 : ℝ) row\n    %s %s := by\n'
             '  refine cut_of (cutOK_rowT %s.tab %s.ubar sys_%s Tab.hh_sys Tab.hn_sys Tab.t000 _ C000.hA _ _\n'
             '    C000.cov_%s (by decide +kernel) ?_)\n'
             '  simp only [C000.cells_%s, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,\n'
             '    and_true]\n  exact %s\n' % (n, fl(c[0]), jl(c[1]), F_, F_, F_, n, n, pr[0] if len(pr) == 1 else '⟨%s⟩' % ', '.join(pr)))
L.append('''/-! ## Dispatch -/

theorem box_zero (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) (hJ : J.card = nfree F)
    (hz : ∃ a, F a = some false) :
    ChartOK ![hR, hR, hR] ![bR, bR, bR] (triW wR wR wR wR wR wR) (Tab.L000 : ℝ) row F J := by''')
L += HF + bz
L.append('''
theorem cut_nz (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) (hJ : J.card = nfree F)
    (hz : ∀ a, F a ≠ some false) :
    CutOK (fun _ => hR) (fun _ => bR) (fun _ _ => wR) (Tab.L000 : ℝ) row F J := by''')
L += HF + cz
a, b, c = 'Tab.t000.1', 'Tab.t000.2.1', 'Tab.t000.2.2'
L.append('''
theorem bound :
    TripleBound (sys_%(F)s.h Tab.t000.1) (sys_%(F)s.h Tab.t000.2.1) (sys_%(F)s.h Tab.t000.2.2)
      (b_%(F)s Tab.t000.1 Tab.t000.2.1) (b_%(F)s Tab.t000.1 Tab.t000.2.2)
      (b_%(F)s Tab.t000.2.1 Tab.t000.2.2)
      (w_%(F)s Tab.t000.1 Tab.t000.2.1) (w_%(F)s Tab.t000.2.1 Tab.t000.1)
      (w_%(F)s Tab.t000.1 Tab.t000.2.2) (w_%(F)s Tab.t000.2.2 Tab.t000.1)
      (w_%(F)s Tab.t000.2.1 Tab.t000.2.2) (w_%(F)s Tab.t000.2.2 Tab.t000.2.1)
      (FileTab.boundOf %(F)s.tab.ts %(F)s.upT Tab.t000)
      (rowT sys_%(F)s %(F)s.tab.fd %(F)s.tab.md Tab.t000) := by
  simp only [Tab.L000_eq, Tab.hh_sys, ← Tab.bQ_cast, ← Tab.wQ_cast]
  obtain ⟨A, B0, B1, B2, h⟩ := TripleEx.rowT_affT %(F)s.tab sys_%(F)s Tab.t000
  exact tripleBound_mix (h := hR) (b := bR) (w := wR) A B0 B1 B2 h two_h box_zero cut_nz

end D4Packing.CasePairs.T2b.Triples.%(F)s.T000
''' % D)
open(out, 'w').write('\n'.join(L))
print('box charts', D['nb'], 'cut charts', D['nc'], 'cells', D['ncell'])
