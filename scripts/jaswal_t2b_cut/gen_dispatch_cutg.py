#!/usr/bin/env python3
"""Cut route for a triple type of any classes (T2a.CutMixGen): cells to prove, box charts to reuse, dispatch theorem.

usage: gen_dispatch_cutg.py FILE TYPE CERTS plan|cells|emit [--cutbox F_J,..] [--side] [--stub]
  plan   print the canonical box charts (numbered as in jaswal_t2b/gen_dispatch.py) and the cut charts
  cells  write Cut/FILE/C<TYPE>.lean (gen_cells.py on the cut charts)
  emit   write Triples/FILE/T<TYPE>.lean: `bound`, with the statement of gen_dispatch.py
  --cutbox  charts without the cut (e.g. hhm_j1) that are false on the mark box (scan.py): they are cut too
  --side    the cut chart mmm_j012 (all marks free, all sides tight) is Cut/FILE/Side.lean, not cells
  --stub    every chart and cell is a sorry (to test the dispatch first); written to stdout path OUT=...

A chart (F, J) of the cut domain (3 in J: the marks add up to 1) is: empty when its marks at the caps already pass 1, or
when 3 in J and its largest marks stay below 1; a cut chart when 3 in J or it is listed in --cutbox; else a box chart."""
import sys, os, re, json, hashlib, subprocess
from itertools import product, combinations
from fractions import Fraction as Q
GEN = os.path.dirname(os.path.abspath(__file__))
A = sys.argv[1:]; stub, side = '--stub' in A, '--side' in A; A = [x for x in A if x not in ('--stub', '--side')]
cutbox = []
if '--cutbox' in A: i = A.index('--cutbox'); cutbox = [x for x in A[i + 1].split(',') if x]; del A[i:i + 2]
F_, T_, CERTS, what = A
ATL = os.environ.get('ATLAS', '/home/user/atlas-lean')
PK = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs'; ROOT = '%s/%s/T2b/' % (ATL, PK.replace('.', '/'))
rel = {l.split()[0]: l.split()[1] for l in open(GEN + '/../jaswal_t2b/files.tsv') if l.strip()}[F_]
raw = open(CERTS + '/' + rel, 'rb').read(); SHA = hashlib.sha256(raw).hexdigest(); cert = json.loads(raw)
t = tuple(map(int, T_)); hA = [Q(cert['h'][r], 10**6) for r in t]
SW = (['01'] if t[0] == t[1] else []) + (['12'] if t[1] == t[2] else [])
LEAN = {'0': 'some false', 'h': 'some true', 'm': 'none'}
fl = lambda F: '![%s]' % ', '.join(LEAN[f] for f in F)
jl = lambda J: '{%s}' % ', '.join(map(str, J)) if J else '∅'
nm = lambda c: '%s_j%s' % (''.join(c[0]), ''.join(map(str, c[1])) or 'n')


def swF(s, F): return (F[1], F[0], F[2]) if s == '01' else (F[0], F[2], F[1])
def swJ(s, J):
    E = [0, 2, 1, 3] if s == '01' else [1, 0, 2, 3]
    return tuple(sorted(E[e] for e in J))


def words(c):
    seen, fr = {c: []}, [c]
    while fr:
        nf = []
        for u in fr:
            for s in SW:
                v = (swF(s, u[0]), swJ(s, u[1]))
                if v not in seen: seen[v] = seen[u] + [s]; nf.append(v)
        fr = nf
    return seen


box = [(F, J) for F in product('0hm', repeat=3) for J in combinations(range(3), F.count('m'))]
bidx = {c: i for i, c in enumerate(box)}
# charts in the order of their box numbers, then the charts with the cut
allc = [(F, J) for F in product('0hm', repeat=3) for J in combinations(range(4), F.count('m'))]
order = {c: (0, bidx[c]) if c in bidx else (1, i) for i, c in enumerate(allc)}
rep = {c: min(words(c), key=order.get) for c in allc}
CB = {rep[c] for c in allc if nm(c) in cutbox}
assert len(cutbox) == len([1 for c in allc if nm(c) in cutbox]), 'unknown chart in --cutbox'


def kind(c):
    F, J = c
    lo = sum(hA[a] for a in range(3) if F[a] == 'h'); hi = sum(hA[a] for a in range(3) if F[a] != '0')
    if lo > 1: return 'gt'
    if 3 in J: return 'lt' if hi < 1 else 'cut'
    return 'cut' if rep[c] in CB else 'box'


for c in allc: assert kind(c) == kind(rep[c])
boxes = sorted({bidx[rep[c]] for c in allc if kind(c) == 'box'})
cuts = sorted({rep[c] for c in allc if kind(c) == 'cut'}, key=order.get)
SIDE = (('m',) * 3, (0, 1, 2)); assert side == (SIDE in cuts), 'mmm_j012: pass --side exactly when it is a cut chart'
if side: cuts.remove(SIDE)
if what == 'plan':
    print('mark box', *hA, 'swaps', SW); print('box charts', len(boxes), ' '.join('c%02d' % i for i in boxes))
    print('cut charts', len(cuts), ' '.join(map(nm, cuts)), '| empty', sum(kind(c) in ('gt', 'lt') for c in allc), 'of', len(allc)); sys.exit()
CF = ROOT + 'Cut/%s/C%s.lean' % (F_, T_)
if what == 'cells':
    r = subprocess.run([sys.executable, '-I', GEN + '/gen_cells.py', *map(str, hA), 'D4Packing.CasePairs.T2b.Cut.%s.C%s' % (F_, T_), CF,
                        '--only', ','.join('c' + nm(c) for c in cuts)], capture_output=True, text=True)
    print(r.stdout, r.stderr); sys.exit(r.returncode)
assert what == 'emit'
cells = {m[0]: [x.strip() for x in m[1].split(',') if x.strip()] for m in
         re.findall(r'^def cells_c(\w+) : List Cell := \[(.*?)\]', open(CF).read(), re.M | re.S)}
assert set(cells) == {nm(c) for c in cuts}, 'cells file does not match the plan: rerun `cells`'
D = dict(F=F_, T=T_, dep=rel, sha=SHA, nb=len(boxes), nc=len(cuts), ncell=sum(map(len, cells.values())))
imp = ['%s.T2a.CutMixGen' % PK, '%s.T2b.Cut.%s.C%s' % (PK, F_, T_), '%s.T2b.Cut.%s.CutTab' % (PK, F_)]
if side and not stub: imp += ['%s.T2b.Cut.%s.Side' % (PK, F_)]
if not stub:
    imp += ['%s.T2b.Triples.%s.T%s_c%02d' % (PK, F_, T_, i) for i in boxes]
    imp += ['%s.T2b.Cut.%s.K%s_%s' % (PK, F_, T_, re.sub(r'_(\d+)$', r'_c\1', x[1:])) for c in cuts for x in cells[nm(c)]]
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
# Dispatch theorem `bound` for the triple `t%(T)s` of `%(F)s`, with the cut

The mark box of this triple goes over `u0 + u1 + u2 = 1`, and there the row is false. On the cut
domain `u0 + u1 + u2 ≤ 1` its charts are, up to symmetry, %(nb)d box charts and %(nc)d charts proved
by %(ncell)d cells; the others are empty. Generated by `gen_dispatch_cutg.py`.

Deposit file: `%(dep)s`
sha256: `%(sha)s`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b.Triples.%(F)s.T%(T)s

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.CutMix
open D4Packing.CasePairs.T2b D4Packing.CasePairs.T2b.Triples.%(F)s
open D4Packing.CasePairs.T2b.Cut.%(F)s

/-- The row. -/
noncomputable def row : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  rowT sys_%(F)s %(F)s.tab.fd %(F)s.tab.md Tab.t%(T)s

/-- One chart of the cut domain of this triple. -/
def OK (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) : Prop :=
  CutOK (fun a => (C%(T)s.hA a : ℝ)) (fun e => (CutTab.bq Tab.t%(T)s e : ℝ))
    (fun e a => (CutTab.wq Tab.t%(T)s e a : ℝ)) (Tab.L%(T)s : ℝ) row F J

theorem L_eq : CutTab.L Tab.t%(T)s = Tab.L%(T)s := by decide +kernel

theorem hA0 : C%(T)s.hA 0 = %(F)s.ubar Tab.t%(T)s.1 := by decide +kernel
theorem hA1 : C%(T)s.hA 1 = %(F)s.ubar Tab.t%(T)s.2.1 := by decide +kernel
theorem hA2 : C%(T)s.hA 2 = %(F)s.ubar Tab.t%(T)s.2.2 := by decide +kernel
''' % D]
ends = {'01': ('hh01', 'cutOK_swap01_gen', ['C%s.hA 0 = C%s.hA 1' % (T_, T_), 'q 1 = q 2', 'w 0 0 = w 0 1', 'w 1 0 = w 2 1', 'w 1 2 = w 2 2'],
               '∀ X Y Z A B D : ℝ, row X Z Y B A D = row X Y Z A B D'),
        '12': ('hh12', 'cutOK_swap12_gen', ['C%s.hA 1 = C%s.hA 2' % (T_, T_), 'q 0 = q 1', 'w 0 0 = w 1 0', 'w 0 1 = w 1 2', 'w 2 1 = w 2 2'],
               '∀ X Y Z A B D : ℝ, row Y X Z A D B = row X Y Z A B D')}
for s in SW:
    _, lem, eqs, st = ends[s]
    eqs = [re.sub(r'\bq (\d)', r'CutTab.bq Tab.t%s \1' % T_, re.sub(r'\bw (\d) (\d)', r'CutTab.wq Tab.t%s \1 \2' % T_, e)) for e in eqs]
    L.append('theorem hR%s : %s :=\n  rowT_swap%s %s.tab sys_%s (t := Tab.t%s) rfl Tab.flow_sym_%s_%s\n' % (s, st, s, F_, F_, T_, T_, s))
    L.append('theorem sw%s {F : Fin 3 → Option Bool} {J : Finset (Fin 4)} (h : OK (swap%sF F) (swap%sJ4 J)) :\n    OK F J :=\n  %s\n%s\n    hR%s h\n' % (
        s, s, s, lem, '\n'.join('    (congrArg (Rat.cast (K := ℝ)) (show %s by decide +kernel))' % e for e in eqs), s))
L.append('''/-- A box chart, on the cut domain. -/
theorem box_of {F : Fin 3 → Option Bool} {J : Finset (Fin 4)} {J' : Finset (Fin 3)}
    (hJ : ∀ e ∈ J', e.castSucc ∈ J)
    (h : ChartOK
      ![(%(F)s.ubar Tab.t%(T)s.1 : ℝ), (%(F)s.ubar Tab.t%(T)s.2.1 : ℝ), (%(F)s.ubar Tab.t%(T)s.2.2 : ℝ)]
      ![(Tab.bQ Tab.t%(T)s.1 Tab.t%(T)s.2.1 : ℝ), (Tab.bQ Tab.t%(T)s.1 Tab.t%(T)s.2.2 : ℝ),
        (Tab.bQ Tab.t%(T)s.2.1 Tab.t%(T)s.2.2 : ℝ)]
      (triW (Tab.wQ Tab.t%(T)s.1 Tab.t%(T)s.2.1 : ℝ) (Tab.wQ Tab.t%(T)s.2.1 Tab.t%(T)s.1 : ℝ)
        (Tab.wQ Tab.t%(T)s.1 Tab.t%(T)s.2.2 : ℝ) (Tab.wQ Tab.t%(T)s.2.2 Tab.t%(T)s.1 : ℝ)
        (Tab.wQ Tab.t%(T)s.2.1 Tab.t%(T)s.2.2 : ℝ) (Tab.wQ Tab.t%(T)s.2.2 Tab.t%(T)s.2.1 : ℝ))
      (Tab.L%(T)s : ℝ) row F J') : OK F J := by
  refine cutOK_of_box hJ ?_
  have e1 : (fun a => (C%(T)s.hA a : ℝ)) = ![(%(F)s.ubar Tab.t%(T)s.1 : ℝ),
      (%(F)s.ubar Tab.t%(T)s.2.1 : ℝ), (%(F)s.ubar Tab.t%(T)s.2.2 : ℝ)] := by
    funext a; fin_cases a
    · exact congrArg _ hA0
    · exact congrArg _ hA1
    · exact congrArg _ hA2
  have e2 : (fun e => (CutTab.bq Tab.t%(T)s e : ℝ)) = ![(Tab.bQ Tab.t%(T)s.1 Tab.t%(T)s.2.1 : ℝ),
      (Tab.bQ Tab.t%(T)s.1 Tab.t%(T)s.2.2 : ℝ), (Tab.bQ Tab.t%(T)s.2.1 Tab.t%(T)s.2.2 : ℝ)] := by
    funext e; fin_cases e <;> rfl
  rw [e1, e2]
  exact h

/-! ## The charts used -/
''' % D)
for i in boxes:
    F, J = box[i]
    L.append('theorem box_c%02d : OK %s %s := %s\n' % (i, fl(F), jl(J), 'by sorry' if stub else 'box_of (by decide) T%s_c%02d.c%02d' % (T_, i, i)))
for c in cuts:
    n = 'c' + nm(c); cl = cells[nm(c)]
    pr = ['sorry' if stub else 'K%s_%s.cell' % (T_, re.sub(r'_(\d+)$', r'_c\1', x[1:])) for x in cl]
    L.append('theorem cut_%s : OK\n    %s %s := by\n  unfold OK; rw [← L_eq]\n'
             '  refine cutOK_rowT %s.tab %s.ubar sys_%s Tab.hh_sys Tab.hn_sys Tab.t%s _ C%s.hA _ _\n'
             '    C%s.cov_%s (by decide +kernel) ?_\n'
             '  simp only [C%s.cells_%s, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,\n'
             '    and_true]\n  exact %s\n' % (n, fl(c[0]), jl(c[1]), F_, F_, F_, T_, T_, T_, n, T_, n, pr[0] if len(pr) == 1 else '⟨%s⟩' % ', '.join(pr)))
if side:
    L.append('theorem cut_cmmm_j012 : OK ![none, none, none] {0, 1, 2} := by\n  unfold OK; rw [← L_eq]\n  exact %s\n' % (
        'sorry' if stub else 'Side.cut_mmm_j012 (by decide +kernel) (by decide +kernel) (by decide +kernel)'))
L.append('/-! ## Dispatch -/\n\ntheorem all (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) (hJ : J.card = nfree F) : OK F J := by')
L += ['  have hF%d : F %d = some false ∨ F %d = some true ∨ F %d = none := by\n'
      '    cases F %d with | none => simp | some b => cases b <;> simp' % ((i,) * 5) for i in range(3)]
L.append('  rcases hF0 with h0 | h0 | h0 <;> rcases hF1 with h1 | h1 | h1 <;> rcases hF2 with h2 | h2 | h2')


def leaf(c):
    k = kind(c)
    if k == 'gt': return ['exact cutOK_sum_gt (by decide +kernel)']
    if k == 'lt': return ['exact cutOK_sum_lt (by decide) (by decide +kernel)']
    out, cur, r = [], c, rep[c]
    for s in words(c)[r]:
        nx = (swF(s, cur[0]), swJ(s, cur[1]))
        out += ['apply sw%s' % s, 'rw [show swap%sF %s = %s by' % (s, fl(cur[0]), fl(nx[0])), '      funext a; fin_cases a <;> rfl,',
                '    show swap%sJ4 %s = %s by decide]' % (s, jl(cur[1]), jl(nx[1]))]
        cur = nx
    assert cur == r
    return out + ['exact %s' % ('box_c%02d' % bidx[r] if k == 'box' else 'cut_c' + nm(r))]


for F in product('0hm', repeat=3):
    k = F.count('m'); js = list(combinations(range(4), k))
    L.append('  · have hFeq : F = %s := by\n      funext a; fin_cases a <;> assumption\n    subst hFeq' % fl(F))
    L.append('    have hJeq := %s (hJ.trans (by decide))' % ('finset_fin4_card_%d J' % k if k else 'Finset.card_eq_zero.1'))
    L.append('    subst hJeq' if len(js) == 1 else '    rcases hJeq with ' + ' | '.join(['rfl'] * len(js)))
    for J in js:
        ls = leaf((F, J))
        L += ['    ' + l for l in ls] if len(js) == 1 else ['    · ' + ls[0]] + ['      ' + l for l in ls[1:]]
L.append('''
theorem bound :
    TripleBound (sys_%(F)s.h Tab.t%(T)s.1) (sys_%(F)s.h Tab.t%(T)s.2.1) (sys_%(F)s.h Tab.t%(T)s.2.2)
      (b_%(F)s Tab.t%(T)s.1 Tab.t%(T)s.2.1) (b_%(F)s Tab.t%(T)s.1 Tab.t%(T)s.2.2)
      (b_%(F)s Tab.t%(T)s.2.1 Tab.t%(T)s.2.2)
      (w_%(F)s Tab.t%(T)s.1 Tab.t%(T)s.2.1) (w_%(F)s Tab.t%(T)s.2.1 Tab.t%(T)s.1)
      (w_%(F)s Tab.t%(T)s.1 Tab.t%(T)s.2.2) (w_%(F)s Tab.t%(T)s.2.2 Tab.t%(T)s.1)
      (w_%(F)s Tab.t%(T)s.2.1 Tab.t%(T)s.2.2) (w_%(F)s Tab.t%(T)s.2.2 Tab.t%(T)s.2.1)
      (FileTab.boundOf %(F)s.tab.ts %(F)s.upT Tab.t%(T)s)
      (rowT sys_%(F)s %(F)s.tab.fd %(F)s.tab.md Tab.t%(T)s) := by
  simp only [Tab.L%(T)s_eq, Tab.hh_sys, ← Tab.bQ_cast, ← Tab.wQ_cast]
  have h := tripleBound_cutQ %(F)s.tab sys_%(F)s Tab.t%(T)s (Tab.L%(T)s : ℝ) C%(T)s.hA
    (CutTab.bq Tab.t%(T)s) (CutTab.wq Tab.t%(T)s) all
  rw [hA0, hA1, hA2] at h
  exact h

end D4Packing.CasePairs.T2b.Triples.%(F)s.T%(T)s
''' % D)
out = os.environ.get('OUT') or ROOT + 'Triples/%s/T%s.lean' % (F_, T_)
open(out, 'w').write('\n'.join(L)); print('box charts', D['nb'], 'cut charts', D['nc'], 'cells', D['ncell'], '->', out)
