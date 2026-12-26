#!/usr/bin/env python3
"""gen_triples.py NAME IMPDIR NS OUTDIR : dispatch of one ladder box file from its 104 canonical charts.

Writes OUTDIR/T000.lean, T001, T011, T111 (theorem `charts`: TripleCharts of that triple row, all 63 (F, J) from the
canonical charts by vertex swaps, as generators/gen_dispatch.py) and OUTDIR/Tri.lean (theorem `triples`: every triple row
of the file), for every system S with S.h = ubar and the file's class sizes (hh, hn).
IMPDIR: module prefix of the charts (…Pairs.Ladder.<NAME>), NS: namespace prefix of the charts and of these modules.
"""
import os, sys
from itertools import product
here = os.path.dirname(os.path.abspath(__file__))
exec(open(here + '/generators/gen_dispatch.py').read().split("if sys.argv[1] == 'list'")[0])   # charts, plan, sw, fl, jl, ...
name, imp, ns, out = sys.argv[1:5]
os.makedirs(out, exist_ok=True)
SWAPS['t111'] = SWAPS['t000']
DN = 'D4Packing.CasePairs.Ladder.' + name
SYMF = os.path.normpath(out) + 'Sym.lean'      # the dispatch lemmas of a file whose Tab lacks them (mksym.py)
SYM = ['public import %sSym' % imp] if os.path.exists(SYMF) else []
CEIL = 'def kapQ' in open(os.path.normpath(out) + 'Tab.lean').read()      # charts under the file's cosine ceilings (T2a.CeilChart)
LP = 'MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder'
HEAD = '''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0). Generator: gen_triples.py.
-/

module

%s

/-!
# %s
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace %s

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts D4Packing.CasePairs.Ordinary
open D4Packing.CasePairs.T2a %s
'''
if CEIL: HEAD = HEAD.replace('open D4Packing.CasePairs.T2a %s', 'open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.CeilChart %s')
SYS = '''{ι : Type} [Fintype ι] (S : D4Packing.Marked.System (Fin 2) ι)
    (hh : ∀ r, S.h r = (ubar r : ℝ)) (hn : ∀ r, ncl S.cls r = (tab.n.getD r 0 : ℝ))'''


def stmt(h, t, L):
    b = lambda i, j: '(Tab.bQ %s %s : ℝ)' % (i, j)
    w = lambda i, j: '(Tab.wQ %s %s : ℝ)' % (i, j)
    p, q, r = t + '.1', t + '.2.1', t + '.2.2'
    kap = ''.join('\n      (Tab.kapQ %s %s : ℝ)' % x for x in ((p, q), (p, r), (q, r))) if CEIL else ''
    return (('    TripleCharts' + 'K' * CEIL + ' %s %s %s\n      %s %s %s\n      %s %s\n      %s %s\n      %s %s' + kap + '\n      %s (rowT S tab.fd tab.md %s)')
            % (h(p), h(q), h(r), b(p, q), b(p, r), b(q, r), w(p, q), w(q, p), w(p, r), w(r, p), w(q, r), w(r, q), L, t))


TYPES = ('t000', 't001', 't011', 't111')
for t in TYPES:
    T, L_, ts = t.upper(), 'L' + t[1:], 'Tab.' + t
    C, res = plan(t)
    canon = sorted({r[0] for r in res.values()})
    o = [HEAD % ('\n'.join(SYM + ['public import %s.%s_c%02d' % (imp, T, k) for k in canon]),
                 'The triple row `%s` of ladder file `%s`: all 63 charts from %d canonical ones' % (t, name, len(canon)),
                 '%s.%s' % (ns, T), DN)]
    o.append('theorem charts %s :\n%s := by\n  apply tripleCharts%s_of_chartOK' % (SYS, stmt(lambda x: '(ubar %s : ℝ)' % x, ts, '(Tab.%s : ℝ)' % L_), 'K' * CEIL))
    for s in SWAPS[t]:
        row = 'rowT_swap%s tab S (t := %s) rfl Tab.flow_sym_%s_%s' % (s, ts, t[1:], s)
        if CEIL:                    # the row with the ceilings folded in has the same symmetry
            v = ('.1', '.2.1', '.2.2'); K = lambda i, j: '(Tab.kapQ %s%s %s%s : ℝ)' % (ts, v[i], ts, v[j])
            fixed, a, b = ('κ01', (0, 2), (1, 2)) if s == '01' else ('κ12', (0, 1), (0, 2))
            row = 'ceilR_swap%s (%s := %s)\n    (L := (Tab.%s : ℝ)) (rfl : %s = %s)\n    (%s)' % (
                s, fixed, K(0, 1) if s == '01' else K(1, 2), L_, K(*a), K(*b), row)
        o.append('  have hR%s := %s' % (s, row))
    o.append('''  intro F J hJ
  have hF0 : F 0 = some false ∨ F 0 = some true ∨ F 0 = none := by
    cases F 0 with | none => simp | some b => cases b <;> simp
  have hF1 : F 1 = some false ∨ F 1 = some true ∨ F 1 = none := by
    cases F 1 with | none => simp | some b => cases b <;> simp
  have hF2 : F 2 = some false ∨ F 2 = some true ∨ F 2 = none := by
    cases F 2 with | none => simp | some b => cases b <;> simp
  rcases hF0 with h0 | h0 | h0 <;> rcases hF1 with h1 | h1 | h1 <;> rcases hF2 with h2 | h2 | h2''')
    i = 0
    for F in product(VAL, repeat=3):
        k = F.count('n')
        o.append('  · have hFeq : F = %s := by\n      funext a; fin_cases a <;> assumption\n    subst hFeq' % fl(F))
        o.append('    have hJeq := finset_fin3_card_%d J (hJ.trans (by decide))' % k)
        one = k in (0, 3)
        o.append('    subst hJeq' if one else '    rcases hJeq with rfl | rfl | rfl')
        for J in JS[k]:
            rep, word = res[i]; cur = (F, J); lines = []
            for s in word:
                nxt = sw(s, *cur)
                lines += ['apply chartOK_swap%s hR%s' % (s, s),
                          'rw [show swap%sF %s = %s by' % (s, fl(cur[0]), fl(nxt[0])), '    funext a; fin_cases a <;> rfl,',
                          '  show swap%sJ %s = %s by decide]' % (s, jl(cur[1]), jl(nxt[1]))]
                cur = nxt
            assert cur == C[rep]
            lines.append('exact %s.%s_c%02d.c%02d S hh hn' % (ns, T, rep, rep))
            pad = '    ' if one else '      '
            o += [(('    ' if one else '    · ') if n == 0 else pad) + l for n, l in enumerate(lines)]
            i += 1
    assert i == 63
    o.append('\nend %s.%s\n' % (ns, T))
    open('%s/%s.lean' % (out, T), 'w').write('\n'.join(o))

pre = imp.rsplit('.', 1)[0] + '.' + os.path.basename(os.path.normpath(out))
o = [HEAD % ('\n'.join('public import %s.%s' % (pre, t.upper()) for t in TYPES),
             'The triple rows of ladder file `%s`' % name, ns + '.Tri', DN)]
o.append('/-- The bound of a triple row. -/\ndef L (t : Fin 2 × Fin 2 × Fin 2) : ℚ := (((tab.ts.zip upT).lookup t).getD 0 : ℤ)\n')
o.append('/-- **Every triple row of the file is bounded ' + ('under its cosine ceilings `Tab.kapQ`' if CEIL else 'on the linear cap') + '**,\nfor every system with the file\'s mark bounds '
         'and class sizes. -/\ntheorem triples %s :\n    ∀ t ∈ tab.md.ts,\n%s := by' % (SYS, stmt(lambda x: '(S.h %s)' % x, 't', '(L t : ℝ)')))
o.append('  intro t ht\n  have hm : t = Tab.t000 ∨ t = Tab.t001 ∨ t = Tab.t011 ∨ t = Tab.t111 := by\n'
         '    change t ∈ [((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)), (0, 0, 1), (0, 1, 1), (1, 1, 1)] at ht\n'
         '    simpa [Tab.t000, Tab.t001, Tab.t011, Tab.t111] using ht\n  simp only [hh]\n  rcases hm with rfl | rfl | rfl | rfl')
for t in TYPES:
    o.append('  · rw [show L Tab.%s = Tab.L%s by decide +kernel]\n    exact %s.%s.charts S hh hn' % (t, t[1:], ns, t.upper()))
o.append('\nend %s.Tri\n' % ns)
open('%s/Tri.lean' % out, 'w').write('\n'.join(o))
print('wrote', out)
