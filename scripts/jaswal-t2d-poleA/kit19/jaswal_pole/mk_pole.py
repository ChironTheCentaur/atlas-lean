"""Build T2a/W19/FExPole.lean (pole-aware copies, new names) from engine B's W19.FExBridge.lean + W19.FExCut.lean.
Every copied block is B's text with: matches -> matchesP, chartFExOK hOK -> chartFExOKP, hU_pos -> pole conjunct."""
import re, sys
B = open('W19.FExBridge.lean').read().split('\n')
C = open('W19.FExCut.lean').read().split('\n')
def decl_starts(lines):
    return [i for i, l in enumerate(lines) if re.match(r'^(private )?(theorem|def|abbrev|structure|noncomputable def|/--|end )', l)]
def block(lines, head):
    """text from the doc comment before `head` up to the next top-level declaration/docstring."""
    i = next(k for k, l in enumerate(lines) if l.startswith(head))
    j = i
    while j > 0 and (lines[j-1].startswith('/--') or (lines[j-1].strip() and not lines[j-1].startswith(('theorem','def','private','end','@[')) and lines[j-1] != '' and any(lines[q].startswith('/--') for q in range(max(0,j-6), j)))):
        j -= 1
    k = i + 1
    while k < len(lines) and not re.match(r'^(private )?(theorem|def |abbrev|structure|noncomputable def|/--|end |/-!)', lines[k]):
        k += 1
    return '\n'.join(lines[i:k]).rstrip() + '\n'
out = []
# matchesP
m = block(B, 'def FastTab.matches ')
assert m.count('decide (0 < FT.ubar r)') == 1
m = m.replace('def FastTab.matches ', 'def FastTab.matchesP ').replace('decide (0 < FT.ubar r)', 'decide (0 ≤ FT.ubar r)')
out.append('/-- `FastTab.matches` with `0 ≤ ubar r` in place of `0 < ubar r`: a class may have `ubar r = 0`\n(a pole class). -/\n' + m)
out.append('''/-- `chartFExOK` and: every vertex of a class with `ubar = 0` is fixed at `0` (`F a = some false`).
There the weight is `1 − 0/0 = 1`, which only the `some false` branch of the pieces reproduces. -/
def chartFExOKP {c : ℕ} (P : List ℕ) (FT : FastTab c) (t : Fin c × Fin c × Fin c) (L : ℚ)
    (F : Fin 3 → Option Bool) (J : Finset (Fin 3)) : Bool :=
  let vt : Fin 3 → Fin c := ![t.1, t.2.1, t.2.2]
  chartFExOK P FT t L F J && (List.finRange 3).all fun a => FT.ubar (vt a) != 0 || F a == some false

theorem chartFExOK_of_P {c : ℕ} {P : List ℕ} {FT : FastTab c} {t : Fin c × Fin c × Fin c} {L : ℚ}
    {F : Fin 3 → Option Bool} {J : Finset (Fin 3)} (h : chartFExOKP P FT t L F J = true) :
    chartFExOK P FT t L F J = true := by
  simp only [chartFExOKP, Bool.and_eq_true] at h; exact h.1
''')
names = ['private theorem ev_FEx_smul ', 'private theorem ev_FEx_mul ', 'private theorem ev_FEx_add ',
         'private theorem ev_FEx_c_nil ', 'private theorem ev_FEx_v ', 'private theorem ev_chartUFEx ', 'private theorem ev_chartXFEx ', 'private theorem ev_qpoly_from_eq ',
         'theorem ev_chartFEx ', 'theorem ev_piecesUX ', 'theorem chartOK_of_FEx ', 'theorem ev_chartFExPieces ',
         'theorem chartOK_of_FEx_pieces ']
ren = {'ev_FEx_smul': 'ev_FEx_smulP', 'ev_FEx_mul': 'ev_FEx_mulP', 'ev_FEx_add': 'ev_FEx_addP',
       'ev_FEx_c_nil': 'ev_FEx_c_nilP', 'ev_FEx_v': 'ev_FEx_vP', 'ev_chartUFEx': 'ev_chartUFExP', 'ev_chartXFEx': 'ev_chartXFExP', 'ev_qpoly_from_eq': 'ev_qpoly_from_eqP',
       'ev_chartFEx': 'ev_chartFExP', 'ev_piecesUX': 'ev_piecesUXP', 'chartOK_of_FEx': 'chartOK_of_FExP',
       'ev_chartFExPieces': 'ev_chartFExPiecesP', 'chartOK_of_FEx_pieces': 'chartOK_of_FEx_piecesP'}
spos_outer = """    have hSpos : (S.h (vt j0)) ≠ 0 := by
      rw [hh, ← hU_eq]; exact_mod_cast (hU_pos (vt j0)).ne'
"""
def spos(ind):
    p = ' ' * ind
    return (p + "have hSpos : (S.h (vt j0)) ≠ 0 := by\n" + p + "  have hp := hPole j0\n" + p + "  rw [hFi] at hp\n"
            + p + "  rw [hh, ← hU_eq]; exact_mod_cast (by simpa using hp)\n")
def fix(b, kind):
    b = b.replace('FT.matches T ubar bQ wQ', 'FT.matchesP T ubar bQ wQ').replace('[FastTab.matches,', '[FastTab.matchesP,')
    b = b.replace('chartFExOK P FT t L F J = true', 'chartFExOKP P FT t L F J = true')
    b = b.replace('  have hU_pos : ∀ r : Fin c, 0 < FT.ubar r := fun r => (hubarEq r).2\n', '')
    if 'simp only [chartFExOK, Bool.and_eq_true' in b:
        b = b.replace('  simp only [chartFExOK, Bool.and_eq_true',
                      '  simp only [chartFExOKP, Bool.and_eq_true] at hOK\n  obtain ⟨hOK, hPole⟩ := hOK\n  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hPole\n  simp only [chartFExOK, Bool.and_eq_true', 1)
    if spos_outer in b:
        b = b.replace(spos_outer, '')
        b = b.replace("    cases hFi : F j0 with\n    | none =>\n", "    cases hFi : F j0 with\n    | none =>\n" + (spos(6) if kind == 'chart' else ''), 1)
        for a in ["      · have hom0 : om S 0 (vt j0) ((chartU hA F j0).ev z) = 0 := by",
                  "      · have hom0 : om S 0 (vt j0) ((UQ j0).ev z) = 0 := by"]:
            if a in b:
                b = b.replace(a, "      · " + spos(8).lstrip() + "        have hom0" + a.split("have hom0", 1)[1])
    for k in sorted(ren, key=len, reverse=True):
        b = re.sub(r'\b%s\b' % k, ren[k], b)
    return b
for nm in names:
    blk = block(B, nm)
    out.append(fix(blk, 'chart' if 'ev_chartFEx ' in nm else 'ux'))
for nm in ['theorem ev_sum_cutPieces ', 'theorem cellOK_of_cutPieces ', 'theorem cellOK_of_cutPieces_groups ']:
    blk = block(C, nm)
    blk = fix(blk, 'cut').replace('chartFExOK P FT t L F ∅ = true', 'chartFExOKP P FT t L F ∅ = true')
    for k in ['ev_sum_cutPieces', 'cellOK_of_cutPieces_groups', 'cellOK_of_cutPieces']:
        blk = re.sub(r'\b%s\b' % k, k + 'P', blk)
    out.append(blk)
hdr = '''/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FExCut

/-!
# FastFEx at pole classes (`ubar = 0`): add-on to engine B

Engine B's `FastTab.matches` demands `0 < ubar r` for every class. This module adds, under new
names and without changing any engine-B file, the same results for files with a class of mark
bound `ubar r = 0`:

* `FastTab.matchesP`: `matches` with `0 ≤ ubar r`.
* `chartFExOKP`: `chartFExOK` and every vertex of a `ubar = 0` class fixed at `0` (`F a = some
  false`): at such a vertex the weight `om 0 = 1 − 0/0 = 1`, which only the `some false` branch
  of `chartFExPieces` / `piecesUX` reproduces.
* `ev_chartFExP`, `ev_piecesUXP`, `chartOK_of_FExP`, `ev_chartFExPiecesP`,
  `chartOK_of_FEx_piecesP` (box charts) and `ev_sum_cutPiecesP`, `cellOK_of_cutPiecesP`,
  `cellOK_of_cutPieces_groupsP` (cut cells): engine B's proofs, with `ubar ≠ 0` taken from the
  pole conjunct in the `none` / `some true` branches only. The pieces (`chartFExPieces`,
  `piecesUX`, `cutPieces`) and all certificate checks are engine B's own definitions.

Generated by `scripts/jaswal_pole/mk_pole.py` from engine B's text.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2a.W19.FExBridge

open Finset PackedBernstein PackedBernstein.Hom
open D4Packing.Marked D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.W19.FastFEx
open D4Packing.CasePairs.T2a.W19.FastFExPieces
open D4Packing.CasePairs.T2a.W19.FExCut
open scoped Classical

'''
open('FExPole.lean', 'w').write(hdr + '\n'.join(out) + '\nend D4Packing.CasePairs.T2a.W19.FExBridge\n')
print('ok', sum(len(o.split('\n')) for o in out))
