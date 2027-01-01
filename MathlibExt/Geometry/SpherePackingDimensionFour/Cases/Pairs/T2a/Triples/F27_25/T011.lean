/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011_M7

/-!
# Dispatch theorem `bound` for `F27_25` triple `t011`

Closes all 63 `(F, J)` charts from 36 canonical charts via vertex-swap symmetry.

Deposit file: `pairs/27-25/two_class.json`
sha256: `2df8db8f019630815624c795c2e211426fdd23206844458d2ba7ef3f8c0a1a88`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2a.Triples.F27_25.T011

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a
open D4Packing.CasePairs.T2a.Triples.F27_25

theorem bound :
    TripleBound (sys2725.h Tab.t011.1) (sys2725.h Tab.t011.2.1) (sys2725.h Tab.t011.2.2)
      (b27_25 Tab.t011.1 Tab.t011.2.1) (b27_25 Tab.t011.1 Tab.t011.2.2)
      (b27_25 Tab.t011.2.1 Tab.t011.2.2)
      (w27_25 Tab.t011.1 Tab.t011.2.1) (w27_25 Tab.t011.2.1 Tab.t011.1)
      (w27_25 Tab.t011.1 Tab.t011.2.2) (w27_25 Tab.t011.2.2 Tab.t011.1)
      (w27_25 Tab.t011.2.1 Tab.t011.2.2) (w27_25 Tab.t011.2.2 Tab.t011.2.1)
      (FileTab.boundOf F27_25.tab.ts F27_25.upT Tab.t011)
      (rowT sys2725 F27_25.tab.fd F27_25.tab.md Tab.t011) := by
  simp only [Tab.L011_eq, Tab.hh_sys, ← Tab.bQ_cast, ← Tab.wQ_cast]
  apply tripleBound_rowT F27_25.tab sys2725 Tab.t011
  apply tripleCharts_of_chartOK
  have hR12 := rowT_swap12 F27_25.tab sys2725 (t := Tab.t011) rfl Tab.flow_sym_011_12
  intro F J hJ
  have hF0 : F 0 = some false ∨ F 0 = some true ∨ F 0 = none := by
    cases F 0 with | none => simp | some b => cases b <;> simp
  have hF1 : F 1 = some false ∨ F 1 = some true ∨ F 1 = none := by
    cases F 1 with | none => simp | some b => cases b <;> simp
  have hF2 : F 2 = some false ∨ F 2 = some true ∨ F 2 = none := by
    cases F 2 with | none => simp | some b => cases b <;> simp
  rcases hF0 with h0 | h0 | h0 <;> rcases hF1 with h1 | h1 | h1 <;> rcases hF2 with h2 | h2 | h2
  · have hFeq : F = ![some false, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T011_M0.c00
  · have hFeq : F = ![some false, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T011_M1.c01
  · have hFeq : F = ![some false, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M2.c02
    · exact T011_M2.c03
    · exact T011_M2.c04
  · have hFeq : F = ![some false, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    apply chartOK_swap12 hR12
    rw [show swap12F ![some false, some true, some false] = ![some false, some false, some true] by
          funext a; fin_cases a <;> rfl,
        show swap12J {} = {} by decide]
    exact T011_M1.c01
  · have hFeq : F = ![some false, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T011_M2.c05
  · have hFeq : F = ![some false, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M2.c06
    · exact T011_M3.c07
    · exact T011_M3.c08
  · have hFeq : F = ![some false, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T011_M2.c03
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T011_M2.c02
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      exact T011_M2.c04
  · have hFeq : F = ![some false, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T011_M3.c07
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T011_M2.c06
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      exact T011_M3.c08
  · have hFeq : F = ![some false, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M3.c09
    · exact T011_M3.c10
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T011_M3.c10
  · have hFeq : F = ![some true, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T011_M3.c11
  · have hFeq : F = ![some true, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T011_M3.c12
  · have hFeq : F = ![some true, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M4.c13
    · exact T011_M4.c14
    · exact T011_M4.c15
  · have hFeq : F = ![some true, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    apply chartOK_swap12 hR12
    rw [show swap12F ![some true, some true, some false] = ![some true, some false, some true] by
          funext a; fin_cases a <;> rfl,
        show swap12J {} = {} by decide]
    exact T011_M3.c12
  · have hFeq : F = ![some true, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T011_M4.c16
  · have hFeq : F = ![some true, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M4.c17
    · exact T011_M4.c18
    · exact T011_M5.c19
  · have hFeq : F = ![some true, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T011_M4.c14
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T011_M4.c13
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      exact T011_M4.c15
  · have hFeq : F = ![some true, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T011_M4.c18
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T011_M4.c17
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      exact T011_M5.c19
  · have hFeq : F = ![some true, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M5.c20
    · exact T011_M5.c21
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T011_M5.c21
  · have hFeq : F = ![none, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M5.c22
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, some false, some false] = ![none, some false, some false] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T011_M5.c22
    · exact T011_M5.c23
  · have hFeq : F = ![none, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M5.c24
    · exact T011_M6.c25
    · exact T011_M6.c26
  · have hFeq : F = ![none, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M6.c27
    · exact T011_M6.c28
    · exact T011_M6.c29
  · have hFeq : F = ![none, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, some true, some false] = ![none, some false, some true] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T011_M6.c25
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, some true, some false] = ![none, some false, some true] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T011_M5.c24
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, some true, some false] = ![none, some false, some true] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      exact T011_M6.c26
  · have hFeq : F = ![none, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M6.c30
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, some true, some true] = ![none, some true, some true] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T011_M6.c30
    · exact T011_M7.c31
  · have hFeq : F = ![none, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T011_M7.c32
    · exact T011_M7.c33
    · exact T011_M7.c34
  · have hFeq : F = ![none, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some false] = ![none, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 1} = {0, 1} by decide]
      exact T011_M6.c27
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some false] = ![none, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 2} = {1, 2} by decide]
      exact T011_M6.c29
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some false] = ![none, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T011_M6.c28
  · have hFeq : F = ![none, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some true] = ![none, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 1} = {0, 1} by decide]
      exact T011_M7.c32
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some true] = ![none, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 2} = {1, 2} by decide]
      exact T011_M7.c34
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some true] = ![none, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T011_M7.c33
  · have hFeq : F = ![none, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_3 J (hJ.trans (by decide))
    subst hJeq
    exact T011_M7.c35

end D4Packing.CasePairs.T2a.Triples.F27_25.T011
