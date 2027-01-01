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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_M0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_M1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_M2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_M3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C02
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C03
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C05
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C06
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C07
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C08
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C09
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000_C15

/-!
# Dispatch theorem `bound` for `F27_25` triple `t000`

Closes all 63 `(F, J)` charts from 16 canonical charts via vertex-swap symmetry.

Deposit file: `pairs/27-25/two_class.json`
sha256: `2df8db8f019630815624c795c2e211426fdd23206844458d2ba7ef3f8c0a1a88`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2a.Triples.F27_25.T000

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a
open D4Packing.CasePairs.T2a.Triples.F27_25

theorem bound :
    TripleBound (sys2725.h Tab.t000.1) (sys2725.h Tab.t000.2.1) (sys2725.h Tab.t000.2.2)
      (b27_25 Tab.t000.1 Tab.t000.2.1) (b27_25 Tab.t000.1 Tab.t000.2.2)
      (b27_25 Tab.t000.2.1 Tab.t000.2.2)
      (w27_25 Tab.t000.1 Tab.t000.2.1) (w27_25 Tab.t000.2.1 Tab.t000.1)
      (w27_25 Tab.t000.1 Tab.t000.2.2) (w27_25 Tab.t000.2.2 Tab.t000.1)
      (w27_25 Tab.t000.2.1 Tab.t000.2.2) (w27_25 Tab.t000.2.2 Tab.t000.2.1)
      (FileTab.boundOf F27_25.tab.ts F27_25.upT Tab.t000)
      (rowT sys2725 F27_25.tab.fd F27_25.tab.md Tab.t000) := by
  simp only [Tab.L000_eq, Tab.hh_sys, ← Tab.bQ_cast, ← Tab.wQ_cast]
  apply tripleBound_rowT F27_25.tab sys2725 Tab.t000
  apply tripleCharts_of_chartOK
  have hR01 := rowT_swap01 F27_25.tab sys2725 (t := Tab.t000) rfl Tab.flow_sym_000_01
  have hR12 := rowT_swap12 F27_25.tab sys2725 (t := Tab.t000) rfl Tab.flow_sym_000_01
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
    exact T000_M0.c00
  · have hFeq : F = ![some false, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T000_M1.c01
  · have hFeq : F = ![some false, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T000_C02.c02
    · exact T000_C03.c03
    · apply chartOK_swap01 hR01
      rw [show swap01F ![some false, some false, none] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C03.c03
  · have hFeq : F = ![some false, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    apply chartOK_swap12 hR12
    rw [show swap12F ![some false, some true, some false] = ![some false, some false, some true] by
          funext a; fin_cases a <;> rfl,
        show swap12J {} = {} by decide]
    exact T000_M1.c01
  · have hFeq : F = ![some false, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T000_M2.c04
  · have hFeq : F = ![some false, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T000_C05.c05
    · exact T000_C06.c06
    · exact T000_C07.c07
  · have hFeq : F = ![some false, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T000_C03.c03
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T000_C02.c02
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some false, some false, none] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C03.c03
  · have hFeq : F = ![some false, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T000_C06.c06
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T000_C05.c05
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      exact T000_C07.c07
  · have hFeq : F = ![some false, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T000_C08.c08
    · exact T000_C09.c09
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T000_C09.c09
  · have hFeq : F = ![some true, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    apply chartOK_swap01 hR01
    rw [show swap01F ![some true, some false, some false] = ![some false, some true, some false] by
          funext a; fin_cases a <;> rfl,
        show swap01J {} = {} by decide]
    apply chartOK_swap12 hR12
    rw [show swap12F ![some false, some true, some false] = ![some false, some false, some true] by
          funext a; fin_cases a <;> rfl,
        show swap12J {} = {} by decide]
    exact T000_M1.c01
  · have hFeq : F = ![some true, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    apply chartOK_swap01 hR01
    rw [show swap01F ![some true, some false, some true] = ![some false, some true, some true] by
          funext a; fin_cases a <;> rfl,
        show swap01J {} = {} by decide]
    exact T000_M2.c04
  · have hFeq : F = ![some true, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0} = {0} by decide]
      exact T000_C05.c05
    · apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1} = {2} by decide]
      exact T000_C07.c07
    · apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C06.c06
  · have hFeq : F = ![some true, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    apply chartOK_swap12 hR12
    rw [show swap12F ![some true, some true, some false] = ![some true, some false, some true] by
          funext a; fin_cases a <;> rfl,
        show swap12J {} = {} by decide]
    apply chartOK_swap01 hR01
    rw [show swap01F ![some true, some false, some true] = ![some false, some true, some true] by
          funext a; fin_cases a <;> rfl,
        show swap01J {} = {} by decide]
    exact T000_M2.c04
  · have hFeq : F = ![some true, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_0 J (hJ.trans (by decide))
    subst hJeq
    exact T000_M3.c10
  · have hFeq : F = ![some true, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T000_C11.c11
    · exact T000_C12.c12
    · apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some true, none] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C12.c12
  · have hFeq : F = ![some true, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1} = {2} by decide]
      exact T000_C07.c07
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0} = {0} by decide]
      exact T000_C05.c05
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C06.c06
  · have hFeq : F = ![some true, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T000_C12.c12
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T000_C11.c11
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some true, none] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C12.c12
  · have hFeq : F = ![some true, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · exact T000_C13.c13
    · exact T000_C14.c14
    · apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T000_C14.c14
  · have hFeq : F = ![none, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, some false] = ![some false, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0} = {0} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T000_C03.c03
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, some false] = ![some false, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1} = {2} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some false, some false, none] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C03.c03
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, some false] = ![some false, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some false] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T000_C02.c02
  · have hFeq : F = ![none, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, some true] = ![some false, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0} = {0} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T000_C06.c06
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, some true] = ![some false, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1} = {2} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      exact T000_C07.c07
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, some true] = ![some false, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, some true] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T000_C05.c05
  · have hFeq : F = ![none, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 1} = {0, 2} by decide]
      exact T000_C09.c09
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 2} = {0, 1} by decide]
      exact T000_C08.c08
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1, 2} = {1, 2} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some false, none, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T000_C09.c09
  · have hFeq : F = ![none, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, some false] = ![some true, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0} = {0} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1} = {2} by decide]
      exact T000_C07.c07
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, some false] = ![some true, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1} = {2} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C06.c06
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, some false] = ![some true, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some false] = ![some true, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0} = {0} by decide]
      exact T000_C05.c05
  · have hFeq : F = ![none, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, some true] = ![some true, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0} = {0} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0} = {1} by decide]
      exact T000_C12.c12
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, some true] = ![some true, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1} = {2} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {2} = {2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![some true, some true, none] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      exact T000_C12.c12
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, some true] = ![some true, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J {2} = {1} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, some true] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1} = {0} by decide]
      exact T000_C11.c11
  · have hFeq : F = ![none, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 1} = {0, 2} by decide]
      exact T000_C14.c14
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 2} = {0, 1} by decide]
      exact T000_C13.c13
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {1, 2} = {1, 2} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![some true, none, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      exact T000_C14.c14
  · have hFeq : F = ![none, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some false] = ![none, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 1} = {0, 1} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 1} = {0, 2} by decide]
      exact T000_C09.c09
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, none, some false] = ![none, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 2} = {0, 1} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some false] = ![none, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 1} = {0, 1} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 1} = {0, 2} by decide]
      exact T000_C09.c09
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some false] = ![none, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 2} = {0, 1} by decide]
      exact T000_C08.c08
  · have hFeq : F = ![none, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some true] = ![none, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 1} = {0, 1} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 1} = {0, 2} by decide]
      exact T000_C14.c14
    · apply chartOK_swap01 hR01
      rw [show swap01F ![none, none, some true] = ![none, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 2} = {0, 1} by decide]
      apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some true] = ![none, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {0, 1} = {0, 1} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 1} = {0, 2} by decide]
      exact T000_C14.c14
    · apply chartOK_swap12 hR12
      rw [show swap12F ![none, none, some true] = ![none, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap12J {1, 2} = {0, 2} by decide]
      apply chartOK_swap01 hR01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J {0, 2} = {0, 1} by decide]
      exact T000_C13.c13
  · have hFeq : F = ![none, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin3_card_3 J (hJ.trans (by decide))
    subst hJeq
    exact T000_C15.c15

end D4Packing.CasePairs.T2a.Triples.F27_25.T000
