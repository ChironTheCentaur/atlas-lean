/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.CutAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.F23_2Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Files.FM2

/-!
# `c2302` (`ladders/N23/m2.json`): the triple rows from the ladder cut kit's rows

The ladder cut kit (`scripts/jaswal_ladder_cut`, `Ladder/CutAssembly.lean`) proves a triple row of a file as
`LCut.RowOK tab ubar upT bQ wQ t`: the row's `TripleBound` for every system with the file's marks and class
sizes (`LBase.Fits`). The file `F23_2` of the kit is `T2dM2` itself (`Ladder/Data/F23_2.lean` only abbreviates
the T2d data module's definitions), so `FM2.TriplesOK`, the one input left of `cert2302F_of`, follows from
the three rows of the file for its statement's system `FM2.S`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2d.M2Cut

open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs D4Packing.CasePairs.Ordinary
  D4Packing.CasePairsData D4Packing.CasePairs.Ladder

/-- One triple row of `c2302`, as the ladder cut kit proves it. -/
abbrev Row (t : Fin 2 × Fin 2 × Fin 2) : Prop :=
  LCut.RowOK F23_2.tab F23_2.ubar F23_2.upT F23_2.Tab.bQ F23_2.Tab.wQ t

theorem hb : ∀ r s, FM2.bC r s = (F23_2.Tab.bQ r s : ℝ) := by
  intro r s; fin_cases r <;> fin_cases s <;>
    norm_num [FM2.bC, D4Packing.CasePairsData.T2dScalars.b2302F, F23_2.Tab.bQ]

theorem hw : ∀ r s, D4Packing.CasePairsData.T2dScalars.w2302F r s = (F23_2.Tab.wQ r s : ℝ) := by
  intro r s; fin_cases r <;> fin_cases s <;>
    norm_num [D4Packing.CasePairsData.T2dScalars.w2302F, F23_2.Tab.wQ]

theorem fits : LBase.Fits F23_2.tab F23_2.ubar FM2.S := ⟨FM2.hh, FM2.hn⟩

/-- **`FM2.TriplesOK` from the three triple rows of the file.** -/
theorem triplesOK (h000 : Row (0, 0, 0)) (h001 : Row (0, 0, 1)) (h011 : Row (0, 1, 1)) :
    FM2.TriplesOK := by
  intro t ht
  have hts : T2dM2.tab.md.ts = [(0, 0, 0), (0, 0, 1), (0, 1, 1)] := rfl
  rw [hts] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have key : ∀ t, Row t → Charts.TripleBound (FM2.S.h t.1) (FM2.S.h t.2.1) (FM2.S.h t.2.2)
      (FM2.bC t.1 t.2.1) (FM2.bC t.1 t.2.2) (FM2.bC t.2.1 t.2.2)
      (D4Packing.CasePairsData.T2dScalars.w2302F t.1 t.2.1) (D4Packing.CasePairsData.T2dScalars.w2302F t.2.1 t.1)
      (D4Packing.CasePairsData.T2dScalars.w2302F t.1 t.2.2) (D4Packing.CasePairsData.T2dScalars.w2302F t.2.2 t.1)
      (D4Packing.CasePairsData.T2dScalars.w2302F t.2.1 t.2.2) (D4Packing.CasePairsData.T2dScalars.w2302F t.2.2 t.2.1)
      (FileTab.boundOf T2dM2.tab.ts T2dM2.upT t) (rowT FM2.S T2dM2.tab.fd T2dM2.tab.md t) := by
    intro t h
    have h' := h FM2.S fits
    simp only [hb, hw]
    exact h'
  rcases ht with rfl | rfl | rfl
  exacts [key _ h000, key _ h001, key _ h011]

/-- **`Cert2302F` from the three triple rows of `ladders/N23/m2.json`.** -/
theorem cert2302F_of_rows (h000 : Row (0, 0, 0)) (h001 : Row (0, 0, 1)) (h011 : Row (0, 1, 1)) :
    Cert2302F :=
  FM2.cert (triplesOK h000 h001 h011)

end D4Packing.CasePairs.T2d.M2Cut
