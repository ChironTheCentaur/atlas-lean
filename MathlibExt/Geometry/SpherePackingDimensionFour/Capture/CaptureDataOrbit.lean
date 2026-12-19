/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.CaptureData

/-!
# Proposition 5.3 from either class B certificate

Jaswal's class B certificate `CapBDataCheck` (rational data passing `CheckBC` on the three
intervals of Section D.6) is kept as it is. Beside it, any other certificate `O` of the class B
rows may be used, given the open contract `CapBOrbitSound O`: that `O` yields, on the same three
intervals, data passing Jaswal's own check `CheckB`. Either branch then gives the rows
`CapBRowCheck` and, through `capB_concl` (in `prop_capture_of_checks`), Proposition 5.3.

`CapBOrbitSound` is a hypothesis here, never proved in this file: the module that defines the
orbit certificate proves it for its `O`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Capture.Files

/-- The contract for another certificate `O` of the class B rows: `O` gives data passing
Jaswal's check `CheckB` on `[49/100, 1521/2500]`, `[1521/2500, 289/400]` and `[289/400, 3/4]`. -/
def CapBOrbitSound (O : Prop) : Prop :=
  O → (∃ D, CheckB (49 / 100) (1521 / 2500) D) ∧ (∃ D, CheckB (1521 / 2500) (289 / 400) D) ∧
    (∃ D, CheckB (289 / 400) (3 / 4) D)

/-- The three class B rows, from Jaswal's data `CapBDataCheck` or from a certificate `O` that
meets the contract `CapBOrbitSound O`. -/
theorem capB_rows_of_or {O : Prop} (hs : CapBOrbitSound O) (hB : CapBDataCheck ∨ O) :
    CapBRowCheck (49 / 100) (1521 / 2500) ∧ CapBRowCheck (1521 / 2500) (289 / 400) ∧
      CapBRowCheck (289 / 400) (3 / 4) := by
  rcases hB with hB | hO
  · have b1 := capBRow_of_data hB.1
    have b2 := capBRow_of_data hB.2.1
    have b3 := capBRow_of_data hB.2.2
    push_cast at b1 b2 b3
    exact ⟨b1, b2, b3⟩
  · exact hs hO

/-- **Proposition 5.3**, from the class A data and either class B certificate: Jaswal's
`CapBDataCheck`, or a certificate `O` with the open contract `CapBOrbitSound O`. -/
theorem prop_capture_of_data_or {O : Prop} (hs : CapBOrbitSound O) (hA : CapADataCheck)
    (hB : CapBDataCheck ∨ O) : PropCapture := by
  have hc (k : Fin 48) : 0 ≤ (cellP k).s := by
    fin_cases k <;> change (0 : ℝ) ≤ 1 / 2000 <;> norm_num
  obtain ⟨b1, b2, b3⟩ := capB_rows_of_or hs hB
  exact prop_capture_of_checks (fun k => capARow_of_data (hc k) (hA.1 k))
    (capARow_of_data (by norm_num [ladder1]) hA.2.1)
    (capARow_of_data (by norm_num [ladder2]) hA.2.2.1)
    (capARow_of_data (by norm_num [ladder3]) hA.2.2.2) b1 b2 b3

/-- With Jaswal's branch, `prop_capture_of_data_or` is `prop_capture_of_data`: the contract is
not used (any `O`, here `False`, whose contract holds trivially). -/
theorem prop_capture_of_data_or_inl (hA : CapADataCheck) (hB : CapBDataCheck) : PropCapture :=
  prop_capture_of_data_or (O := False) (fun h => h.elim) hA (Or.inl hB)

end D4Packing.Capture.Files
