/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi00Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5000, 0.5030] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1Hi00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi00_ev4_0 :
    lm1Hi00_evBoxOk 4 ⟨80, 81, 16, 16, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_1 :
    lm1Hi00_evBoxOk 4 ⟨81, 82, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_2 :
    lm1Hi00_evBoxOk 4 ⟨41, 42, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_3 :
    lm1Hi00_evBoxOk 4 ⟨42, 43, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_4 :
    lm1Hi00_evBoxOk 4 ⟨43, 44, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_5 :
    lm1Hi00_evBoxOk 4 ⟨44, 45, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_6 :
    lm1Hi00_evBoxOk 4 ⟨45, 46, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_7 :
    lm1Hi00_evBoxOk 4 ⟨46, 47, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_8 :
    lm1Hi00_evBoxOk 4 ⟨47, 48, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_9 :
    lm1Hi00_evBoxOk 4 ⟨24, 25, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_10 :
    lm1Hi00_evBoxOk 4 ⟨25, 26, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_11 :
    lm1Hi00_evBoxOk 4 ⟨26, 27, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_12 :
    lm1Hi00_evBoxOk 4 ⟨27, 28, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_13 :
    lm1Hi00_evBoxOk 4 ⟨28, 29, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_14 :
    lm1Hi00_evBoxOk 4 ⟨29, 30, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_15 :
    lm1Hi00_evBoxOk 4 ⟨30, 31, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_16 :
    lm1Hi00_evBoxOk 4 ⟨31, 32, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_17 :
    lm1Hi00_evBoxOk 4 ⟨32, 33, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_18 :
    lm1Hi00_evBoxOk 4 ⟨33, 34, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_19 :
    lm1Hi00_evBoxOk 4 ⟨34, 35, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_20 :
    lm1Hi00_evBoxOk 4 ⟨35, 36, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_21 :
    lm1Hi00_evBoxOk 4 ⟨36, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_22 :
    lm1Hi00_evBoxOk 4 ⟨37, 38, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_23 :
    lm1Hi00_evBoxOk 4 ⟨19, 20, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_24 :
    lm1Hi00_evBoxOk 4 ⟨20, 21, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_25 :
    lm1Hi00_evBoxOk 4 ⟨21, 22, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_26 :
    lm1Hi00_evBoxOk 4 ⟨22, 23, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_27 :
    lm1Hi00_evBoxOk 4 ⟨23, 24, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_28 :
    lm1Hi00_evBoxOk 4 ⟨24, 25, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_29 :
    lm1Hi00_evBoxOk 4 ⟨25, 26, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_30 :
    lm1Hi00_evBoxOk 4 ⟨26, 27, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_31 :
    lm1Hi00_evBoxOk 4 ⟨27, 28, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_32 :
    lm1Hi00_evBoxOk 4 ⟨14, 15, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_33 :
    lm1Hi00_evBoxOk 4 ⟨15, 16, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_34 :
    lm1Hi00_evBoxOk 4 ⟨16, 17, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_35 :
    lm1Hi00_evBoxOk 4 ⟨17, 18, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_36 :
    lm1Hi00_evBoxOk 4 ⟨18, 19, 1, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_37 :
    lm1Hi00_evBoxOk 4 ⟨19, 20, 1, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_38 :
    lm1Hi00_evBoxOk 4 ⟨20, 21, 1, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_39 :
    lm1Hi00_evBoxOk 4 ⟨21, 22, 1, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_40 :
    lm1Hi00_evBoxOk 4 ⟨22, 23, 1, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_41 :
    lm1Hi00_evBoxOk 4 ⟨23, 25, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_42 :
    lm1Hi00_evBoxOk 4 ⟨25, 27, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_43 :
    lm1Hi00_evBoxOk 4 ⟨27, 29, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_44 :
    lm1Hi00_evBoxOk 4 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_45 :
    lm1Hi00_evBoxOk 4 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev4_46 :
    lm1Hi00_evBoxOk 4 ⟨33, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi00_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi00_m11 lm1Hi00_m12 lm1Hi00_m22
      lm1Hi00_m11Col lm1Hi00_m12Col lm1Hi00_m22Col
      lm1Hi00_hsI lm1Hi00_hσI lm1Hi00_heI
      4 36 1 5 1 lm1Hi00_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev4_46 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
