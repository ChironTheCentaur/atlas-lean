/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Core

/-!
# Mixed Even Continuum Chunk 8 for `[0.5030, 0.5045] x [1.1275, 1.1400]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `lm203` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm203_ev16_0 :
    lm203_evBoxOk 16 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_1 :
    lm203_evBoxOk 16 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_2 :
    lm203_evBoxOk 16 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_3 :
    lm203_evBoxOk 16 ⟨37, 38, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_4 :
    lm203_evBoxOk 16 ⟨76, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_5 :
    lm203_evBoxOk 16 ⟨77, 78, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_6 :
    lm203_evBoxOk 16 ⟨78, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_7 :
    lm203_evBoxOk 16 ⟨79, 80, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_8 :
    lm203_evBoxOk 16 ⟨80, 81, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_9 :
    lm203_evBoxOk 16 ⟨81, 82, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_10 :
    lm203_evBoxOk 16 ⟨82, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_11 :
    lm203_evBoxOk 16 ⟨83, 84, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_12 :
    lm203_evBoxOk 16 ⟨84, 85, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_13 :
    lm203_evBoxOk 16 ⟨85, 86, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_14 :
    lm203_evBoxOk 16 ⟨43, 44, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_15 :
    lm203_evBoxOk 16 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_16 :
    lm203_evBoxOk 16 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_17 :
    lm203_evBoxOk 16 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_18 :
    lm203_evBoxOk 16 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_19 :
    lm203_evBoxOk 16 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_20 :
    lm203_evBoxOk 16 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_21 :
    lm203_evBoxOk 16 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_22 :
    lm203_evBoxOk 16 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_23 :
    lm203_evBoxOk 16 ⟨26, 27, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_24 :
    lm203_evBoxOk 16 ⟨27, 28, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_25 :
    lm203_evBoxOk 16 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_26 :
    lm203_evBoxOk 16 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_27 :
    lm203_evBoxOk 16 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev16_28 :
    lm203_evBoxOk 16 ⟨31, 32, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_29 :
    lm203_evBoxOk 16 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_30 :
    lm203_evBoxOk 16 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_31 :
    lm203_evBoxOk 16 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_32 :
    lm203_evBoxOk 16 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_33 :
    lm203_evBoxOk 16 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_34 :
    lm203_evBoxOk 16 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_35 :
    lm203_evBoxOk 16 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev16_36 :
    lm203_evBoxOk 16 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm203_ev16_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      16 40 1 17 1 lm203_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev16_36 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
