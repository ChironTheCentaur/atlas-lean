/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 13 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..32]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev28_0 :
    hr2l_00_evBoxOk 28 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_1 :
    hr2l_00_evBoxOk 28 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_2 :
    hr2l_00_evBoxOk 28 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_3 :
    hr2l_00_evBoxOk 28 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_4 :
    hr2l_00_evBoxOk 28 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_5 :
    hr2l_00_evBoxOk 28 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_6 :
    hr2l_00_evBoxOk 28 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_7 :
    hr2l_00_evBoxOk 28 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_8 :
    hr2l_00_evBoxOk 28 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_9 :
    hr2l_00_evBoxOk 28 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_10 :
    hr2l_00_evBoxOk 28 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_11 :
    hr2l_00_evBoxOk 28 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_12 :
    hr2l_00_evBoxOk 28 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_13 :
    hr2l_00_evBoxOk 28 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_14 :
    hr2l_00_evBoxOk 28 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_15 :
    hr2l_00_evBoxOk 28 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_16 :
    hr2l_00_evBoxOk 28 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_17 :
    hr2l_00_evBoxOk 28 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_18 :
    hr2l_00_evBoxOk 28 ⟨38, 39, 1, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_19 :
    hr2l_00_evBoxOk 28 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_20 :
    hr2l_00_evBoxOk 28 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_21 :
    hr2l_00_evBoxOk 28 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_22 :
    hr2l_00_evBoxOk 28 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_23 :
    hr2l_00_evBoxOk 28 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_24 :
    hr2l_00_evBoxOk 28 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_25 :
    hr2l_00_evBoxOk 28 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_26 :
    hr2l_00_evBoxOk 28 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev28_27 :
    hr2l_00_evBoxOk 28 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr2l_00_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      28 48 1 29 1 hr2l_00_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev28_27 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr2l_00_ev30_0 :
    hr2l_00_evBoxOk 30 ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_1 :
    hr2l_00_evBoxOk 30 ⟨63, 64, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_2 :
    hr2l_00_evBoxOk 30 ⟨64, 65, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_3 :
    hr2l_00_evBoxOk 30 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_4 :
    hr2l_00_evBoxOk 30 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_5 :
    hr2l_00_evBoxOk 30 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_6 :
    hr2l_00_evBoxOk 30 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_7 :
    hr2l_00_evBoxOk 30 ⟨69, 71, 2, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_8 :
    hr2l_00_evBoxOk 30 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_9 :
    hr2l_00_evBoxOk 30 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_10 :
    hr2l_00_evBoxOk 30 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_11 :
    hr2l_00_evBoxOk 30 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_12 :
    hr2l_00_evBoxOk 30 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_13 :
    hr2l_00_evBoxOk 30 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_14 :
    hr2l_00_evBoxOk 30 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_15 :
    hr2l_00_evBoxOk 30 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_16 :
    hr2l_00_evBoxOk 30 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_17 :
    hr2l_00_evBoxOk 30 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_18 :
    hr2l_00_evBoxOk 30 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_19 :
    hr2l_00_evBoxOk 30 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev30_20 :
    hr2l_00_evBoxOk 30 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr2l_00_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      30 48 1 31 1 hr2l_00_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev30_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr2l_00_ev32_0 :
    hr2l_00_evBoxOk 32 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_1 :
    hr2l_00_evBoxOk 32 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_2 :
    hr2l_00_evBoxOk 32 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_3 :
    hr2l_00_evBoxOk 32 ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_4 :
    hr2l_00_evBoxOk 32 ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_5 :
    hr2l_00_evBoxOk 32 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_6 :
    hr2l_00_evBoxOk 32 ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_7 :
    hr2l_00_evBoxOk 32 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_8 :
    hr2l_00_evBoxOk 32 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_9 :
    hr2l_00_evBoxOk 32 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_10 :
    hr2l_00_evBoxOk 32 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_11 :
    hr2l_00_evBoxOk 32 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_12 :
    hr2l_00_evBoxOk 32 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_13 :
    hr2l_00_evBoxOk 32 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_14 :
    hr2l_00_evBoxOk 32 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_15 :
    hr2l_00_evBoxOk 32 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev32_16 :
    hr2l_00_evBoxOk 32 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr2l_00_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      32 48 1 33 1 hr2l_00_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev32_16 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
