/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Even Chunk 13 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..28]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_ev26_0 :
    hr1l_00_evBoxOk 26 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_1 :
    hr1l_00_evBoxOk 26 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_2 :
    hr1l_00_evBoxOk 26 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_3 :
    hr1l_00_evBoxOk 26 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_4 :
    hr1l_00_evBoxOk 26 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_5 :
    hr1l_00_evBoxOk 26 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_6 :
    hr1l_00_evBoxOk 26 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_7 :
    hr1l_00_evBoxOk 26 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_8 :
    hr1l_00_evBoxOk 26 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_9 :
    hr1l_00_evBoxOk 26 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_10 :
    hr1l_00_evBoxOk 26 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_11 :
    hr1l_00_evBoxOk 26 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_12 :
    hr1l_00_evBoxOk 26 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_13 :
    hr1l_00_evBoxOk 26 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_14 :
    hr1l_00_evBoxOk 26 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_15 :
    hr1l_00_evBoxOk 26 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_16 :
    hr1l_00_evBoxOk 26 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_17 :
    hr1l_00_evBoxOk 26 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_18 :
    hr1l_00_evBoxOk 26 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_19 :
    hr1l_00_evBoxOk 26 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_20 :
    hr1l_00_evBoxOk 26 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_21 :
    hr1l_00_evBoxOk 26 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_22 :
    hr1l_00_evBoxOk 26 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_23 :
    hr1l_00_evBoxOk 26 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_24 :
    hr1l_00_evBoxOk 26 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_25 :
    hr1l_00_evBoxOk 26 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_26 :
    hr1l_00_evBoxOk 26 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_27 :
    hr1l_00_evBoxOk 26 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_28 :
    hr1l_00_evBoxOk 26 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_29 :
    hr1l_00_evBoxOk 26 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_30 :
    hr1l_00_evBoxOk 26 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_31 :
    hr1l_00_evBoxOk 26 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_32 :
    hr1l_00_evBoxOk 26 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_33 :
    hr1l_00_evBoxOk 26 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_34 :
    hr1l_00_evBoxOk 26 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_35 :
    hr1l_00_evBoxOk 26 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_36 :
    hr1l_00_evBoxOk 26 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_37 :
    hr1l_00_evBoxOk 26 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev26_38 :
    hr1l_00_evBoxOk 26 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr1l_00_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      26 48 1 27 1 hr1l_00_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev26_38 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr1l_00_ev28_0 :
    hr1l_00_evBoxOk 28 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_1 :
    hr1l_00_evBoxOk 28 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_2 :
    hr1l_00_evBoxOk 28 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_3 :
    hr1l_00_evBoxOk 28 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_4 :
    hr1l_00_evBoxOk 28 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_5 :
    hr1l_00_evBoxOk 28 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_6 :
    hr1l_00_evBoxOk 28 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_7 :
    hr1l_00_evBoxOk 28 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_8 :
    hr1l_00_evBoxOk 28 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_9 :
    hr1l_00_evBoxOk 28 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_10 :
    hr1l_00_evBoxOk 28 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_11 :
    hr1l_00_evBoxOk 28 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_12 :
    hr1l_00_evBoxOk 28 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_13 :
    hr1l_00_evBoxOk 28 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_14 :
    hr1l_00_evBoxOk 28 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_15 :
    hr1l_00_evBoxOk 28 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_16 :
    hr1l_00_evBoxOk 28 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_17 :
    hr1l_00_evBoxOk 28 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_18 :
    hr1l_00_evBoxOk 28 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_19 :
    hr1l_00_evBoxOk 28 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_20 :
    hr1l_00_evBoxOk 28 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_21 :
    hr1l_00_evBoxOk 28 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_22 :
    hr1l_00_evBoxOk 28 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_23 :
    hr1l_00_evBoxOk 28 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_24 :
    hr1l_00_evBoxOk 28 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_25 :
    hr1l_00_evBoxOk 28 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_26 :
    hr1l_00_evBoxOk 28 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_27 :
    hr1l_00_evBoxOk 28 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_28 :
    hr1l_00_evBoxOk 28 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_29 :
    hr1l_00_evBoxOk 28 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_30 :
    hr1l_00_evBoxOk 28 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_31 :
    hr1l_00_evBoxOk 28 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_32 :
    hr1l_00_evBoxOk 28 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_33 :
    hr1l_00_evBoxOk 28 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_34 :
    hr1l_00_evBoxOk 28 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_35 :
    hr1l_00_evBoxOk 28 ⟨93, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev28_36 :
    hr1l_00_evBoxOk 28 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr1l_00_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      28 48 1 29 1 hr1l_00_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev28_36 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
