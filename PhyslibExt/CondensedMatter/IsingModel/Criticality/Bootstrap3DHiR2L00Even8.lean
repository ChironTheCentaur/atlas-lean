/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 8 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev16_0 :
    hr2l_00_evBoxOk 16 ⟨68, 69, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_1 :
    hr2l_00_evBoxOk 16 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_2 :
    hr2l_00_evBoxOk 16 ⟨70, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_3 :
    hr2l_00_evBoxOk 16 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_4 :
    hr2l_00_evBoxOk 16 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_5 :
    hr2l_00_evBoxOk 16 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_6 :
    hr2l_00_evBoxOk 16 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_7 :
    hr2l_00_evBoxOk 16 ⟨75, 76, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_8 :
    hr2l_00_evBoxOk 16 ⟨76, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_9 :
    hr2l_00_evBoxOk 16 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_10 :
    hr2l_00_evBoxOk 16 ⟨78, 79, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_11 :
    hr2l_00_evBoxOk 16 ⟨79, 80, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_12 :
    hr2l_00_evBoxOk 16 ⟨80, 81, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_13 :
    hr2l_00_evBoxOk 16 ⟨81, 82, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_14 :
    hr2l_00_evBoxOk 16 ⟨82, 83, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_15 :
    hr2l_00_evBoxOk 16 ⟨83, 84, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_16 :
    hr2l_00_evBoxOk 16 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_17 :
    hr2l_00_evBoxOk 16 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_18 :
    hr2l_00_evBoxOk 16 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_19 :
    hr2l_00_evBoxOk 16 ⟨87, 88, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_20 :
    hr2l_00_evBoxOk 16 ⟨88, 89, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_21 :
    hr2l_00_evBoxOk 16 ⟨89, 90, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_22 :
    hr2l_00_evBoxOk 16 ⟨90, 91, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_23 :
    hr2l_00_evBoxOk 16 ⟨91, 92, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_24 :
    hr2l_00_evBoxOk 16 ⟨46, 47, 2, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_25 :
    hr2l_00_evBoxOk 16 ⟨47, 48, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_26 :
    hr2l_00_evBoxOk 16 ⟨48, 49, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_27 :
    hr2l_00_evBoxOk 16 ⟨49, 50, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_28 :
    hr2l_00_evBoxOk 16 ⟨50, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_29 :
    hr2l_00_evBoxOk 16 ⟨51, 52, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_30 :
    hr2l_00_evBoxOk 16 ⟨52, 53, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_31 :
    hr2l_00_evBoxOk 16 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_32 :
    hr2l_00_evBoxOk 16 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_33 :
    hr2l_00_evBoxOk 16 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_34 :
    hr2l_00_evBoxOk 16 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_35 :
    hr2l_00_evBoxOk 16 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_36 :
    hr2l_00_evBoxOk 16 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_37 :
    hr2l_00_evBoxOk 16 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_38 :
    hr2l_00_evBoxOk 16 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_39 :
    hr2l_00_evBoxOk 16 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_40 :
    hr2l_00_evBoxOk 16 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_41 :
    hr2l_00_evBoxOk 16 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_42 :
    hr2l_00_evBoxOk 16 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_43 :
    hr2l_00_evBoxOk 16 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_44 :
    hr2l_00_evBoxOk 16 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_45 :
    hr2l_00_evBoxOk 16 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_46 :
    hr2l_00_evBoxOk 16 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_47 :
    hr2l_00_evBoxOk 16 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_48 :
    hr2l_00_evBoxOk 16 ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_49 :
    hr2l_00_evBoxOk 16 ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_50 :
    hr2l_00_evBoxOk 16 ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_51 :
    hr2l_00_evBoxOk 16 ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_52 :
    hr2l_00_evBoxOk 16 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_53 :
    hr2l_00_evBoxOk 16 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_54 :
    hr2l_00_evBoxOk 16 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_55 :
    hr2l_00_evBoxOk 16 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_56 :
    hr2l_00_evBoxOk 16 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_57 :
    hr2l_00_evBoxOk 16 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_58 :
    hr2l_00_evBoxOk 16 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_59 :
    hr2l_00_evBoxOk 16 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev16_60 :
    hr2l_00_evBoxOk 16 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem hr2l_00_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      16 48 1 17 1 hr2l_00_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev16_60 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
