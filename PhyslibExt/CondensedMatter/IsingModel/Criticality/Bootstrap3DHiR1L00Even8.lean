/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Even Chunk 8 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_ev16_0 :
    hr1l_00_evBoxOk 16 ⟨68, 69, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_1 :
    hr1l_00_evBoxOk 16 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_2 :
    hr1l_00_evBoxOk 16 ⟨70, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_3 :
    hr1l_00_evBoxOk 16 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_4 :
    hr1l_00_evBoxOk 16 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_5 :
    hr1l_00_evBoxOk 16 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_6 :
    hr1l_00_evBoxOk 16 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_7 :
    hr1l_00_evBoxOk 16 ⟨75, 76, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_8 :
    hr1l_00_evBoxOk 16 ⟨76, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_9 :
    hr1l_00_evBoxOk 16 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_10 :
    hr1l_00_evBoxOk 16 ⟨78, 79, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_11 :
    hr1l_00_evBoxOk 16 ⟨79, 80, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_12 :
    hr1l_00_evBoxOk 16 ⟨80, 81, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_13 :
    hr1l_00_evBoxOk 16 ⟨81, 82, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_14 :
    hr1l_00_evBoxOk 16 ⟨82, 83, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_15 :
    hr1l_00_evBoxOk 16 ⟨83, 84, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_16 :
    hr1l_00_evBoxOk 16 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_17 :
    hr1l_00_evBoxOk 16 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_18 :
    hr1l_00_evBoxOk 16 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_19 :
    hr1l_00_evBoxOk 16 ⟨87, 88, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_20 :
    hr1l_00_evBoxOk 16 ⟨88, 89, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_21 :
    hr1l_00_evBoxOk 16 ⟨89, 90, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_22 :
    hr1l_00_evBoxOk 16 ⟨90, 91, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_23 :
    hr1l_00_evBoxOk 16 ⟨91, 92, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_24 :
    hr1l_00_evBoxOk 16 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_25 :
    hr1l_00_evBoxOk 16 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_26 :
    hr1l_00_evBoxOk 16 ⟨94, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_27 :
    hr1l_00_evBoxOk 16 ⟨95, 96, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_28 :
    hr1l_00_evBoxOk 16 ⟨96, 97, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_29 :
    hr1l_00_evBoxOk 16 ⟨97, 98, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_30 :
    hr1l_00_evBoxOk 16 ⟨98, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_31 :
    hr1l_00_evBoxOk 16 ⟨99, 100, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_32 :
    hr1l_00_evBoxOk 16 ⟨50, 51, 2, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_33 :
    hr1l_00_evBoxOk 16 ⟨51, 52, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_34 :
    hr1l_00_evBoxOk 16 ⟨52, 53, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_35 :
    hr1l_00_evBoxOk 16 ⟨53, 54, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_36 :
    hr1l_00_evBoxOk 16 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_37 :
    hr1l_00_evBoxOk 16 ⟨55, 56, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_38 :
    hr1l_00_evBoxOk 16 ⟨56, 57, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_39 :
    hr1l_00_evBoxOk 16 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_40 :
    hr1l_00_evBoxOk 16 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_41 :
    hr1l_00_evBoxOk 16 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_42 :
    hr1l_00_evBoxOk 16 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_43 :
    hr1l_00_evBoxOk 16 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_44 :
    hr1l_00_evBoxOk 16 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_45 :
    hr1l_00_evBoxOk 16 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_46 :
    hr1l_00_evBoxOk 16 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_47 :
    hr1l_00_evBoxOk 16 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_48 :
    hr1l_00_evBoxOk 16 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_49 :
    hr1l_00_evBoxOk 16 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_50 :
    hr1l_00_evBoxOk 16 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_51 :
    hr1l_00_evBoxOk 16 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_52 :
    hr1l_00_evBoxOk 16 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_53 :
    hr1l_00_evBoxOk 16 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_54 :
    hr1l_00_evBoxOk 16 ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_55 :
    hr1l_00_evBoxOk 16 ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_56 :
    hr1l_00_evBoxOk 16 ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_57 :
    hr1l_00_evBoxOk 16 ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_58 :
    hr1l_00_evBoxOk 16 ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_59 :
    hr1l_00_evBoxOk 16 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_60 :
    hr1l_00_evBoxOk 16 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_61 :
    hr1l_00_evBoxOk 16 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_62 :
    hr1l_00_evBoxOk 16 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_63 :
    hr1l_00_evBoxOk 16 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_64 :
    hr1l_00_evBoxOk 16 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev16_65 :
    hr1l_00_evBoxOk 16 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem hr1l_00_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      16 48 1 17 1 hr1l_00_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev16_65 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
