/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 12 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..26]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev24_0 :
    hr2l_00_evBoxOk 24 ⟨50, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_1 :
    hr2l_00_evBoxOk 24 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_2 :
    hr2l_00_evBoxOk 24 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_3 :
    hr2l_00_evBoxOk 24 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_4 :
    hr2l_00_evBoxOk 24 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_5 :
    hr2l_00_evBoxOk 24 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_6 :
    hr2l_00_evBoxOk 24 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_7 :
    hr2l_00_evBoxOk 24 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_8 :
    hr2l_00_evBoxOk 24 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_9 :
    hr2l_00_evBoxOk 24 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_10 :
    hr2l_00_evBoxOk 24 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_11 :
    hr2l_00_evBoxOk 24 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_12 :
    hr2l_00_evBoxOk 24 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_13 :
    hr2l_00_evBoxOk 24 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_14 :
    hr2l_00_evBoxOk 24 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_15 :
    hr2l_00_evBoxOk 24 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_16 :
    hr2l_00_evBoxOk 24 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_17 :
    hr2l_00_evBoxOk 24 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_18 :
    hr2l_00_evBoxOk 24 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_19 :
    hr2l_00_evBoxOk 24 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_20 :
    hr2l_00_evBoxOk 24 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_21 :
    hr2l_00_evBoxOk 24 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_22 :
    hr2l_00_evBoxOk 24 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_23 :
    hr2l_00_evBoxOk 24 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_24 :
    hr2l_00_evBoxOk 24 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_25 :
    hr2l_00_evBoxOk 24 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_26 :
    hr2l_00_evBoxOk 24 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_27 :
    hr2l_00_evBoxOk 24 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_28 :
    hr2l_00_evBoxOk 24 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_29 :
    hr2l_00_evBoxOk 24 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_30 :
    hr2l_00_evBoxOk 24 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_31 :
    hr2l_00_evBoxOk 24 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_32 :
    hr2l_00_evBoxOk 24 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_33 :
    hr2l_00_evBoxOk 24 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_34 :
    hr2l_00_evBoxOk 24 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_35 :
    hr2l_00_evBoxOk 24 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_36 :
    hr2l_00_evBoxOk 24 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_37 :
    hr2l_00_evBoxOk 24 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev24_38 :
    hr2l_00_evBoxOk 24 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem hr2l_00_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      24 48 1 25 1 hr2l_00_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev24_38 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem hr2l_00_ev26_0 :
    hr2l_00_evBoxOk 26 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_1 :
    hr2l_00_evBoxOk 26 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_2 :
    hr2l_00_evBoxOk 26 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_3 :
    hr2l_00_evBoxOk 26 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_4 :
    hr2l_00_evBoxOk 26 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_5 :
    hr2l_00_evBoxOk 26 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_6 :
    hr2l_00_evBoxOk 26 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_7 :
    hr2l_00_evBoxOk 26 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_8 :
    hr2l_00_evBoxOk 26 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_9 :
    hr2l_00_evBoxOk 26 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_10 :
    hr2l_00_evBoxOk 26 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_11 :
    hr2l_00_evBoxOk 26 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_12 :
    hr2l_00_evBoxOk 26 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_13 :
    hr2l_00_evBoxOk 26 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_14 :
    hr2l_00_evBoxOk 26 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_15 :
    hr2l_00_evBoxOk 26 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_16 :
    hr2l_00_evBoxOk 26 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_17 :
    hr2l_00_evBoxOk 26 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_18 :
    hr2l_00_evBoxOk 26 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_19 :
    hr2l_00_evBoxOk 26 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_20 :
    hr2l_00_evBoxOk 26 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_21 :
    hr2l_00_evBoxOk 26 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_22 :
    hr2l_00_evBoxOk 26 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_23 :
    hr2l_00_evBoxOk 26 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_24 :
    hr2l_00_evBoxOk 26 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_25 :
    hr2l_00_evBoxOk 26 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_26 :
    hr2l_00_evBoxOk 26 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_27 :
    hr2l_00_evBoxOk 26 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_28 :
    hr2l_00_evBoxOk 26 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_29 :
    hr2l_00_evBoxOk 26 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_30 :
    hr2l_00_evBoxOk 26 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_31 :
    hr2l_00_evBoxOk 26 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_32 :
    hr2l_00_evBoxOk 26 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_33 :
    hr2l_00_evBoxOk 26 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev26_34 :
    hr2l_00_evBoxOk 26 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr2l_00_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      26 48 1 27 1 hr2l_00_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev26_34 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
