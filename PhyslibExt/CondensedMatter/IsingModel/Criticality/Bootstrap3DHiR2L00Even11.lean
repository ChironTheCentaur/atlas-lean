/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 11 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..22]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev22_0 :
    hr2l_00_evBoxOk 22 ⟨46, 47, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_1 :
    hr2l_00_evBoxOk 22 ⟨47, 48, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_2 :
    hr2l_00_evBoxOk 22 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_3 :
    hr2l_00_evBoxOk 22 ⟨49, 50, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_4 :
    hr2l_00_evBoxOk 22 ⟨50, 51, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_5 :
    hr2l_00_evBoxOk 22 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_6 :
    hr2l_00_evBoxOk 22 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_7 :
    hr2l_00_evBoxOk 22 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_8 :
    hr2l_00_evBoxOk 22 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_9 :
    hr2l_00_evBoxOk 22 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_10 :
    hr2l_00_evBoxOk 22 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_11 :
    hr2l_00_evBoxOk 22 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_12 :
    hr2l_00_evBoxOk 22 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_13 :
    hr2l_00_evBoxOk 22 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_14 :
    hr2l_00_evBoxOk 22 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_15 :
    hr2l_00_evBoxOk 22 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_16 :
    hr2l_00_evBoxOk 22 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_17 :
    hr2l_00_evBoxOk 22 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_18 :
    hr2l_00_evBoxOk 22 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_19 :
    hr2l_00_evBoxOk 22 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_20 :
    hr2l_00_evBoxOk 22 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_21 :
    hr2l_00_evBoxOk 22 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_22 :
    hr2l_00_evBoxOk 22 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_23 :
    hr2l_00_evBoxOk 22 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_24 :
    hr2l_00_evBoxOk 22 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_25 :
    hr2l_00_evBoxOk 22 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_26 :
    hr2l_00_evBoxOk 22 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_27 :
    hr2l_00_evBoxOk 22 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_28 :
    hr2l_00_evBoxOk 22 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_29 :
    hr2l_00_evBoxOk 22 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_30 :
    hr2l_00_evBoxOk 22 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_31 :
    hr2l_00_evBoxOk 22 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_32 :
    hr2l_00_evBoxOk 22 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_33 :
    hr2l_00_evBoxOk 22 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_34 :
    hr2l_00_evBoxOk 22 ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_35 :
    hr2l_00_evBoxOk 22 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_36 :
    hr2l_00_evBoxOk 22 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_37 :
    hr2l_00_evBoxOk 22 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_38 :
    hr2l_00_evBoxOk 22 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_39 :
    hr2l_00_evBoxOk 22 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_40 :
    hr2l_00_evBoxOk 22 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev22_41 :
    hr2l_00_evBoxOk 22 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem hr2l_00_ev22_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      22 48 1 23 1 hr2l_00_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev22_41 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
