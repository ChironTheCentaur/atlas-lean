/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Even Chunk 12 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..24]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_ev24_0 :
    hr1l_00_evBoxOk 24 ⟨50, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_1 :
    hr1l_00_evBoxOk 24 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_2 :
    hr1l_00_evBoxOk 24 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_3 :
    hr1l_00_evBoxOk 24 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_4 :
    hr1l_00_evBoxOk 24 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_5 :
    hr1l_00_evBoxOk 24 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_6 :
    hr1l_00_evBoxOk 24 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_7 :
    hr1l_00_evBoxOk 24 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_8 :
    hr1l_00_evBoxOk 24 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_9 :
    hr1l_00_evBoxOk 24 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_10 :
    hr1l_00_evBoxOk 24 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_11 :
    hr1l_00_evBoxOk 24 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_12 :
    hr1l_00_evBoxOk 24 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_13 :
    hr1l_00_evBoxOk 24 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_14 :
    hr1l_00_evBoxOk 24 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_15 :
    hr1l_00_evBoxOk 24 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_16 :
    hr1l_00_evBoxOk 24 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_17 :
    hr1l_00_evBoxOk 24 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_18 :
    hr1l_00_evBoxOk 24 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_19 :
    hr1l_00_evBoxOk 24 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_20 :
    hr1l_00_evBoxOk 24 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_21 :
    hr1l_00_evBoxOk 24 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_22 :
    hr1l_00_evBoxOk 24 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_23 :
    hr1l_00_evBoxOk 24 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_24 :
    hr1l_00_evBoxOk 24 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_25 :
    hr1l_00_evBoxOk 24 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_26 :
    hr1l_00_evBoxOk 24 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_27 :
    hr1l_00_evBoxOk 24 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_28 :
    hr1l_00_evBoxOk 24 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_29 :
    hr1l_00_evBoxOk 24 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_30 :
    hr1l_00_evBoxOk 24 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_31 :
    hr1l_00_evBoxOk 24 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_32 :
    hr1l_00_evBoxOk 24 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_33 :
    hr1l_00_evBoxOk 24 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_34 :
    hr1l_00_evBoxOk 24 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_35 :
    hr1l_00_evBoxOk 24 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_36 :
    hr1l_00_evBoxOk 24 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_37 :
    hr1l_00_evBoxOk 24 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_38 :
    hr1l_00_evBoxOk 24 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_39 :
    hr1l_00_evBoxOk 24 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_40 :
    hr1l_00_evBoxOk 24 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev24_41 :
    hr1l_00_evBoxOk 24 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr1l_00_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      24 48 1 25 1 hr1l_00_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev24_41 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
