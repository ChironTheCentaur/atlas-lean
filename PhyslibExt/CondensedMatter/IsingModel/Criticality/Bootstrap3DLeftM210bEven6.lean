/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bCore

/-!
# Mixed Even Continuum Chunk 6 for `[0.5045, 0.5060] x [1.09625, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `lm210b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210b_ev12_0 :
    lm210b_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_1 :
    lm210b_evBoxOk 12 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_2 :
    lm210b_evBoxOk 12 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_3 :
    lm210b_evBoxOk 12 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_4 :
    lm210b_evBoxOk 12 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_5 :
    lm210b_evBoxOk 12 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_6 :
    lm210b_evBoxOk 12 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_7 :
    lm210b_evBoxOk 12 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_8 :
    lm210b_evBoxOk 12 ⟨60, 61, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_9 :
    lm210b_evBoxOk 12 ⟨61, 62, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_10 :
    lm210b_evBoxOk 12 ⟨62, 63, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_11 :
    lm210b_evBoxOk 12 ⟨63, 64, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_12 :
    lm210b_evBoxOk 12 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_13 :
    lm210b_evBoxOk 12 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_14 :
    lm210b_evBoxOk 12 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_15 :
    lm210b_evBoxOk 12 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_16 :
    lm210b_evBoxOk 12 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_17 :
    lm210b_evBoxOk 12 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_18 :
    lm210b_evBoxOk 12 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_19 :
    lm210b_evBoxOk 12 ⟨71, 73, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_20 :
    lm210b_evBoxOk 12 ⟨73, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_21 :
    lm210b_evBoxOk 12 ⟨75, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_22 :
    lm210b_evBoxOk 12 ⟨77, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_23 :
    lm210b_evBoxOk 12 ⟨79, 81, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_24 :
    lm210b_evBoxOk 12 ⟨81, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_25 :
    lm210b_evBoxOk 12 ⟨83, 85, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_26 :
    lm210b_evBoxOk 12 ⟨85, 87, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_27 :
    lm210b_evBoxOk 12 ⟨87, 89, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_28 :
    lm210b_evBoxOk 12 ⟨89, 91, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_29 :
    lm210b_evBoxOk 12 ⟨91, 93, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_30 :
    lm210b_evBoxOk 12 ⟨93, 95, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_31 :
    lm210b_evBoxOk 12 ⟨95, 99, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_32 :
    lm210b_evBoxOk 12 ⟨99, 103, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_33 :
    lm210b_evBoxOk 12 ⟨103, 107, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_34 :
    lm210b_evBoxOk 12 ⟨107, 111, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_35 :
    lm210b_evBoxOk 12 ⟨111, 115, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_36 :
    lm210b_evBoxOk 12 ⟨115, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_37 :
    lm210b_evBoxOk 12 ⟨119, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_38 :
    lm210b_evBoxOk 12 ⟨123, 127, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_39 :
    lm210b_evBoxOk 12 ⟨127, 131, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_40 :
    lm210b_evBoxOk 12 ⟨131, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_41 :
    lm210b_evBoxOk 12 ⟨135, 139, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_42 :
    lm210b_evBoxOk 12 ⟨139, 143, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_43 :
    lm210b_evBoxOk 12 ⟨143, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_44 :
    lm210b_evBoxOk 12 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_45 :
    lm210b_evBoxOk 12 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev12_46 :
    lm210b_evBoxOk 12 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm210b_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      12 40 1 13 1 lm210b_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev12_46 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
