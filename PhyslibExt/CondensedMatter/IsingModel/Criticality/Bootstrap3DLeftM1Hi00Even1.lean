/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi00Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5000, 0.5030] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm1Hi00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi00_ev2_0 :
    lm1Hi00_evBoxOk 2 ⟨48, 49, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_1 :
    lm1Hi00_evBoxOk 2 ⟨49, 51, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_2 :
    lm1Hi00_evBoxOk 2 ⟨51, 53, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_3 :
    lm1Hi00_evBoxOk 2 ⟨53, 55, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_4 :
    lm1Hi00_evBoxOk 2 ⟨55, 57, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_5 :
    lm1Hi00_evBoxOk 2 ⟨57, 59, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_6 :
    lm1Hi00_evBoxOk 2 ⟨59, 61, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_7 :
    lm1Hi00_evBoxOk 2 ⟨61, 63, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_8 :
    lm1Hi00_evBoxOk 2 ⟨63, 65, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_9 :
    lm1Hi00_evBoxOk 2 ⟨65, 67, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_10 :
    lm1Hi00_evBoxOk 2 ⟨67, 69, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_11 :
    lm1Hi00_evBoxOk 2 ⟨69, 71, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_12 :
    lm1Hi00_evBoxOk 2 ⟨71, 73, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_13 :
    lm1Hi00_evBoxOk 2 ⟨73, 75, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_14 :
    lm1Hi00_evBoxOk 2 ⟨75, 77, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_15 :
    lm1Hi00_evBoxOk 2 ⟨77, 79, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_16 :
    lm1Hi00_evBoxOk 2 ⟨79, 81, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_17 :
    lm1Hi00_evBoxOk 2 ⟨81, 83, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_18 :
    lm1Hi00_evBoxOk 2 ⟨83, 85, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_19 :
    lm1Hi00_evBoxOk 2 ⟨85, 87, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_20 :
    lm1Hi00_evBoxOk 2 ⟨87, 89, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_21 :
    lm1Hi00_evBoxOk 2 ⟨89, 91, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_22 :
    lm1Hi00_evBoxOk 2 ⟨91, 93, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_23 :
    lm1Hi00_evBoxOk 2 ⟨93, 95, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_24 :
    lm1Hi00_evBoxOk 2 ⟨95, 99, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_25 :
    lm1Hi00_evBoxOk 2 ⟨99, 103, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_26 :
    lm1Hi00_evBoxOk 2 ⟨103, 107, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_27 :
    lm1Hi00_evBoxOk 2 ⟨107, 111, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_28 :
    lm1Hi00_evBoxOk 2 ⟨111, 115, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_29 :
    lm1Hi00_evBoxOk 2 ⟨115, 119, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_30 :
    lm1Hi00_evBoxOk 2 ⟨119, 123, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_31 :
    lm1Hi00_evBoxOk 2 ⟨123, 127, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_32 :
    lm1Hi00_evBoxOk 2 ⟨127, 131, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_33 :
    lm1Hi00_evBoxOk 2 ⟨131, 135, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_34 :
    lm1Hi00_evBoxOk 2 ⟨135, 143, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_35 :
    lm1Hi00_evBoxOk 2 ⟨143, 151, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_36 :
    lm1Hi00_evBoxOk 2 ⟨151, 159, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_37 :
    lm1Hi00_evBoxOk 2 ⟨159, 167, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_38 :
    lm1Hi00_evBoxOk 2 ⟨167, 175, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_39 :
    lm1Hi00_evBoxOk 2 ⟨175, 183, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_40 :
    lm1Hi00_evBoxOk 2 ⟨183, 191, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_41 :
    lm1Hi00_evBoxOk 2 ⟨191, 199, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_42 :
    lm1Hi00_evBoxOk 2 ⟨199, 207, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_43 :
    lm1Hi00_evBoxOk 2 ⟨207, 223, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_44 :
    lm1Hi00_evBoxOk 2 ⟨223, 239, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_45 :
    lm1Hi00_evBoxOk 2 ⟨239, 255, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_46 :
    lm1Hi00_evBoxOk 2 ⟨255, 271, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_47 :
    lm1Hi00_evBoxOk 2 ⟨271, 287, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_48 :
    lm1Hi00_evBoxOk 2 ⟨287, 303, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_49 :
    lm1Hi00_evBoxOk 2 ⟨303, 319, 16, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_50 :
    lm1Hi00_evBoxOk 2 ⟨319, 335, 16, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_51 :
    lm1Hi00_evBoxOk 2 ⟨335, 351, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_52 :
    lm1Hi00_evBoxOk 2 ⟨351, 367, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_53 :
    lm1Hi00_evBoxOk 2 ⟨367, 399, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_54 :
    lm1Hi00_evBoxOk 2 ⟨399, 431, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_55 :
    lm1Hi00_evBoxOk 2 ⟨431, 463, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_56 :
    lm1Hi00_evBoxOk 2 ⟨463, 495, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_57 :
    lm1Hi00_evBoxOk 2 ⟨495, 527, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev2_58 :
    lm1Hi00_evBoxOk 2 ⟨527, 576, 16, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi00_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi00_m11 lm1Hi00_m12 lm1Hi00_m22
      lm1Hi00_m11Col lm1Hi00_m12Col lm1Hi00_m22Col
      lm1Hi00_hsI lm1Hi00_hσI lm1Hi00_heI
      2 36 1 3 1 lm1Hi00_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev2_58 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
