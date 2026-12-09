/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5145, 0.5170] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm6LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB12_ev0_0 :
    lm6LoB12_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_1 :
    lm6LoB12_evBoxOk 0 ⟨25, 26, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_2 :
    lm6LoB12_evBoxOk 0 ⟨13, 14, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_3 :
    lm6LoB12_evBoxOk 0 ⟨14, 15, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_4 :
    lm6LoB12_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_5 :
    lm6LoB12_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_6 :
    lm6LoB12_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_7 :
    lm6LoB12_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_8 :
    lm6LoB12_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_9 :
    lm6LoB12_evBoxOk 0 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_10 :
    lm6LoB12_evBoxOk 0 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_11 :
    lm6LoB12_evBoxOk 0 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_12 :
    lm6LoB12_evBoxOk 0 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_13 :
    lm6LoB12_evBoxOk 0 ⟨12, 13, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_14 :
    lm6LoB12_evBoxOk 0 ⟨13, 14, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_15 :
    lm6LoB12_evBoxOk 0 ⟨14, 15, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_16 :
    lm6LoB12_evBoxOk 0 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_17 :
    lm6LoB12_evBoxOk 0 ⟨16, 17, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_18 :
    lm6LoB12_evBoxOk 0 ⟨17, 18, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_19 :
    lm6LoB12_evBoxOk 0 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_20 :
    lm6LoB12_evBoxOk 0 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_21 :
    lm6LoB12_evBoxOk 0 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_22 :
    lm6LoB12_evBoxOk 0 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_23 :
    lm6LoB12_evBoxOk 0 ⟨11, 12, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_24 :
    lm6LoB12_evBoxOk 0 ⟨12, 13, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_25 :
    lm6LoB12_evBoxOk 0 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_26 :
    lm6LoB12_evBoxOk 0 ⟨14, 15, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_27 :
    lm6LoB12_evBoxOk 0 ⟨15, 16, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_28 :
    lm6LoB12_evBoxOk 0 ⟨16, 17, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_29 :
    lm6LoB12_evBoxOk 0 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_30 :
    lm6LoB12_evBoxOk 0 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev0_31 :
    lm6LoB12_evBoxOk 0 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB12_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_m11 lm6LoB12_m12 lm6LoB12_m22
      lm6LoB12_m11Col lm6LoB12_m12Col lm6LoB12_m22Col
      lm6LoB12_hsI lm6LoB12_hσI lm6LoB12_heI
      0 20 1 3 1 lm6LoB12_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev0_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_ev2_0 :
    lm6LoB12_evBoxOk 2 ⟨96, 97, 32, 9, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_1 :
    lm6LoB12_evBoxOk 2 ⟨97, 99, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_2 :
    lm6LoB12_evBoxOk 2 ⟨99, 103, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_3 :
    lm6LoB12_evBoxOk 2 ⟨103, 107, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_4 :
    lm6LoB12_evBoxOk 2 ⟨107, 111, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_5 :
    lm6LoB12_evBoxOk 2 ⟨111, 119, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_6 :
    lm6LoB12_evBoxOk 2 ⟨119, 127, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_7 :
    lm6LoB12_evBoxOk 2 ⟨127, 135, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_8 :
    lm6LoB12_evBoxOk 2 ⟨135, 143, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_9 :
    lm6LoB12_evBoxOk 2 ⟨143, 151, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_10 :
    lm6LoB12_evBoxOk 2 ⟨151, 155, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_11 :
    lm6LoB12_evBoxOk 2 ⟨155, 159, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_12 :
    lm6LoB12_evBoxOk 2 ⟨159, 163, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_13 :
    lm6LoB12_evBoxOk 2 ⟨163, 167, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_14 :
    lm6LoB12_evBoxOk 2 ⟨167, 171, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_15 :
    lm6LoB12_evBoxOk 2 ⟨171, 175, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_16 :
    lm6LoB12_evBoxOk 2 ⟨175, 183, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_17 :
    lm6LoB12_evBoxOk 2 ⟨183, 191, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_18 :
    lm6LoB12_evBoxOk 2 ⟨191, 199, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_19 :
    lm6LoB12_evBoxOk 2 ⟨199, 207, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_20 :
    lm6LoB12_evBoxOk 2 ⟨207, 215, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_21 :
    lm6LoB12_evBoxOk 2 ⟨215, 223, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_22 :
    lm6LoB12_evBoxOk 2 ⟨223, 239, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_23 :
    lm6LoB12_evBoxOk 2 ⟨239, 255, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_24 :
    lm6LoB12_evBoxOk 2 ⟨255, 271, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_25 :
    lm6LoB12_evBoxOk 2 ⟨271, 287, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_26 :
    lm6LoB12_evBoxOk 2 ⟨287, 303, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_27 :
    lm6LoB12_evBoxOk 2 ⟨303, 319, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_28 :
    lm6LoB12_evBoxOk 2 ⟨319, 335, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_29 :
    lm6LoB12_evBoxOk 2 ⟨335, 351, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_30 :
    lm6LoB12_evBoxOk 2 ⟨351, 367, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_31 :
    lm6LoB12_evBoxOk 2 ⟨367, 399, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_32 :
    lm6LoB12_evBoxOk 2 ⟨399, 431, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_33 :
    lm6LoB12_evBoxOk 2 ⟨431, 463, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_34 :
    lm6LoB12_evBoxOk 2 ⟨463, 495, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_35 :
    lm6LoB12_evBoxOk 2 ⟨495, 527, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_36 :
    lm6LoB12_evBoxOk 2 ⟨527, 559, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_37 :
    lm6LoB12_evBoxOk 2 ⟨559, 591, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev2_38 :
    lm6LoB12_evBoxOk 2 ⟨591, 640, 32, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm6LoB12_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_m11 lm6LoB12_m12 lm6LoB12_m22
      lm6LoB12_m11Col lm6LoB12_m12Col lm6LoB12_m22Col
      lm6LoB12_hsI lm6LoB12_hσI lm6LoB12_heI
      2 20 1 3 1 lm6LoB12_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev2_38 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
