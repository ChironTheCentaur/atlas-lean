/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03baCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5060, 0.5090] x [0.8750, 0.8875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm3LoB03ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB03ba_ev0_0 :
    lm3LoB03ba_evBoxOk 0 ⟨48, 49, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_1 :
    lm3LoB03ba_evBoxOk 0 ⟨49, 51, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_2 :
    lm3LoB03ba_evBoxOk 0 ⟨51, 53, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_3 :
    lm3LoB03ba_evBoxOk 0 ⟨53, 57, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_4 :
    lm3LoB03ba_evBoxOk 0 ⟨57, 61, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_5 :
    lm3LoB03ba_evBoxOk 0 ⟨61, 65, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_6 :
    lm3LoB03ba_evBoxOk 0 ⟨65, 69, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_7 :
    lm3LoB03ba_evBoxOk 0 ⟨69, 73, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_8 :
    lm3LoB03ba_evBoxOk 0 ⟨73, 77, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_9 :
    lm3LoB03ba_evBoxOk 0 ⟨77, 81, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_10 :
    lm3LoB03ba_evBoxOk 0 ⟨81, 85, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_11 :
    lm3LoB03ba_evBoxOk 0 ⟨85, 89, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_12 :
    lm3LoB03ba_evBoxOk 0 ⟨89, 93, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_13 :
    lm3LoB03ba_evBoxOk 0 ⟨93, 97, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_14 :
    lm3LoB03ba_evBoxOk 0 ⟨97, 105, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_15 :
    lm3LoB03ba_evBoxOk 0 ⟨105, 113, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_16 :
    lm3LoB03ba_evBoxOk 0 ⟨113, 121, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_17 :
    lm3LoB03ba_evBoxOk 0 ⟨121, 129, 16, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_18 :
    lm3LoB03ba_evBoxOk 0 ⟨129, 137, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_19 :
    lm3LoB03ba_evBoxOk 0 ⟨137, 145, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_20 :
    lm3LoB03ba_evBoxOk 0 ⟨145, 153, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_21 :
    lm3LoB03ba_evBoxOk 0 ⟨153, 161, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_22 :
    lm3LoB03ba_evBoxOk 0 ⟨161, 169, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_23 :
    lm3LoB03ba_evBoxOk 0 ⟨169, 185, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_24 :
    lm3LoB03ba_evBoxOk 0 ⟨185, 201, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_25 :
    lm3LoB03ba_evBoxOk 0 ⟨201, 217, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_26 :
    lm3LoB03ba_evBoxOk 0 ⟨217, 233, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_27 :
    lm3LoB03ba_evBoxOk 0 ⟨233, 249, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_28 :
    lm3LoB03ba_evBoxOk 0 ⟨249, 265, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_29 :
    lm3LoB03ba_evBoxOk 0 ⟨265, 281, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_30 :
    lm3LoB03ba_evBoxOk 0 ⟨281, 297, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_31 :
    lm3LoB03ba_evBoxOk 0 ⟨297, 313, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_32 :
    lm3LoB03ba_evBoxOk 0 ⟨313, 329, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_33 :
    lm3LoB03ba_evBoxOk 0 ⟨329, 345, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_34 :
    lm3LoB03ba_evBoxOk 0 ⟨345, 377, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev0_35 :
    lm3LoB03ba_evBoxOk 0 ⟨377, 384, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB03ba_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      0 24 1 3 1 lm3LoB03ba_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev0_35 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03ba_ev2_0 :
    lm3LoB03ba_evBoxOk 2 ⟨48, 49, 16, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_1 :
    lm3LoB03ba_evBoxOk 2 ⟨49, 51, 16, 11, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_2 :
    lm3LoB03ba_evBoxOk 2 ⟨51, 53, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_3 :
    lm3LoB03ba_evBoxOk 2 ⟨53, 55, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_4 :
    lm3LoB03ba_evBoxOk 2 ⟨55, 57, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_5 :
    lm3LoB03ba_evBoxOk 2 ⟨57, 59, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_6 :
    lm3LoB03ba_evBoxOk 2 ⟨59, 63, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_7 :
    lm3LoB03ba_evBoxOk 2 ⟨63, 67, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_8 :
    lm3LoB03ba_evBoxOk 2 ⟨67, 71, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_9 :
    lm3LoB03ba_evBoxOk 2 ⟨71, 75, 16, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_10 :
    lm3LoB03ba_evBoxOk 2 ⟨75, 77, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_11 :
    lm3LoB03ba_evBoxOk 2 ⟨77, 79, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_12 :
    lm3LoB03ba_evBoxOk 2 ⟨79, 81, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_13 :
    lm3LoB03ba_evBoxOk 2 ⟨81, 83, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_14 :
    lm3LoB03ba_evBoxOk 2 ⟨83, 85, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_15 :
    lm3LoB03ba_evBoxOk 2 ⟨85, 87, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_16 :
    lm3LoB03ba_evBoxOk 2 ⟨87, 89, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_17 :
    lm3LoB03ba_evBoxOk 2 ⟨89, 91, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_18 :
    lm3LoB03ba_evBoxOk 2 ⟨91, 93, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_19 :
    lm3LoB03ba_evBoxOk 2 ⟨93, 97, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_20 :
    lm3LoB03ba_evBoxOk 2 ⟨97, 101, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_21 :
    lm3LoB03ba_evBoxOk 2 ⟨101, 105, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_22 :
    lm3LoB03ba_evBoxOk 2 ⟨105, 109, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_23 :
    lm3LoB03ba_evBoxOk 2 ⟨109, 113, 16, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_24 :
    lm3LoB03ba_evBoxOk 2 ⟨113, 121, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_25 :
    lm3LoB03ba_evBoxOk 2 ⟨121, 129, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_26 :
    lm3LoB03ba_evBoxOk 2 ⟨129, 137, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_27 :
    lm3LoB03ba_evBoxOk 2 ⟨137, 145, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_28 :
    lm3LoB03ba_evBoxOk 2 ⟨145, 153, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_29 :
    lm3LoB03ba_evBoxOk 2 ⟨153, 161, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_30 :
    lm3LoB03ba_evBoxOk 2 ⟨161, 169, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_31 :
    lm3LoB03ba_evBoxOk 2 ⟨169, 177, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_32 :
    lm3LoB03ba_evBoxOk 2 ⟨177, 193, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_33 :
    lm3LoB03ba_evBoxOk 2 ⟨193, 209, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_34 :
    lm3LoB03ba_evBoxOk 2 ⟨209, 225, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_35 :
    lm3LoB03ba_evBoxOk 2 ⟨225, 241, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_36 :
    lm3LoB03ba_evBoxOk 2 ⟨241, 257, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_37 :
    lm3LoB03ba_evBoxOk 2 ⟨257, 273, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_38 :
    lm3LoB03ba_evBoxOk 2 ⟨273, 289, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_39 :
    lm3LoB03ba_evBoxOk 2 ⟨289, 305, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_40 :
    lm3LoB03ba_evBoxOk 2 ⟨305, 321, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_41 :
    lm3LoB03ba_evBoxOk 2 ⟨321, 337, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_42 :
    lm3LoB03ba_evBoxOk 2 ⟨337, 369, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev2_43 :
    lm3LoB03ba_evBoxOk 2 ⟨369, 384, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB03ba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      2 24 1 3 1 lm3LoB03ba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev2_43 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
