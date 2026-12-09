/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5145, 0.5170] x [0.5200, 0.5350]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..4]` for `lm6LoAR20` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAR20_ev2_0 :
    lm6LoAR20_evBoxOk 2 ⟨48, 49, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_1 :
    lm6LoAR20_evBoxOk 2 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_2 :
    lm6LoAR20_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_3 :
    lm6LoAR20_evBoxOk 2 ⟨53, 57, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_4 :
    lm6LoAR20_evBoxOk 2 ⟨57, 61, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_5 :
    lm6LoAR20_evBoxOk 2 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_6 :
    lm6LoAR20_evBoxOk 2 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_7 :
    lm6LoAR20_evBoxOk 2 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_8 :
    lm6LoAR20_evBoxOk 2 ⟨73, 77, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_9 :
    lm6LoAR20_evBoxOk 2 ⟨77, 81, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_10 :
    lm6LoAR20_evBoxOk 2 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_11 :
    lm6LoAR20_evBoxOk 2 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_12 :
    lm6LoAR20_evBoxOk 2 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_13 :
    lm6LoAR20_evBoxOk 2 ⟨93, 97, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_14 :
    lm6LoAR20_evBoxOk 2 ⟨97, 101, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_15 :
    lm6LoAR20_evBoxOk 2 ⟨101, 105, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_16 :
    lm6LoAR20_evBoxOk 2 ⟨105, 109, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_17 :
    lm6LoAR20_evBoxOk 2 ⟨109, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_18 :
    lm6LoAR20_evBoxOk 2 ⟨113, 117, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_19 :
    lm6LoAR20_evBoxOk 2 ⟨117, 121, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_20 :
    lm6LoAR20_evBoxOk 2 ⟨121, 129, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_21 :
    lm6LoAR20_evBoxOk 2 ⟨129, 137, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_22 :
    lm6LoAR20_evBoxOk 2 ⟨137, 145, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_23 :
    lm6LoAR20_evBoxOk 2 ⟨145, 153, 16, 6, 5, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_24 :
    lm6LoAR20_evBoxOk 2 ⟨153, 161, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_25 :
    lm6LoAR20_evBoxOk 2 ⟨161, 177, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_26 :
    lm6LoAR20_evBoxOk 2 ⟨177, 193, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_27 :
    lm6LoAR20_evBoxOk 2 ⟨193, 209, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_28 :
    lm6LoAR20_evBoxOk 2 ⟨209, 225, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_29 :
    lm6LoAR20_evBoxOk 2 ⟨225, 241, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_30 :
    lm6LoAR20_evBoxOk 2 ⟨241, 273, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_31 :
    lm6LoAR20_evBoxOk 2 ⟨546, 593, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev2_32 :
    lm6LoAR20_evBoxOk 2 ⟨593, 640, 32, 1, 0, 0⟩ = true := by
  decide +kernel
theorem lm6LoAR20_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      2 20 1 3 1 lm6LoAR20_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev2_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_ev4_0 :
    lm6LoAR20_evBoxOk 4 ⟨40, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_1 :
    lm6LoAR20_evBoxOk 4 ⟨41, 43, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_2 :
    lm6LoAR20_evBoxOk 4 ⟨43, 45, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_3 :
    lm6LoAR20_evBoxOk 4 ⟨45, 47, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_4 :
    lm6LoAR20_evBoxOk 4 ⟨47, 49, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_5 :
    lm6LoAR20_evBoxOk 4 ⟨49, 51, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_6 :
    lm6LoAR20_evBoxOk 4 ⟨51, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_7 :
    lm6LoAR20_evBoxOk 4 ⟨53, 55, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_8 :
    lm6LoAR20_evBoxOk 4 ⟨55, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_9 :
    lm6LoAR20_evBoxOk 4 ⟨57, 59, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_10 :
    lm6LoAR20_evBoxOk 4 ⟨59, 63, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_11 :
    lm6LoAR20_evBoxOk 4 ⟨63, 67, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_12 :
    lm6LoAR20_evBoxOk 4 ⟨67, 71, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_13 :
    lm6LoAR20_evBoxOk 4 ⟨71, 75, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_14 :
    lm6LoAR20_evBoxOk 4 ⟨75, 79, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_15 :
    lm6LoAR20_evBoxOk 4 ⟨79, 87, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_16 :
    lm6LoAR20_evBoxOk 4 ⟨87, 95, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_17 :
    lm6LoAR20_evBoxOk 4 ⟨95, 103, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_18 :
    lm6LoAR20_evBoxOk 4 ⟨103, 111, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_19 :
    lm6LoAR20_evBoxOk 4 ⟨111, 119, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_20 :
    lm6LoAR20_evBoxOk 4 ⟨119, 135, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_21 :
    lm6LoAR20_evBoxOk 4 ⟨270, 295, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev4_22 :
    lm6LoAR20_evBoxOk 4 ⟨295, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoAR20_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      4 20 1 5 1 lm6LoAR20_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev4_22 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
