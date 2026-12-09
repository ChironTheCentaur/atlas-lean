/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB00Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5120, 0.5145] x [0.7000, 0.7500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm6LoB00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB00_ev0_0 :
    lm6LoB00_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_1 :
    lm6LoB00_evBoxOk 0 ⟨25, 27, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_2 :
    lm6LoB00_evBoxOk 0 ⟨27, 29, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_3 :
    lm6LoB00_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_4 :
    lm6LoB00_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_5 :
    lm6LoB00_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_6 :
    lm6LoB00_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_7 :
    lm6LoB00_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_8 :
    lm6LoB00_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_9 :
    lm6LoB00_evBoxOk 0 ⟨41, 43, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_10 :
    lm6LoB00_evBoxOk 0 ⟨43, 45, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_11 :
    lm6LoB00_evBoxOk 0 ⟨45, 49, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_12 :
    lm6LoB00_evBoxOk 0 ⟨49, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_13 :
    lm6LoB00_evBoxOk 0 ⟨53, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_14 :
    lm6LoB00_evBoxOk 0 ⟨57, 61, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_15 :
    lm6LoB00_evBoxOk 0 ⟨61, 65, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_16 :
    lm6LoB00_evBoxOk 0 ⟨65, 69, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_17 :
    lm6LoB00_evBoxOk 0 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_18 :
    lm6LoB00_evBoxOk 0 ⟨73, 77, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_19 :
    lm6LoB00_evBoxOk 0 ⟨77, 81, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_20 :
    lm6LoB00_evBoxOk 0 ⟨81, 85, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_21 :
    lm6LoB00_evBoxOk 0 ⟨85, 89, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_22 :
    lm6LoB00_evBoxOk 0 ⟨89, 97, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_23 :
    lm6LoB00_evBoxOk 0 ⟨97, 105, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_24 :
    lm6LoB00_evBoxOk 0 ⟨105, 113, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_25 :
    lm6LoB00_evBoxOk 0 ⟨113, 121, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_26 :
    lm6LoB00_evBoxOk 0 ⟨121, 129, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_27 :
    lm6LoB00_evBoxOk 0 ⟨129, 137, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_28 :
    lm6LoB00_evBoxOk 0 ⟨137, 145, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_29 :
    lm6LoB00_evBoxOk 0 ⟨290, 305, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev0_30 :
    lm6LoB00_evBoxOk 0 ⟨305, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB00_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB00_m11 lm6LoB00_m12 lm6LoB00_m22
      lm6LoB00_m11Col lm6LoB00_m12Col lm6LoB00_m22Col
      lm6LoB00_hsI lm6LoB00_hσI lm6LoB00_heI
      0 20 1 3 1 lm6LoB00_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev0_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB00_ev2_0 :
    lm6LoB00_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_1 :
    lm6LoB00_evBoxOk 2 ⟨49, 51, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_2 :
    lm6LoB00_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_3 :
    lm6LoB00_evBoxOk 2 ⟨53, 57, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_4 :
    lm6LoB00_evBoxOk 2 ⟨57, 61, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_5 :
    lm6LoB00_evBoxOk 2 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_6 :
    lm6LoB00_evBoxOk 2 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_7 :
    lm6LoB00_evBoxOk 2 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_8 :
    lm6LoB00_evBoxOk 2 ⟨73, 77, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_9 :
    lm6LoB00_evBoxOk 2 ⟨77, 81, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_10 :
    lm6LoB00_evBoxOk 2 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_11 :
    lm6LoB00_evBoxOk 2 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_12 :
    lm6LoB00_evBoxOk 2 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_13 :
    lm6LoB00_evBoxOk 2 ⟨93, 97, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_14 :
    lm6LoB00_evBoxOk 2 ⟨97, 101, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_15 :
    lm6LoB00_evBoxOk 2 ⟨101, 105, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_16 :
    lm6LoB00_evBoxOk 2 ⟨105, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_17 :
    lm6LoB00_evBoxOk 2 ⟨113, 121, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_18 :
    lm6LoB00_evBoxOk 2 ⟨121, 129, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_19 :
    lm6LoB00_evBoxOk 2 ⟨129, 137, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_20 :
    lm6LoB00_evBoxOk 2 ⟨137, 145, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_21 :
    lm6LoB00_evBoxOk 2 ⟨145, 153, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_22 :
    lm6LoB00_evBoxOk 2 ⟨153, 161, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_23 :
    lm6LoB00_evBoxOk 2 ⟨161, 169, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_24 :
    lm6LoB00_evBoxOk 2 ⟨169, 177, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_25 :
    lm6LoB00_evBoxOk 2 ⟨177, 193, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_26 :
    lm6LoB00_evBoxOk 2 ⟨193, 209, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_27 :
    lm6LoB00_evBoxOk 2 ⟨209, 225, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_28 :
    lm6LoB00_evBoxOk 2 ⟨225, 241, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_29 :
    lm6LoB00_evBoxOk 2 ⟨241, 257, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_30 :
    lm6LoB00_evBoxOk 2 ⟨257, 273, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_31 :
    lm6LoB00_evBoxOk 2 ⟨273, 289, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_32 :
    lm6LoB00_evBoxOk 2 ⟨578, 609, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB00_ev2_33 :
    lm6LoB00_evBoxOk 2 ⟨609, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB00_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB00_m11 lm6LoB00_m12 lm6LoB00_m22
      lm6LoB00_m11Col lm6LoB00_m12Col lm6LoB00_m22Col
      lm6LoB00_hsI lm6LoB00_hσI lm6LoB00_heI
      2 20 1 3 1 lm6LoB00_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB00_ev2_33 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
