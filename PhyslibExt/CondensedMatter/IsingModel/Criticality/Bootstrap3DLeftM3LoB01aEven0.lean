/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01aCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5060, 0.5090] x [0.7500, 0.7750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm3LoB01a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB01a_ev0_0 :
    lm3LoB01a_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_1 :
    lm3LoB01a_evBoxOk 0 ⟨25, 27, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_2 :
    lm3LoB01a_evBoxOk 0 ⟨27, 29, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_3 :
    lm3LoB01a_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_4 :
    lm3LoB01a_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_5 :
    lm3LoB01a_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_6 :
    lm3LoB01a_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_7 :
    lm3LoB01a_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_8 :
    lm3LoB01a_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_9 :
    lm3LoB01a_evBoxOk 0 ⟨41, 43, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_10 :
    lm3LoB01a_evBoxOk 0 ⟨43, 45, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_11 :
    lm3LoB01a_evBoxOk 0 ⟨45, 49, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_12 :
    lm3LoB01a_evBoxOk 0 ⟨49, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_13 :
    lm3LoB01a_evBoxOk 0 ⟨53, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_14 :
    lm3LoB01a_evBoxOk 0 ⟨57, 61, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_15 :
    lm3LoB01a_evBoxOk 0 ⟨61, 65, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_16 :
    lm3LoB01a_evBoxOk 0 ⟨65, 69, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_17 :
    lm3LoB01a_evBoxOk 0 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_18 :
    lm3LoB01a_evBoxOk 0 ⟨73, 77, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_19 :
    lm3LoB01a_evBoxOk 0 ⟨77, 81, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_20 :
    lm3LoB01a_evBoxOk 0 ⟨81, 85, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_21 :
    lm3LoB01a_evBoxOk 0 ⟨85, 93, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_22 :
    lm3LoB01a_evBoxOk 0 ⟨93, 101, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_23 :
    lm3LoB01a_evBoxOk 0 ⟨101, 109, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_24 :
    lm3LoB01a_evBoxOk 0 ⟨109, 117, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_25 :
    lm3LoB01a_evBoxOk 0 ⟨117, 125, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_26 :
    lm3LoB01a_evBoxOk 0 ⟨125, 133, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_27 :
    lm3LoB01a_evBoxOk 0 ⟨133, 141, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_28 :
    lm3LoB01a_evBoxOk 0 ⟨141, 149, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev0_29 :
    lm3LoB01a_evBoxOk 0 ⟨149, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB01a_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      0 20 1 3 1 lm3LoB01a_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev0_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev2_0 :
    lm3LoB01a_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_1 :
    lm3LoB01a_evBoxOk 2 ⟨49, 51, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_2 :
    lm3LoB01a_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_3 :
    lm3LoB01a_evBoxOk 2 ⟨53, 57, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_4 :
    lm3LoB01a_evBoxOk 2 ⟨57, 61, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_5 :
    lm3LoB01a_evBoxOk 2 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_6 :
    lm3LoB01a_evBoxOk 2 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_7 :
    lm3LoB01a_evBoxOk 2 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_8 :
    lm3LoB01a_evBoxOk 2 ⟨73, 77, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_9 :
    lm3LoB01a_evBoxOk 2 ⟨77, 81, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_10 :
    lm3LoB01a_evBoxOk 2 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_11 :
    lm3LoB01a_evBoxOk 2 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_12 :
    lm3LoB01a_evBoxOk 2 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_13 :
    lm3LoB01a_evBoxOk 2 ⟨93, 97, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_14 :
    lm3LoB01a_evBoxOk 2 ⟨97, 101, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_15 :
    lm3LoB01a_evBoxOk 2 ⟨101, 105, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_16 :
    lm3LoB01a_evBoxOk 2 ⟨105, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_17 :
    lm3LoB01a_evBoxOk 2 ⟨113, 121, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_18 :
    lm3LoB01a_evBoxOk 2 ⟨121, 129, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_19 :
    lm3LoB01a_evBoxOk 2 ⟨129, 137, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_20 :
    lm3LoB01a_evBoxOk 2 ⟨137, 145, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_21 :
    lm3LoB01a_evBoxOk 2 ⟨145, 153, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_22 :
    lm3LoB01a_evBoxOk 2 ⟨153, 161, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_23 :
    lm3LoB01a_evBoxOk 2 ⟨161, 169, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_24 :
    lm3LoB01a_evBoxOk 2 ⟨169, 185, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_25 :
    lm3LoB01a_evBoxOk 2 ⟨185, 201, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_26 :
    lm3LoB01a_evBoxOk 2 ⟨201, 217, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_27 :
    lm3LoB01a_evBoxOk 2 ⟨217, 233, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_28 :
    lm3LoB01a_evBoxOk 2 ⟨233, 249, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_29 :
    lm3LoB01a_evBoxOk 2 ⟨249, 265, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_30 :
    lm3LoB01a_evBoxOk 2 ⟨265, 281, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_31 :
    lm3LoB01a_evBoxOk 2 ⟨281, 297, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev2_32 :
    lm3LoB01a_evBoxOk 2 ⟨297, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB01a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      2 20 1 3 1 lm3LoB01a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev2_32 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
