/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1bbCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5090, 0.5120] x [0.6813, 0.7000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..4]` for `lm3LoAT1bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAT1bb_ev0_0 :
    lm3LoAT1bb_evBoxOk 0 ⟨24, 25, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_1 :
    lm3LoAT1bb_evBoxOk 0 ⟨25, 27, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_2 :
    lm3LoAT1bb_evBoxOk 0 ⟨27, 29, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_3 :
    lm3LoAT1bb_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_4 :
    lm3LoAT1bb_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_5 :
    lm3LoAT1bb_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_6 :
    lm3LoAT1bb_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_7 :
    lm3LoAT1bb_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_8 :
    lm3LoAT1bb_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_9 :
    lm3LoAT1bb_evBoxOk 0 ⟨41, 43, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_10 :
    lm3LoAT1bb_evBoxOk 0 ⟨43, 47, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_11 :
    lm3LoAT1bb_evBoxOk 0 ⟨47, 51, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_12 :
    lm3LoAT1bb_evBoxOk 0 ⟨51, 55, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_13 :
    lm3LoAT1bb_evBoxOk 0 ⟨55, 59, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_14 :
    lm3LoAT1bb_evBoxOk 0 ⟨59, 63, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_15 :
    lm3LoAT1bb_evBoxOk 0 ⟨63, 67, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_16 :
    lm3LoAT1bb_evBoxOk 0 ⟨67, 71, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_17 :
    lm3LoAT1bb_evBoxOk 0 ⟨71, 75, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_18 :
    lm3LoAT1bb_evBoxOk 0 ⟨75, 79, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_19 :
    lm3LoAT1bb_evBoxOk 0 ⟨79, 83, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_20 :
    lm3LoAT1bb_evBoxOk 0 ⟨83, 91, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_21 :
    lm3LoAT1bb_evBoxOk 0 ⟨91, 99, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_22 :
    lm3LoAT1bb_evBoxOk 0 ⟨99, 107, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_23 :
    lm3LoAT1bb_evBoxOk 0 ⟨107, 115, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_24 :
    lm3LoAT1bb_evBoxOk 0 ⟨115, 123, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_25 :
    lm3LoAT1bb_evBoxOk 0 ⟨123, 131, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_26 :
    lm3LoAT1bb_evBoxOk 0 ⟨131, 139, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_27 :
    lm3LoAT1bb_evBoxOk 0 ⟨139, 147, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev0_28 :
    lm3LoAT1bb_evBoxOk 0 ⟨147, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoAT1bb_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_m11 lm3LoAT1bb_m12 lm3LoAT1bb_m22
      lm3LoAT1bb_m11Col lm3LoAT1bb_m12Col lm3LoAT1bb_m22Col
      lm3LoAT1bb_hsI lm3LoAT1bb_hσI lm3LoAT1bb_heI
      0 20 1 3 1 lm3LoAT1bb_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev0_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_ev2_0 :
    lm3LoAT1bb_evBoxOk 2 ⟨48, 49, 16, 9, 7, 2⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_1 :
    lm3LoAT1bb_evBoxOk 2 ⟨49, 51, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_2 :
    lm3LoAT1bb_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_3 :
    lm3LoAT1bb_evBoxOk 2 ⟨53, 57, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_4 :
    lm3LoAT1bb_evBoxOk 2 ⟨57, 61, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_5 :
    lm3LoAT1bb_evBoxOk 2 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_6 :
    lm3LoAT1bb_evBoxOk 2 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_7 :
    lm3LoAT1bb_evBoxOk 2 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_8 :
    lm3LoAT1bb_evBoxOk 2 ⟨73, 77, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_9 :
    lm3LoAT1bb_evBoxOk 2 ⟨77, 81, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_10 :
    lm3LoAT1bb_evBoxOk 2 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_11 :
    lm3LoAT1bb_evBoxOk 2 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_12 :
    lm3LoAT1bb_evBoxOk 2 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_13 :
    lm3LoAT1bb_evBoxOk 2 ⟨93, 97, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_14 :
    lm3LoAT1bb_evBoxOk 2 ⟨97, 105, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_15 :
    lm3LoAT1bb_evBoxOk 2 ⟨105, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_16 :
    lm3LoAT1bb_evBoxOk 2 ⟨113, 121, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_17 :
    lm3LoAT1bb_evBoxOk 2 ⟨121, 129, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_18 :
    lm3LoAT1bb_evBoxOk 2 ⟨129, 137, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_19 :
    lm3LoAT1bb_evBoxOk 2 ⟨137, 145, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_20 :
    lm3LoAT1bb_evBoxOk 2 ⟨145, 153, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_21 :
    lm3LoAT1bb_evBoxOk 2 ⟨153, 161, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_22 :
    lm3LoAT1bb_evBoxOk 2 ⟨161, 169, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_23 :
    lm3LoAT1bb_evBoxOk 2 ⟨169, 185, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_24 :
    lm3LoAT1bb_evBoxOk 2 ⟨185, 201, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_25 :
    lm3LoAT1bb_evBoxOk 2 ⟨201, 217, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_26 :
    lm3LoAT1bb_evBoxOk 2 ⟨217, 233, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_27 :
    lm3LoAT1bb_evBoxOk 2 ⟨233, 249, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_28 :
    lm3LoAT1bb_evBoxOk 2 ⟨249, 265, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_29 :
    lm3LoAT1bb_evBoxOk 2 ⟨265, 281, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_30 :
    lm3LoAT1bb_evBoxOk 2 ⟨281, 297, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev2_31 :
    lm3LoAT1bb_evBoxOk 2 ⟨297, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoAT1bb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_m11 lm3LoAT1bb_m12 lm3LoAT1bb_m22
      lm3LoAT1bb_m11Col lm3LoAT1bb_m12Col lm3LoAT1bb_m22Col
      lm3LoAT1bb_hsI lm3LoAT1bb_hσI lm3LoAT1bb_heI
      2 20 1 3 1 lm3LoAT1bb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev2_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_ev4_0 :
    lm3LoAT1bb_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_1 :
    lm3LoAT1bb_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_2 :
    lm3LoAT1bb_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_3 :
    lm3LoAT1bb_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_4 :
    lm3LoAT1bb_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_5 :
    lm3LoAT1bb_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_6 :
    lm3LoAT1bb_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_7 :
    lm3LoAT1bb_evBoxOk 4 ⟨27, 29, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_8 :
    lm3LoAT1bb_evBoxOk 4 ⟨29, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_9 :
    lm3LoAT1bb_evBoxOk 4 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_10 :
    lm3LoAT1bb_evBoxOk 4 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_11 :
    lm3LoAT1bb_evBoxOk 4 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_12 :
    lm3LoAT1bb_evBoxOk 4 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_13 :
    lm3LoAT1bb_evBoxOk 4 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_14 :
    lm3LoAT1bb_evBoxOk 4 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_15 :
    lm3LoAT1bb_evBoxOk 4 ⟨43, 45, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_16 :
    lm3LoAT1bb_evBoxOk 4 ⟨45, 49, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_17 :
    lm3LoAT1bb_evBoxOk 4 ⟨49, 53, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_18 :
    lm3LoAT1bb_evBoxOk 4 ⟨53, 57, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_19 :
    lm3LoAT1bb_evBoxOk 4 ⟨57, 61, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_20 :
    lm3LoAT1bb_evBoxOk 4 ⟨61, 65, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_21 :
    lm3LoAT1bb_evBoxOk 4 ⟨65, 69, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_22 :
    lm3LoAT1bb_evBoxOk 4 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_ev4_23 :
    lm3LoAT1bb_evBoxOk 4 ⟨73, 80, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm3LoAT1bb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_m11 lm3LoAT1bb_m12 lm3LoAT1bb_m22
      lm3LoAT1bb_m11Col lm3LoAT1bb_m12Col lm3LoAT1bb_m22Col
      lm3LoAT1bb_hsI lm3LoAT1bb_hσI lm3LoAT1bb_heI
      4 20 1 5 1 lm3LoAT1bb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_ev4_23 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
