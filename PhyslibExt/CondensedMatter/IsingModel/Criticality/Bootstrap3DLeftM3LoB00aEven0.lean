/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB00aCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5060, 0.5090] x [0.7000, 0.7250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..4]` for `lm3LoB00a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB00a_ev0_0 :
    lm3LoB00a_evBoxOk 0 ⟨24, 25, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_1 :
    lm3LoB00a_evBoxOk 0 ⟨25, 27, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_2 :
    lm3LoB00a_evBoxOk 0 ⟨27, 29, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_3 :
    lm3LoB00a_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_4 :
    lm3LoB00a_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_5 :
    lm3LoB00a_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_6 :
    lm3LoB00a_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_7 :
    lm3LoB00a_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_8 :
    lm3LoB00a_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_9 :
    lm3LoB00a_evBoxOk 0 ⟨41, 43, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_10 :
    lm3LoB00a_evBoxOk 0 ⟨43, 47, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_11 :
    lm3LoB00a_evBoxOk 0 ⟨47, 51, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_12 :
    lm3LoB00a_evBoxOk 0 ⟨51, 55, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_13 :
    lm3LoB00a_evBoxOk 0 ⟨55, 59, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_14 :
    lm3LoB00a_evBoxOk 0 ⟨59, 63, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_15 :
    lm3LoB00a_evBoxOk 0 ⟨63, 67, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_16 :
    lm3LoB00a_evBoxOk 0 ⟨67, 71, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_17 :
    lm3LoB00a_evBoxOk 0 ⟨71, 75, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_18 :
    lm3LoB00a_evBoxOk 0 ⟨75, 79, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_19 :
    lm3LoB00a_evBoxOk 0 ⟨79, 83, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_20 :
    lm3LoB00a_evBoxOk 0 ⟨83, 91, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_21 :
    lm3LoB00a_evBoxOk 0 ⟨91, 99, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_22 :
    lm3LoB00a_evBoxOk 0 ⟨99, 107, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_23 :
    lm3LoB00a_evBoxOk 0 ⟨107, 115, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_24 :
    lm3LoB00a_evBoxOk 0 ⟨115, 123, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_25 :
    lm3LoB00a_evBoxOk 0 ⟨123, 131, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_26 :
    lm3LoB00a_evBoxOk 0 ⟨131, 139, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_27 :
    lm3LoB00a_evBoxOk 0 ⟨139, 147, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev0_28 :
    lm3LoB00a_evBoxOk 0 ⟨147, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB00a_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB00a_m11 lm3LoB00a_m12 lm3LoB00a_m22
      lm3LoB00a_m11Col lm3LoB00a_m12Col lm3LoB00a_m22Col
      lm3LoB00a_hsI lm3LoB00a_hσI lm3LoB00a_heI
      0 20 1 3 1 lm3LoB00a_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev0_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB00a_ev2_0 :
    lm3LoB00a_evBoxOk 2 ⟨24, 25, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_1 :
    lm3LoB00a_evBoxOk 2 ⟨25, 26, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_2 :
    lm3LoB00a_evBoxOk 2 ⟨13, 14, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_3 :
    lm3LoB00a_evBoxOk 2 ⟨14, 15, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_4 :
    lm3LoB00a_evBoxOk 2 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_5 :
    lm3LoB00a_evBoxOk 2 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_6 :
    lm3LoB00a_evBoxOk 2 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_7 :
    lm3LoB00a_evBoxOk 2 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_8 :
    lm3LoB00a_evBoxOk 2 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_9 :
    lm3LoB00a_evBoxOk 2 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_10 :
    lm3LoB00a_evBoxOk 2 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_11 :
    lm3LoB00a_evBoxOk 2 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_12 :
    lm3LoB00a_evBoxOk 2 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_13 :
    lm3LoB00a_evBoxOk 2 ⟨24, 25, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_14 :
    lm3LoB00a_evBoxOk 2 ⟨25, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_15 :
    lm3LoB00a_evBoxOk 2 ⟨27, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_16 :
    lm3LoB00a_evBoxOk 2 ⟨29, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_17 :
    lm3LoB00a_evBoxOk 2 ⟨31, 33, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_18 :
    lm3LoB00a_evBoxOk 2 ⟨33, 35, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_19 :
    lm3LoB00a_evBoxOk 2 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_20 :
    lm3LoB00a_evBoxOk 2 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_21 :
    lm3LoB00a_evBoxOk 2 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_22 :
    lm3LoB00a_evBoxOk 2 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_23 :
    lm3LoB00a_evBoxOk 2 ⟨43, 47, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_24 :
    lm3LoB00a_evBoxOk 2 ⟨47, 51, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_25 :
    lm3LoB00a_evBoxOk 2 ⟨51, 55, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_26 :
    lm3LoB00a_evBoxOk 2 ⟨55, 59, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_27 :
    lm3LoB00a_evBoxOk 2 ⟨59, 63, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_28 :
    lm3LoB00a_evBoxOk 2 ⟨63, 67, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_29 :
    lm3LoB00a_evBoxOk 2 ⟨67, 71, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_30 :
    lm3LoB00a_evBoxOk 2 ⟨71, 75, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev2_31 :
    lm3LoB00a_evBoxOk 2 ⟨75, 80, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB00a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB00a_m11 lm3LoB00a_m12 lm3LoB00a_m22
      lm3LoB00a_m11Col lm3LoB00a_m12Col lm3LoB00a_m22Col
      lm3LoB00a_hsI lm3LoB00a_hσI lm3LoB00a_heI
      2 20 1 3 1 lm3LoB00a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev2_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB00a_ev4_0 :
    lm3LoB00a_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_1 :
    lm3LoB00a_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_2 :
    lm3LoB00a_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_3 :
    lm3LoB00a_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_4 :
    lm3LoB00a_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_5 :
    lm3LoB00a_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_6 :
    lm3LoB00a_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_7 :
    lm3LoB00a_evBoxOk 4 ⟨27, 28, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_8 :
    lm3LoB00a_evBoxOk 4 ⟨14, 15, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_9 :
    lm3LoB00a_evBoxOk 4 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_10 :
    lm3LoB00a_evBoxOk 4 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_11 :
    lm3LoB00a_evBoxOk 4 ⟨17, 18, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_12 :
    lm3LoB00a_evBoxOk 4 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_13 :
    lm3LoB00a_evBoxOk 4 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_14 :
    lm3LoB00a_evBoxOk 4 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_15 :
    lm3LoB00a_evBoxOk 4 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_16 :
    lm3LoB00a_evBoxOk 4 ⟨11, 12, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_17 :
    lm3LoB00a_evBoxOk 4 ⟨12, 13, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_18 :
    lm3LoB00a_evBoxOk 4 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_19 :
    lm3LoB00a_evBoxOk 4 ⟨14, 15, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_20 :
    lm3LoB00a_evBoxOk 4 ⟨15, 16, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_21 :
    lm3LoB00a_evBoxOk 4 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_22 :
    lm3LoB00a_evBoxOk 4 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_23 :
    lm3LoB00a_evBoxOk 4 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00a_ev4_24 :
    lm3LoB00a_evBoxOk 4 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB00a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB00a_m11 lm3LoB00a_m12 lm3LoB00a_m22
      lm3LoB00a_m11Col lm3LoB00a_m12Col lm3LoB00a_m22Col
      lm3LoB00a_hsI lm3LoB00a_hσI lm3LoB00a_heI
      4 20 1 5 1 lm3LoB00a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00a_ev4_24 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
