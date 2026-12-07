/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB10aCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5030, 0.5060] x [0.7000, 0.7250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..6]` for `lm1LoB10a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB10a_ev0_0 :
    lm1LoB10a_evBoxOk 0 ⟨24, 25, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_1 :
    lm1LoB10a_evBoxOk 0 ⟨25, 27, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_2 :
    lm1LoB10a_evBoxOk 0 ⟨27, 29, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_3 :
    lm1LoB10a_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_4 :
    lm1LoB10a_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_5 :
    lm1LoB10a_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_6 :
    lm1LoB10a_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_7 :
    lm1LoB10a_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_8 :
    lm1LoB10a_evBoxOk 0 ⟨39, 41, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_9 :
    lm1LoB10a_evBoxOk 0 ⟨41, 43, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_10 :
    lm1LoB10a_evBoxOk 0 ⟨43, 47, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_11 :
    lm1LoB10a_evBoxOk 0 ⟨47, 51, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_12 :
    lm1LoB10a_evBoxOk 0 ⟨51, 55, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_13 :
    lm1LoB10a_evBoxOk 0 ⟨55, 59, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_14 :
    lm1LoB10a_evBoxOk 0 ⟨59, 63, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_15 :
    lm1LoB10a_evBoxOk 0 ⟨63, 67, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_16 :
    lm1LoB10a_evBoxOk 0 ⟨67, 71, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_17 :
    lm1LoB10a_evBoxOk 0 ⟨71, 79, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_18 :
    lm1LoB10a_evBoxOk 0 ⟨79, 87, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_19 :
    lm1LoB10a_evBoxOk 0 ⟨87, 95, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_20 :
    lm1LoB10a_evBoxOk 0 ⟨95, 103, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_21 :
    lm1LoB10a_evBoxOk 0 ⟨103, 111, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_22 :
    lm1LoB10a_evBoxOk 0 ⟨111, 119, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_23 :
    lm1LoB10a_evBoxOk 0 ⟨119, 135, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_24 :
    lm1LoB10a_evBoxOk 0 ⟨270, 295, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev0_25 :
    lm1LoB10a_evBoxOk 0 ⟨295, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB10a_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB10a_m11 lm1LoB10a_m12 lm1LoB10a_m22
      lm1LoB10a_m11Col lm1LoB10a_m12Col lm1LoB10a_m22Col
      lm1LoB10a_hsI lm1LoB10a_hσI lm1LoB10a_heI
      0 20 1 3 1 lm1LoB10a_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev0_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB10a_ev2_0 :
    lm1LoB10a_evBoxOk 2 ⟨96, 97, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_1 :
    lm1LoB10a_evBoxOk 2 ⟨97, 99, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_2 :
    lm1LoB10a_evBoxOk 2 ⟨99, 103, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_3 :
    lm1LoB10a_evBoxOk 2 ⟨103, 107, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_4 :
    lm1LoB10a_evBoxOk 2 ⟨107, 115, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_5 :
    lm1LoB10a_evBoxOk 2 ⟨115, 123, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_6 :
    lm1LoB10a_evBoxOk 2 ⟨123, 131, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_7 :
    lm1LoB10a_evBoxOk 2 ⟨131, 139, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_8 :
    lm1LoB10a_evBoxOk 2 ⟨139, 147, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_9 :
    lm1LoB10a_evBoxOk 2 ⟨147, 155, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_10 :
    lm1LoB10a_evBoxOk 2 ⟨155, 163, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_11 :
    lm1LoB10a_evBoxOk 2 ⟨163, 171, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_12 :
    lm1LoB10a_evBoxOk 2 ⟨171, 179, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_13 :
    lm1LoB10a_evBoxOk 2 ⟨179, 187, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_14 :
    lm1LoB10a_evBoxOk 2 ⟨187, 195, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_15 :
    lm1LoB10a_evBoxOk 2 ⟨195, 211, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_16 :
    lm1LoB10a_evBoxOk 2 ⟨211, 227, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_17 :
    lm1LoB10a_evBoxOk 2 ⟨227, 243, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_18 :
    lm1LoB10a_evBoxOk 2 ⟨243, 259, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_19 :
    lm1LoB10a_evBoxOk 2 ⟨259, 275, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_20 :
    lm1LoB10a_evBoxOk 2 ⟨275, 291, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_21 :
    lm1LoB10a_evBoxOk 2 ⟨291, 323, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_22 :
    lm1LoB10a_evBoxOk 2 ⟨323, 355, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_23 :
    lm1LoB10a_evBoxOk 2 ⟨355, 387, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_24 :
    lm1LoB10a_evBoxOk 2 ⟨387, 419, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_25 :
    lm1LoB10a_evBoxOk 2 ⟨419, 451, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_26 :
    lm1LoB10a_evBoxOk 2 ⟨451, 483, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_27 :
    lm1LoB10a_evBoxOk 2 ⟨483, 547, 32, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_28 :
    lm1LoB10a_evBoxOk 2 ⟨1094, 1187, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev2_29 :
    lm1LoB10a_evBoxOk 2 ⟨1187, 1280, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB10a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB10a_m11 lm1LoB10a_m12 lm1LoB10a_m22
      lm1LoB10a_m11Col lm1LoB10a_m12Col lm1LoB10a_m22Col
      lm1LoB10a_hsI lm1LoB10a_hσI lm1LoB10a_heI
      2 20 1 3 1 lm1LoB10a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev2_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB10a_ev4_0 :
    lm1LoB10a_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_1 :
    lm1LoB10a_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_2 :
    lm1LoB10a_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_3 :
    lm1LoB10a_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_4 :
    lm1LoB10a_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_5 :
    lm1LoB10a_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_6 :
    lm1LoB10a_evBoxOk 4 ⟨26, 27, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_7 :
    lm1LoB10a_evBoxOk 4 ⟨27, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_8 :
    lm1LoB10a_evBoxOk 4 ⟨29, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_9 :
    lm1LoB10a_evBoxOk 4 ⟨31, 33, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_10 :
    lm1LoB10a_evBoxOk 4 ⟨33, 35, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_11 :
    lm1LoB10a_evBoxOk 4 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_12 :
    lm1LoB10a_evBoxOk 4 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_13 :
    lm1LoB10a_evBoxOk 4 ⟨39, 43, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_14 :
    lm1LoB10a_evBoxOk 4 ⟨43, 47, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_15 :
    lm1LoB10a_evBoxOk 4 ⟨47, 51, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_16 :
    lm1LoB10a_evBoxOk 4 ⟨51, 55, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_17 :
    lm1LoB10a_evBoxOk 4 ⟨55, 59, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_18 :
    lm1LoB10a_evBoxOk 4 ⟨59, 63, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_19 :
    lm1LoB10a_evBoxOk 4 ⟨63, 71, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev4_20 :
    lm1LoB10a_evBoxOk 4 ⟨71, 80, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1LoB10a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB10a_m11 lm1LoB10a_m12 lm1LoB10a_m22
      lm1LoB10a_m11Col lm1LoB10a_m12Col lm1LoB10a_m22Col
      lm1LoB10a_hsI lm1LoB10a_hσI lm1LoB10a_heI
      4 20 1 5 1 lm1LoB10a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev4_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB10a_ev6_0 :
    lm1LoB10a_evBoxOk 6 ⟨28, 29, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_1 :
    lm1LoB10a_evBoxOk 6 ⟨29, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_2 :
    lm1LoB10a_evBoxOk 6 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_3 :
    lm1LoB10a_evBoxOk 6 ⟨33, 35, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_4 :
    lm1LoB10a_evBoxOk 6 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_5 :
    lm1LoB10a_evBoxOk 6 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_6 :
    lm1LoB10a_evBoxOk 6 ⟨39, 43, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_7 :
    lm1LoB10a_evBoxOk 6 ⟨43, 47, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_8 :
    lm1LoB10a_evBoxOk 6 ⟨47, 51, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_9 :
    lm1LoB10a_evBoxOk 6 ⟨51, 55, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_10 :
    lm1LoB10a_evBoxOk 6 ⟨55, 59, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_11 :
    lm1LoB10a_evBoxOk 6 ⟨59, 63, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_12 :
    lm1LoB10a_evBoxOk 6 ⟨63, 71, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB10a_ev6_13 :
    lm1LoB10a_evBoxOk 6 ⟨71, 80, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1LoB10a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB10a_m11 lm1LoB10a_m12 lm1LoB10a_m22
      lm1LoB10a_m11Col lm1LoB10a_m12Col lm1LoB10a_m22Col
      lm1LoB10a_hsI lm1LoB10a_hσI lm1LoB10a_heI
      6 20 1 7 1 lm1LoB10a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB10a_ev6_13 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
