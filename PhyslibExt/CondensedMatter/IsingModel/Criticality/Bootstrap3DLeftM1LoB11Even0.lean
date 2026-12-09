/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB11Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5030, 0.5060] x [0.7500, 0.8000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..12]` for `lm1LoB11` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB11_ev0_0 :
    lm1LoB11_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_1 :
    lm1LoB11_evBoxOk 0 ⟨25, 26, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_2 :
    lm1LoB11_evBoxOk 0 ⟨13, 14, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_3 :
    lm1LoB11_evBoxOk 0 ⟨14, 15, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_4 :
    lm1LoB11_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_5 :
    lm1LoB11_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_6 :
    lm1LoB11_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_7 :
    lm1LoB11_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_8 :
    lm1LoB11_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_9 :
    lm1LoB11_evBoxOk 0 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_10 :
    lm1LoB11_evBoxOk 0 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_11 :
    lm1LoB11_evBoxOk 0 ⟨22, 23, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_12 :
    lm1LoB11_evBoxOk 0 ⟨23, 25, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_13 :
    lm1LoB11_evBoxOk 0 ⟨25, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_14 :
    lm1LoB11_evBoxOk 0 ⟨27, 29, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_15 :
    lm1LoB11_evBoxOk 0 ⟨29, 31, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_16 :
    lm1LoB11_evBoxOk 0 ⟨31, 33, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_17 :
    lm1LoB11_evBoxOk 0 ⟨33, 35, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_18 :
    lm1LoB11_evBoxOk 0 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_19 :
    lm1LoB11_evBoxOk 0 ⟨37, 41, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_20 :
    lm1LoB11_evBoxOk 0 ⟨41, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_21 :
    lm1LoB11_evBoxOk 0 ⟨45, 49, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_22 :
    lm1LoB11_evBoxOk 0 ⟨49, 53, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_23 :
    lm1LoB11_evBoxOk 0 ⟨53, 57, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_24 :
    lm1LoB11_evBoxOk 0 ⟨57, 61, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_25 :
    lm1LoB11_evBoxOk 0 ⟨61, 69, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_26 :
    lm1LoB11_evBoxOk 0 ⟨138, 149, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev0_27 :
    lm1LoB11_evBoxOk 0 ⟨149, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB11_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB11_m11 lm1LoB11_m12 lm1LoB11_m22
      lm1LoB11_m11Col lm1LoB11_m12Col lm1LoB11_m22Col
      lm1LoB11_hsI lm1LoB11_hσI lm1LoB11_heI
      0 20 1 3 1 lm1LoB11_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev0_27 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB11_ev2_0 :
    lm1LoB11_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_1 :
    lm1LoB11_evBoxOk 2 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_2 :
    lm1LoB11_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_3 :
    lm1LoB11_evBoxOk 2 ⟨53, 55, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_4 :
    lm1LoB11_evBoxOk 2 ⟨55, 57, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_5 :
    lm1LoB11_evBoxOk 2 ⟨57, 61, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_6 :
    lm1LoB11_evBoxOk 2 ⟨61, 65, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_7 :
    lm1LoB11_evBoxOk 2 ⟨65, 69, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_8 :
    lm1LoB11_evBoxOk 2 ⟨69, 73, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_9 :
    lm1LoB11_evBoxOk 2 ⟨73, 77, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_10 :
    lm1LoB11_evBoxOk 2 ⟨77, 81, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_11 :
    lm1LoB11_evBoxOk 2 ⟨81, 85, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_12 :
    lm1LoB11_evBoxOk 2 ⟨85, 89, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_13 :
    lm1LoB11_evBoxOk 2 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_14 :
    lm1LoB11_evBoxOk 2 ⟨93, 97, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_15 :
    lm1LoB11_evBoxOk 2 ⟨97, 101, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_16 :
    lm1LoB11_evBoxOk 2 ⟨101, 105, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_17 :
    lm1LoB11_evBoxOk 2 ⟨105, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_18 :
    lm1LoB11_evBoxOk 2 ⟨113, 121, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_19 :
    lm1LoB11_evBoxOk 2 ⟨121, 129, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_20 :
    lm1LoB11_evBoxOk 2 ⟨129, 137, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_21 :
    lm1LoB11_evBoxOk 2 ⟨137, 145, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_22 :
    lm1LoB11_evBoxOk 2 ⟨145, 153, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_23 :
    lm1LoB11_evBoxOk 2 ⟨153, 169, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_24 :
    lm1LoB11_evBoxOk 2 ⟨169, 185, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_25 :
    lm1LoB11_evBoxOk 2 ⟨185, 201, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_26 :
    lm1LoB11_evBoxOk 2 ⟨201, 217, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_27 :
    lm1LoB11_evBoxOk 2 ⟨217, 233, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_28 :
    lm1LoB11_evBoxOk 2 ⟨233, 249, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_29 :
    lm1LoB11_evBoxOk 2 ⟨249, 281, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev2_30 :
    lm1LoB11_evBoxOk 2 ⟨281, 320, 16, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1LoB11_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB11_m11 lm1LoB11_m12 lm1LoB11_m22
      lm1LoB11_m11Col lm1LoB11_m12Col lm1LoB11_m22Col
      lm1LoB11_hsI lm1LoB11_hσI lm1LoB11_heI
      2 20 1 3 1 lm1LoB11_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev2_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB11_ev4_0 :
    lm1LoB11_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_1 :
    lm1LoB11_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_2 :
    lm1LoB11_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_3 :
    lm1LoB11_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_4 :
    lm1LoB11_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_5 :
    lm1LoB11_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_6 :
    lm1LoB11_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_7 :
    lm1LoB11_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_8 :
    lm1LoB11_evBoxOk 4 ⟨28, 29, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_9 :
    lm1LoB11_evBoxOk 4 ⟨29, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_10 :
    lm1LoB11_evBoxOk 4 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_11 :
    lm1LoB11_evBoxOk 4 ⟨33, 35, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_12 :
    lm1LoB11_evBoxOk 4 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_13 :
    lm1LoB11_evBoxOk 4 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_14 :
    lm1LoB11_evBoxOk 4 ⟨39, 43, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_15 :
    lm1LoB11_evBoxOk 4 ⟨43, 47, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_16 :
    lm1LoB11_evBoxOk 4 ⟨47, 51, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_17 :
    lm1LoB11_evBoxOk 4 ⟨51, 55, 4, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_18 :
    lm1LoB11_evBoxOk 4 ⟨55, 59, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_19 :
    lm1LoB11_evBoxOk 4 ⟨59, 63, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_20 :
    lm1LoB11_evBoxOk 4 ⟨63, 71, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev4_21 :
    lm1LoB11_evBoxOk 4 ⟨71, 80, 4, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1LoB11_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB11_m11 lm1LoB11_m12 lm1LoB11_m22
      lm1LoB11_m11Col lm1LoB11_m12Col lm1LoB11_m22Col
      lm1LoB11_hsI lm1LoB11_hσI lm1LoB11_heI
      4 20 1 5 1 lm1LoB11_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev4_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB11_ev6_0 :
    lm1LoB11_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_1 :
    lm1LoB11_evBoxOk 6 ⟨29, 31, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_2 :
    lm1LoB11_evBoxOk 6 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_3 :
    lm1LoB11_evBoxOk 6 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_4 :
    lm1LoB11_evBoxOk 6 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_5 :
    lm1LoB11_evBoxOk 6 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_6 :
    lm1LoB11_evBoxOk 6 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_7 :
    lm1LoB11_evBoxOk 6 ⟨41, 45, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_8 :
    lm1LoB11_evBoxOk 6 ⟨45, 49, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_9 :
    lm1LoB11_evBoxOk 6 ⟨49, 53, 4, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_10 :
    lm1LoB11_evBoxOk 6 ⟨53, 57, 4, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_11 :
    lm1LoB11_evBoxOk 6 ⟨57, 61, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_12 :
    lm1LoB11_evBoxOk 6 ⟨61, 65, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_13 :
    lm1LoB11_evBoxOk 6 ⟨65, 73, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev6_14 :
    lm1LoB11_evBoxOk 6 ⟨73, 80, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB11_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB11_m11 lm1LoB11_m12 lm1LoB11_m22
      lm1LoB11_m11Col lm1LoB11_m12Col lm1LoB11_m22Col
      lm1LoB11_hsI lm1LoB11_hσI lm1LoB11_heI
      6 20 1 7 1 lm1LoB11_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev6_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB11_ev8_0 :
    lm1LoB11_evBoxOk 8 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_1 :
    lm1LoB11_evBoxOk 8 ⟨19, 20, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_2 :
    lm1LoB11_evBoxOk 8 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_3 :
    lm1LoB11_evBoxOk 8 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_4 :
    lm1LoB11_evBoxOk 8 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_5 :
    lm1LoB11_evBoxOk 8 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_6 :
    lm1LoB11_evBoxOk 8 ⟨27, 29, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_7 :
    lm1LoB11_evBoxOk 8 ⟨29, 31, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_8 :
    lm1LoB11_evBoxOk 8 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_9 :
    lm1LoB11_evBoxOk 8 ⟨33, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev8_10 :
    lm1LoB11_evBoxOk 8 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB11_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB11_m11 lm1LoB11_m12 lm1LoB11_m22
      lm1LoB11_m11Col lm1LoB11_m12Col lm1LoB11_m22Col
      lm1LoB11_hsI lm1LoB11_hσI lm1LoB11_heI
      8 20 1 9 1 lm1LoB11_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev8_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB11_ev10_0 :
    lm1LoB11_evBoxOk 10 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev10_1 :
    lm1LoB11_evBoxOk 10 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev10_2 :
    lm1LoB11_evBoxOk 10 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev10_3 :
    lm1LoB11_evBoxOk 10 ⟨27, 29, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev10_4 :
    lm1LoB11_evBoxOk 10 ⟨29, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev10_5 :
    lm1LoB11_evBoxOk 10 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev10_6 :
    lm1LoB11_evBoxOk 10 ⟨33, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev10_7 :
    lm1LoB11_evBoxOk 10 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB11_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB11_m11 lm1LoB11_m12 lm1LoB11_m22
      lm1LoB11_m11Col lm1LoB11_m12Col lm1LoB11_m22Col
      lm1LoB11_hsI lm1LoB11_hσI lm1LoB11_heI
      10 20 1 11 1 lm1LoB11_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev10_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB11_ev12_0 :
    lm1LoB11_evBoxOk 12 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev12_1 :
    lm1LoB11_evBoxOk 12 ⟨14, 15, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev12_2 :
    lm1LoB11_evBoxOk 12 ⟨15, 16, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev12_3 :
    lm1LoB11_evBoxOk 12 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev12_4 :
    lm1LoB11_evBoxOk 12 ⟨17, 19, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB11_ev12_5 :
    lm1LoB11_evBoxOk 12 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB11_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB11_m11 lm1LoB11_m12 lm1LoB11_m22
      lm1LoB11_m11Col lm1LoB11_m12Col lm1LoB11_m22Col
      lm1LoB11_hsI lm1LoB11_hσI lm1LoB11_heI
      12 20 1 13 1 lm1LoB11_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB11_ev12_5 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
