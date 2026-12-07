/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bbbCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5060, 0.5090] x [0.6906, 0.7000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..6]` for `lm3LoAT0bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAT0bbb_ev0_0 :
    lm3LoAT0bbb_evBoxOk 0 ⟨12, 13, 4, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_1 :
    lm3LoAT0bbb_evBoxOk 0 ⟨13, 14, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_2 :
    lm3LoAT0bbb_evBoxOk 0 ⟨14, 15, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_3 :
    lm3LoAT0bbb_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_4 :
    lm3LoAT0bbb_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_5 :
    lm3LoAT0bbb_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_6 :
    lm3LoAT0bbb_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_7 :
    lm3LoAT0bbb_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_8 :
    lm3LoAT0bbb_evBoxOk 0 ⟨20, 21, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_9 :
    lm3LoAT0bbb_evBoxOk 0 ⟨21, 23, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_10 :
    lm3LoAT0bbb_evBoxOk 0 ⟨23, 25, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_11 :
    lm3LoAT0bbb_evBoxOk 0 ⟨25, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_12 :
    lm3LoAT0bbb_evBoxOk 0 ⟨27, 29, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_13 :
    lm3LoAT0bbb_evBoxOk 0 ⟨29, 31, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_14 :
    lm3LoAT0bbb_evBoxOk 0 ⟨31, 33, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_15 :
    lm3LoAT0bbb_evBoxOk 0 ⟨33, 35, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_16 :
    lm3LoAT0bbb_evBoxOk 0 ⟨35, 37, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_17 :
    lm3LoAT0bbb_evBoxOk 0 ⟨37, 39, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_18 :
    lm3LoAT0bbb_evBoxOk 0 ⟨39, 41, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_19 :
    lm3LoAT0bbb_evBoxOk 0 ⟨41, 45, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_20 :
    lm3LoAT0bbb_evBoxOk 0 ⟨45, 49, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_21 :
    lm3LoAT0bbb_evBoxOk 0 ⟨49, 53, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_22 :
    lm3LoAT0bbb_evBoxOk 0 ⟨53, 57, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_23 :
    lm3LoAT0bbb_evBoxOk 0 ⟨57, 61, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_24 :
    lm3LoAT0bbb_evBoxOk 0 ⟨61, 65, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_25 :
    lm3LoAT0bbb_evBoxOk 0 ⟨65, 69, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_26 :
    lm3LoAT0bbb_evBoxOk 0 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev0_27 :
    lm3LoAT0bbb_evBoxOk 0 ⟨73, 80, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm3LoAT0bbb_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_m11 lm3LoAT0bbb_m12 lm3LoAT0bbb_m22
      lm3LoAT0bbb_m11Col lm3LoAT0bbb_m12Col lm3LoAT0bbb_m22Col
      lm3LoAT0bbb_hsI lm3LoAT0bbb_hσI lm3LoAT0bbb_heI
      0 20 1 3 1 lm3LoAT0bbb_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev0_27 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_ev2_0 :
    lm3LoAT0bbb_evBoxOk 2 ⟨24, 25, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_1 :
    lm3LoAT0bbb_evBoxOk 2 ⟨25, 26, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_2 :
    lm3LoAT0bbb_evBoxOk 2 ⟨13, 14, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_3 :
    lm3LoAT0bbb_evBoxOk 2 ⟨14, 15, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_4 :
    lm3LoAT0bbb_evBoxOk 2 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_5 :
    lm3LoAT0bbb_evBoxOk 2 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_6 :
    lm3LoAT0bbb_evBoxOk 2 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_7 :
    lm3LoAT0bbb_evBoxOk 2 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_8 :
    lm3LoAT0bbb_evBoxOk 2 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_9 :
    lm3LoAT0bbb_evBoxOk 2 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_10 :
    lm3LoAT0bbb_evBoxOk 2 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_11 :
    lm3LoAT0bbb_evBoxOk 2 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_12 :
    lm3LoAT0bbb_evBoxOk 2 ⟨23, 24, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_13 :
    lm3LoAT0bbb_evBoxOk 2 ⟨12, 13, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_14 :
    lm3LoAT0bbb_evBoxOk 2 ⟨13, 14, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_15 :
    lm3LoAT0bbb_evBoxOk 2 ⟨14, 15, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_16 :
    lm3LoAT0bbb_evBoxOk 2 ⟨15, 16, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_17 :
    lm3LoAT0bbb_evBoxOk 2 ⟨16, 17, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_18 :
    lm3LoAT0bbb_evBoxOk 2 ⟨17, 18, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_19 :
    lm3LoAT0bbb_evBoxOk 2 ⟨18, 19, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_20 :
    lm3LoAT0bbb_evBoxOk 2 ⟨19, 20, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_21 :
    lm3LoAT0bbb_evBoxOk 2 ⟨20, 21, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_22 :
    lm3LoAT0bbb_evBoxOk 2 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_23 :
    lm3LoAT0bbb_evBoxOk 2 ⟨23, 25, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_24 :
    lm3LoAT0bbb_evBoxOk 2 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_25 :
    lm3LoAT0bbb_evBoxOk 2 ⟨27, 29, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_26 :
    lm3LoAT0bbb_evBoxOk 2 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_27 :
    lm3LoAT0bbb_evBoxOk 2 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_28 :
    lm3LoAT0bbb_evBoxOk 2 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_29 :
    lm3LoAT0bbb_evBoxOk 2 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev2_30 :
    lm3LoAT0bbb_evBoxOk 2 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoAT0bbb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_m11 lm3LoAT0bbb_m12 lm3LoAT0bbb_m22
      lm3LoAT0bbb_m11Col lm3LoAT0bbb_m12Col lm3LoAT0bbb_m22Col
      lm3LoAT0bbb_hsI lm3LoAT0bbb_hσI lm3LoAT0bbb_heI
      2 20 1 3 1 lm3LoAT0bbb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev2_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_ev4_0 :
    lm3LoAT0bbb_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_1 :
    lm3LoAT0bbb_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_2 :
    lm3LoAT0bbb_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_3 :
    lm3LoAT0bbb_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_4 :
    lm3LoAT0bbb_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_5 :
    lm3LoAT0bbb_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_6 :
    lm3LoAT0bbb_evBoxOk 4 ⟨26, 27, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_7 :
    lm3LoAT0bbb_evBoxOk 4 ⟨27, 29, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_8 :
    lm3LoAT0bbb_evBoxOk 4 ⟨29, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_9 :
    lm3LoAT0bbb_evBoxOk 4 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_10 :
    lm3LoAT0bbb_evBoxOk 4 ⟨33, 35, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_11 :
    lm3LoAT0bbb_evBoxOk 4 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_12 :
    lm3LoAT0bbb_evBoxOk 4 ⟨37, 39, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_13 :
    lm3LoAT0bbb_evBoxOk 4 ⟨39, 41, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_14 :
    lm3LoAT0bbb_evBoxOk 4 ⟨41, 43, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_15 :
    lm3LoAT0bbb_evBoxOk 4 ⟨43, 45, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_16 :
    lm3LoAT0bbb_evBoxOk 4 ⟨45, 49, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_17 :
    lm3LoAT0bbb_evBoxOk 4 ⟨49, 53, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_18 :
    lm3LoAT0bbb_evBoxOk 4 ⟨53, 57, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_19 :
    lm3LoAT0bbb_evBoxOk 4 ⟨57, 61, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_20 :
    lm3LoAT0bbb_evBoxOk 4 ⟨61, 65, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_21 :
    lm3LoAT0bbb_evBoxOk 4 ⟨65, 69, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_22 :
    lm3LoAT0bbb_evBoxOk 4 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev4_23 :
    lm3LoAT0bbb_evBoxOk 4 ⟨73, 80, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm3LoAT0bbb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_m11 lm3LoAT0bbb_m12 lm3LoAT0bbb_m22
      lm3LoAT0bbb_m11Col lm3LoAT0bbb_m12Col lm3LoAT0bbb_m22Col
      lm3LoAT0bbb_hsI lm3LoAT0bbb_hσI lm3LoAT0bbb_heI
      4 20 1 5 1 lm3LoAT0bbb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev4_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_ev6_0 :
    lm3LoAT0bbb_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_1 :
    lm3LoAT0bbb_evBoxOk 6 ⟨29, 30, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_2 :
    lm3LoAT0bbb_evBoxOk 6 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_3 :
    lm3LoAT0bbb_evBoxOk 6 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_4 :
    lm3LoAT0bbb_evBoxOk 6 ⟨17, 18, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_5 :
    lm3LoAT0bbb_evBoxOk 6 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_6 :
    lm3LoAT0bbb_evBoxOk 6 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_7 :
    lm3LoAT0bbb_evBoxOk 6 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_8 :
    lm3LoAT0bbb_evBoxOk 6 ⟨21, 22, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_9 :
    lm3LoAT0bbb_evBoxOk 6 ⟨22, 23, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_10 :
    lm3LoAT0bbb_evBoxOk 6 ⟨23, 25, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_11 :
    lm3LoAT0bbb_evBoxOk 6 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_12 :
    lm3LoAT0bbb_evBoxOk 6 ⟨27, 29, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_13 :
    lm3LoAT0bbb_evBoxOk 6 ⟨29, 31, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_14 :
    lm3LoAT0bbb_evBoxOk 6 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_15 :
    lm3LoAT0bbb_evBoxOk 6 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_16 :
    lm3LoAT0bbb_evBoxOk 6 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_ev6_17 :
    lm3LoAT0bbb_evBoxOk 6 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoAT0bbb_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_m11 lm3LoAT0bbb_m12 lm3LoAT0bbb_m22
      lm3LoAT0bbb_m11Col lm3LoAT0bbb_m12Col lm3LoAT0bbb_m22Col
      lm3LoAT0bbb_hsI lm3LoAT0bbb_hσI lm3LoAT0bbb_heI
      6 20 1 7 1 lm3LoAT0bbb_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_ev6_17 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
