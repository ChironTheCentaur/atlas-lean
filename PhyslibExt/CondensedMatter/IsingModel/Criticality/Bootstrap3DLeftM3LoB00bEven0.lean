/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB00bCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5060, 0.5090] x [0.7250, 0.7500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..4]` for `lm3LoB00b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB00b_ev0_0 :
    lm3LoB00b_evBoxOk 0 ⟨24, 25, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_1 :
    lm3LoB00b_evBoxOk 0 ⟨25, 27, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_2 :
    lm3LoB00b_evBoxOk 0 ⟨27, 29, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_3 :
    lm3LoB00b_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_4 :
    lm3LoB00b_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_5 :
    lm3LoB00b_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_6 :
    lm3LoB00b_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_7 :
    lm3LoB00b_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_8 :
    lm3LoB00b_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_9 :
    lm3LoB00b_evBoxOk 0 ⟨41, 43, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_10 :
    lm3LoB00b_evBoxOk 0 ⟨43, 45, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_11 :
    lm3LoB00b_evBoxOk 0 ⟨45, 49, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_12 :
    lm3LoB00b_evBoxOk 0 ⟨49, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_13 :
    lm3LoB00b_evBoxOk 0 ⟨53, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_14 :
    lm3LoB00b_evBoxOk 0 ⟨57, 61, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_15 :
    lm3LoB00b_evBoxOk 0 ⟨61, 65, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_16 :
    lm3LoB00b_evBoxOk 0 ⟨65, 69, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_17 :
    lm3LoB00b_evBoxOk 0 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_18 :
    lm3LoB00b_evBoxOk 0 ⟨73, 77, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_19 :
    lm3LoB00b_evBoxOk 0 ⟨77, 81, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_20 :
    lm3LoB00b_evBoxOk 0 ⟨81, 89, 8, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_21 :
    lm3LoB00b_evBoxOk 0 ⟨89, 97, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_22 :
    lm3LoB00b_evBoxOk 0 ⟨97, 105, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_23 :
    lm3LoB00b_evBoxOk 0 ⟨105, 113, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_24 :
    lm3LoB00b_evBoxOk 0 ⟨113, 121, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_25 :
    lm3LoB00b_evBoxOk 0 ⟨121, 129, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_26 :
    lm3LoB00b_evBoxOk 0 ⟨129, 137, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_27 :
    lm3LoB00b_evBoxOk 0 ⟨137, 145, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_28 :
    lm3LoB00b_evBoxOk 0 ⟨290, 305, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev0_29 :
    lm3LoB00b_evBoxOk 0 ⟨305, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB00b_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB00b_m11 lm3LoB00b_m12 lm3LoB00b_m22
      lm3LoB00b_m11Col lm3LoB00b_m12Col lm3LoB00b_m22Col
      lm3LoB00b_hsI lm3LoB00b_hσI lm3LoB00b_heI
      0 20 1 3 1 lm3LoB00b_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev0_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB00b_ev2_0 :
    lm3LoB00b_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_1 :
    lm3LoB00b_evBoxOk 2 ⟨49, 51, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_2 :
    lm3LoB00b_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_3 :
    lm3LoB00b_evBoxOk 2 ⟨53, 57, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_4 :
    lm3LoB00b_evBoxOk 2 ⟨57, 61, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_5 :
    lm3LoB00b_evBoxOk 2 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_6 :
    lm3LoB00b_evBoxOk 2 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_7 :
    lm3LoB00b_evBoxOk 2 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_8 :
    lm3LoB00b_evBoxOk 2 ⟨73, 77, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_9 :
    lm3LoB00b_evBoxOk 2 ⟨77, 81, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_10 :
    lm3LoB00b_evBoxOk 2 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_11 :
    lm3LoB00b_evBoxOk 2 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_12 :
    lm3LoB00b_evBoxOk 2 ⟨89, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_13 :
    lm3LoB00b_evBoxOk 2 ⟨93, 97, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_14 :
    lm3LoB00b_evBoxOk 2 ⟨97, 101, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_15 :
    lm3LoB00b_evBoxOk 2 ⟨101, 109, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_16 :
    lm3LoB00b_evBoxOk 2 ⟨109, 117, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_17 :
    lm3LoB00b_evBoxOk 2 ⟨117, 125, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_18 :
    lm3LoB00b_evBoxOk 2 ⟨125, 133, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_19 :
    lm3LoB00b_evBoxOk 2 ⟨133, 141, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_20 :
    lm3LoB00b_evBoxOk 2 ⟨141, 149, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_21 :
    lm3LoB00b_evBoxOk 2 ⟨149, 157, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_22 :
    lm3LoB00b_evBoxOk 2 ⟨157, 165, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_23 :
    lm3LoB00b_evBoxOk 2 ⟨165, 173, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_24 :
    lm3LoB00b_evBoxOk 2 ⟨173, 189, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_25 :
    lm3LoB00b_evBoxOk 2 ⟨189, 205, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_26 :
    lm3LoB00b_evBoxOk 2 ⟨205, 221, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_27 :
    lm3LoB00b_evBoxOk 2 ⟨221, 237, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_28 :
    lm3LoB00b_evBoxOk 2 ⟨237, 253, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_29 :
    lm3LoB00b_evBoxOk 2 ⟨253, 269, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_30 :
    lm3LoB00b_evBoxOk 2 ⟨269, 285, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_31 :
    lm3LoB00b_evBoxOk 2 ⟨285, 301, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev2_32 :
    lm3LoB00b_evBoxOk 2 ⟨301, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB00b_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB00b_m11 lm3LoB00b_m12 lm3LoB00b_m22
      lm3LoB00b_m11Col lm3LoB00b_m12Col lm3LoB00b_m22Col
      lm3LoB00b_hsI lm3LoB00b_hσI lm3LoB00b_heI
      2 20 1 3 1 lm3LoB00b_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev2_32 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB00b_ev4_0 :
    lm3LoB00b_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_1 :
    lm3LoB00b_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_2 :
    lm3LoB00b_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_3 :
    lm3LoB00b_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_4 :
    lm3LoB00b_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_5 :
    lm3LoB00b_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_6 :
    lm3LoB00b_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_7 :
    lm3LoB00b_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_8 :
    lm3LoB00b_evBoxOk 4 ⟨14, 15, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_9 :
    lm3LoB00b_evBoxOk 4 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_10 :
    lm3LoB00b_evBoxOk 4 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_11 :
    lm3LoB00b_evBoxOk 4 ⟨17, 18, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_12 :
    lm3LoB00b_evBoxOk 4 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_13 :
    lm3LoB00b_evBoxOk 4 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_14 :
    lm3LoB00b_evBoxOk 4 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_15 :
    lm3LoB00b_evBoxOk 4 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_16 :
    lm3LoB00b_evBoxOk 4 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_17 :
    lm3LoB00b_evBoxOk 4 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_18 :
    lm3LoB00b_evBoxOk 4 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_19 :
    lm3LoB00b_evBoxOk 4 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_20 :
    lm3LoB00b_evBoxOk 4 ⟨29, 31, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_21 :
    lm3LoB00b_evBoxOk 4 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_22 :
    lm3LoB00b_evBoxOk 4 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_23 :
    lm3LoB00b_evBoxOk 4 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB00b_ev4_24 :
    lm3LoB00b_evBoxOk 4 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB00b_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB00b_m11 lm3LoB00b_m12 lm3LoB00b_m22
      lm3LoB00b_m11Col lm3LoB00b_m12Col lm3LoB00b_m22Col
      lm3LoB00b_hsI lm3LoB00b_hσI lm3LoB00b_heI
      4 20 1 5 1 lm3LoB00b_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB00b_ev4_24 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
