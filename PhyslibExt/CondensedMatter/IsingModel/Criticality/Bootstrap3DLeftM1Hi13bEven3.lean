/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5045, 0.5060] x [1.0450, 1.0900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..12]` for `lm1Hi13b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13b_ev6_0 :
    lm1Hi13b_evBoxOk 6 ⟨56, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_1 :
    lm1Hi13b_evBoxOk 6 ⟨57, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_2 :
    lm1Hi13b_evBoxOk 6 ⟨59, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_3 :
    lm1Hi13b_evBoxOk 6 ⟨61, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_4 :
    lm1Hi13b_evBoxOk 6 ⟨63, 65, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_5 :
    lm1Hi13b_evBoxOk 6 ⟨65, 69, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_6 :
    lm1Hi13b_evBoxOk 6 ⟨69, 73, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_7 :
    lm1Hi13b_evBoxOk 6 ⟨73, 77, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_8 :
    lm1Hi13b_evBoxOk 6 ⟨77, 81, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_9 :
    lm1Hi13b_evBoxOk 6 ⟨81, 85, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_10 :
    lm1Hi13b_evBoxOk 6 ⟨85, 89, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_11 :
    lm1Hi13b_evBoxOk 6 ⟨89, 93, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_12 :
    lm1Hi13b_evBoxOk 6 ⟨93, 97, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_13 :
    lm1Hi13b_evBoxOk 6 ⟨97, 101, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_14 :
    lm1Hi13b_evBoxOk 6 ⟨101, 105, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_15 :
    lm1Hi13b_evBoxOk 6 ⟨105, 113, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_16 :
    lm1Hi13b_evBoxOk 6 ⟨113, 121, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_17 :
    lm1Hi13b_evBoxOk 6 ⟨121, 129, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_18 :
    lm1Hi13b_evBoxOk 6 ⟨129, 137, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_19 :
    lm1Hi13b_evBoxOk 6 ⟨137, 145, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_20 :
    lm1Hi13b_evBoxOk 6 ⟨145, 153, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_21 :
    lm1Hi13b_evBoxOk 6 ⟨153, 161, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_22 :
    lm1Hi13b_evBoxOk 6 ⟨161, 177, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_23 :
    lm1Hi13b_evBoxOk 6 ⟨177, 193, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_24 :
    lm1Hi13b_evBoxOk 6 ⟨193, 209, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_25 :
    lm1Hi13b_evBoxOk 6 ⟨209, 225, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_26 :
    lm1Hi13b_evBoxOk 6 ⟨225, 241, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_27 :
    lm1Hi13b_evBoxOk 6 ⟨241, 257, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_28 :
    lm1Hi13b_evBoxOk 6 ⟨514, 545, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev6_29 :
    lm1Hi13b_evBoxOk 6 ⟨545, 576, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13b_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      lm1Hi13b_m11Col lm1Hi13b_m12Col lm1Hi13b_m22Col
      lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      6 36 1 7 1 lm1Hi13b_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev6_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_ev8_0 :
    lm1Hi13b_evBoxOk 8 ⟨36, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_1 :
    lm1Hi13b_evBoxOk 8 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_2 :
    lm1Hi13b_evBoxOk 8 ⟨39, 41, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_3 :
    lm1Hi13b_evBoxOk 8 ⟨41, 43, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_4 :
    lm1Hi13b_evBoxOk 8 ⟨43, 45, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_5 :
    lm1Hi13b_evBoxOk 8 ⟨45, 47, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_6 :
    lm1Hi13b_evBoxOk 8 ⟨47, 49, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_7 :
    lm1Hi13b_evBoxOk 8 ⟨49, 51, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_8 :
    lm1Hi13b_evBoxOk 8 ⟨51, 55, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_9 :
    lm1Hi13b_evBoxOk 8 ⟨55, 59, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_10 :
    lm1Hi13b_evBoxOk 8 ⟨59, 63, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_11 :
    lm1Hi13b_evBoxOk 8 ⟨63, 67, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_12 :
    lm1Hi13b_evBoxOk 8 ⟨67, 71, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_13 :
    lm1Hi13b_evBoxOk 8 ⟨71, 75, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_14 :
    lm1Hi13b_evBoxOk 8 ⟨75, 79, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_15 :
    lm1Hi13b_evBoxOk 8 ⟨79, 83, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_16 :
    lm1Hi13b_evBoxOk 8 ⟨83, 91, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_17 :
    lm1Hi13b_evBoxOk 8 ⟨91, 99, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_18 :
    lm1Hi13b_evBoxOk 8 ⟨99, 107, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_19 :
    lm1Hi13b_evBoxOk 8 ⟨107, 115, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_20 :
    lm1Hi13b_evBoxOk 8 ⟨115, 123, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_21 :
    lm1Hi13b_evBoxOk 8 ⟨123, 131, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev8_22 :
    lm1Hi13b_evBoxOk 8 ⟨131, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13b_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      lm1Hi13b_m11Col lm1Hi13b_m12Col lm1Hi13b_m22Col
      lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      8 36 1 9 1 lm1Hi13b_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev8_22 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_ev10_0 :
    lm1Hi13b_evBoxOk 10 ⟨22, 23, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_1 :
    lm1Hi13b_evBoxOk 10 ⟨23, 24, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_2 :
    lm1Hi13b_evBoxOk 10 ⟨24, 25, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_3 :
    lm1Hi13b_evBoxOk 10 ⟨25, 27, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_4 :
    lm1Hi13b_evBoxOk 10 ⟨27, 29, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_5 :
    lm1Hi13b_evBoxOk 10 ⟨29, 31, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_6 :
    lm1Hi13b_evBoxOk 10 ⟨31, 33, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_7 :
    lm1Hi13b_evBoxOk 10 ⟨33, 35, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_8 :
    lm1Hi13b_evBoxOk 10 ⟨35, 37, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_9 :
    lm1Hi13b_evBoxOk 10 ⟨37, 39, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_10 :
    lm1Hi13b_evBoxOk 10 ⟨39, 41, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_11 :
    lm1Hi13b_evBoxOk 10 ⟨41, 43, 2, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_12 :
    lm1Hi13b_evBoxOk 10 ⟨43, 47, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_13 :
    lm1Hi13b_evBoxOk 10 ⟨47, 51, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_14 :
    lm1Hi13b_evBoxOk 10 ⟨51, 55, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_15 :
    lm1Hi13b_evBoxOk 10 ⟨55, 59, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_16 :
    lm1Hi13b_evBoxOk 10 ⟨59, 63, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_17 :
    lm1Hi13b_evBoxOk 10 ⟨63, 67, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev10_18 :
    lm1Hi13b_evBoxOk 10 ⟨67, 72, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13b_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      lm1Hi13b_m11Col lm1Hi13b_m12Col lm1Hi13b_m22Col
      lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      10 36 1 11 1 lm1Hi13b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev10_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_ev12_0 :
    lm1Hi13b_evBoxOk 12 ⟨26, 27, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_1 :
    lm1Hi13b_evBoxOk 12 ⟨27, 29, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_2 :
    lm1Hi13b_evBoxOk 12 ⟨29, 31, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_3 :
    lm1Hi13b_evBoxOk 12 ⟨31, 33, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_4 :
    lm1Hi13b_evBoxOk 12 ⟨33, 35, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_5 :
    lm1Hi13b_evBoxOk 12 ⟨35, 37, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_6 :
    lm1Hi13b_evBoxOk 12 ⟨37, 39, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_7 :
    lm1Hi13b_evBoxOk 12 ⟨39, 41, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_8 :
    lm1Hi13b_evBoxOk 12 ⟨41, 43, 2, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_9 :
    lm1Hi13b_evBoxOk 12 ⟨43, 47, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_10 :
    lm1Hi13b_evBoxOk 12 ⟨47, 51, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_11 :
    lm1Hi13b_evBoxOk 12 ⟨51, 55, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_12 :
    lm1Hi13b_evBoxOk 12 ⟨55, 59, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_13 :
    lm1Hi13b_evBoxOk 12 ⟨59, 63, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_14 :
    lm1Hi13b_evBoxOk 12 ⟨63, 67, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_ev12_15 :
    lm1Hi13b_evBoxOk 12 ⟨67, 72, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13b_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_m11 lm1Hi13b_m12 lm1Hi13b_m22
      lm1Hi13b_m11Col lm1Hi13b_m12Col lm1Hi13b_m22Col
      lm1Hi13b_hsI lm1Hi13b_hσI lm1Hi13b_heI
      12 36 1 13 1 lm1Hi13b_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_ev12_15 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
