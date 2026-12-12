/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05baCore

/-!
# Mixed Even Continuum Chunk 8 for `[0.501875, 0.5030] x [1.14475, 1.147375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..24]` for `lm1Cap05ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05ba_ev18_0 :
    lm1Cap05ba_evBoxOk 18 ⟨38, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_1 :
    lm1Cap05ba_evBoxOk 18 ⟨39, 40, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_2 :
    lm1Cap05ba_evBoxOk 18 ⟨40, 41, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_3 :
    lm1Cap05ba_evBoxOk 18 ⟨41, 42, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_4 :
    lm1Cap05ba_evBoxOk 18 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_5 :
    lm1Cap05ba_evBoxOk 18 ⟨43, 44, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_6 :
    lm1Cap05ba_evBoxOk 18 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_7 :
    lm1Cap05ba_evBoxOk 18 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_8 :
    lm1Cap05ba_evBoxOk 18 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_9 :
    lm1Cap05ba_evBoxOk 18 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_10 :
    lm1Cap05ba_evBoxOk 18 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_11 :
    lm1Cap05ba_evBoxOk 18 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_12 :
    lm1Cap05ba_evBoxOk 18 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_13 :
    lm1Cap05ba_evBoxOk 18 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_14 :
    lm1Cap05ba_evBoxOk 18 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_15 :
    lm1Cap05ba_evBoxOk 18 ⟨53, 54, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_16 :
    lm1Cap05ba_evBoxOk 18 ⟨54, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_17 :
    lm1Cap05ba_evBoxOk 18 ⟨55, 56, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_18 :
    lm1Cap05ba_evBoxOk 18 ⟨28, 29, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_19 :
    lm1Cap05ba_evBoxOk 18 ⟨29, 30, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_20 :
    lm1Cap05ba_evBoxOk 18 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_21 :
    lm1Cap05ba_evBoxOk 18 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_22 :
    lm1Cap05ba_evBoxOk 18 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_23 :
    lm1Cap05ba_evBoxOk 18 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_24 :
    lm1Cap05ba_evBoxOk 18 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_25 :
    lm1Cap05ba_evBoxOk 18 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_26 :
    lm1Cap05ba_evBoxOk 18 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_27 :
    lm1Cap05ba_evBoxOk 18 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_28 :
    lm1Cap05ba_evBoxOk 18 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev18_29 :
    lm1Cap05ba_evBoxOk 18 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      18 40 1 19 1 lm1Cap05ba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev18_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap05ba_ev20_0 :
    lm1Cap05ba_evBoxOk 20 ⟨21, 22, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_1 :
    lm1Cap05ba_evBoxOk 20 ⟨22, 23, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_2 :
    lm1Cap05ba_evBoxOk 20 ⟨23, 24, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_3 :
    lm1Cap05ba_evBoxOk 20 ⟨48, 49, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_4 :
    lm1Cap05ba_evBoxOk 20 ⟨49, 50, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_5 :
    lm1Cap05ba_evBoxOk 20 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_6 :
    lm1Cap05ba_evBoxOk 20 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_7 :
    lm1Cap05ba_evBoxOk 20 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_8 :
    lm1Cap05ba_evBoxOk 20 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_9 :
    lm1Cap05ba_evBoxOk 20 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_10 :
    lm1Cap05ba_evBoxOk 20 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_11 :
    lm1Cap05ba_evBoxOk 20 ⟨56, 57, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_12 :
    lm1Cap05ba_evBoxOk 20 ⟨57, 58, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_13 :
    lm1Cap05ba_evBoxOk 20 ⟨58, 59, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_14 :
    lm1Cap05ba_evBoxOk 20 ⟨59, 61, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_15 :
    lm1Cap05ba_evBoxOk 20 ⟨61, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_16 :
    lm1Cap05ba_evBoxOk 20 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_17 :
    lm1Cap05ba_evBoxOk 20 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_18 :
    lm1Cap05ba_evBoxOk 20 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_19 :
    lm1Cap05ba_evBoxOk 20 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_20 :
    lm1Cap05ba_evBoxOk 20 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_21 :
    lm1Cap05ba_evBoxOk 20 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_22 :
    lm1Cap05ba_evBoxOk 20 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev20_23 :
    lm1Cap05ba_evBoxOk 20 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      20 40 1 21 1 lm1Cap05ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev20_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap05ba_ev22_0 :
    lm1Cap05ba_evBoxOk 22 ⟨23, 24, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_1 :
    lm1Cap05ba_evBoxOk 22 ⟨24, 25, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_2 :
    lm1Cap05ba_evBoxOk 22 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_3 :
    lm1Cap05ba_evBoxOk 22 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_4 :
    lm1Cap05ba_evBoxOk 22 ⟨54, 55, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_5 :
    lm1Cap05ba_evBoxOk 22 ⟨55, 56, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_6 :
    lm1Cap05ba_evBoxOk 22 ⟨56, 57, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_7 :
    lm1Cap05ba_evBoxOk 22 ⟨57, 58, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_8 :
    lm1Cap05ba_evBoxOk 22 ⟨58, 59, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_9 :
    lm1Cap05ba_evBoxOk 22 ⟨59, 60, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_10 :
    lm1Cap05ba_evBoxOk 22 ⟨60, 61, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_11 :
    lm1Cap05ba_evBoxOk 22 ⟨61, 62, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_12 :
    lm1Cap05ba_evBoxOk 22 ⟨62, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_13 :
    lm1Cap05ba_evBoxOk 22 ⟨63, 65, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_14 :
    lm1Cap05ba_evBoxOk 22 ⟨65, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_15 :
    lm1Cap05ba_evBoxOk 22 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_16 :
    lm1Cap05ba_evBoxOk 22 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_17 :
    lm1Cap05ba_evBoxOk 22 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_18 :
    lm1Cap05ba_evBoxOk 22 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_19 :
    lm1Cap05ba_evBoxOk 22 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev22_20 :
    lm1Cap05ba_evBoxOk 22 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      22 40 1 23 1 lm1Cap05ba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev22_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap05ba_ev24_0 :
    lm1Cap05ba_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_1 :
    lm1Cap05ba_evBoxOk 24 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_2 :
    lm1Cap05ba_evBoxOk 24 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_3 :
    lm1Cap05ba_evBoxOk 24 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_4 :
    lm1Cap05ba_evBoxOk 24 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_5 :
    lm1Cap05ba_evBoxOk 24 ⟨30, 31, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_6 :
    lm1Cap05ba_evBoxOk 24 ⟨62, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_7 :
    lm1Cap05ba_evBoxOk 24 ⟨63, 64, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_8 :
    lm1Cap05ba_evBoxOk 24 ⟨64, 65, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_9 :
    lm1Cap05ba_evBoxOk 24 ⟨65, 67, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_10 :
    lm1Cap05ba_evBoxOk 24 ⟨67, 69, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_11 :
    lm1Cap05ba_evBoxOk 24 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_12 :
    lm1Cap05ba_evBoxOk 24 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_13 :
    lm1Cap05ba_evBoxOk 24 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_14 :
    lm1Cap05ba_evBoxOk 24 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_ev24_15 :
    lm1Cap05ba_evBoxOk 24 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_m11 lm1Cap05ba_m12 lm1Cap05ba_m22
      lm1Cap05ba_m11Col lm1Cap05ba_m12Col lm1Cap05ba_m22Col
      lm1Cap05ba_hsI lm1Cap05ba_hσI lm1Cap05ba_heI
      24 40 1 25 1 lm1Cap05ba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_ev24_15 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
