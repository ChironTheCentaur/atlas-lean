/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM213Core

/-!
# Mixed Even Continuum Chunk 10 for `[0.5045, 0.5060] x [1.1275, 1.1400]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..22]` for `lm213` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm213_ev20_0 :
    lm213_evBoxOk 20 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_1 :
    lm213_evBoxOk 20 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_2 :
    lm213_evBoxOk 20 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_3 :
    lm213_evBoxOk 20 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_4 :
    lm213_evBoxOk 20 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_5 :
    lm213_evBoxOk 20 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_6 :
    lm213_evBoxOk 20 ⟨48, 49, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_7 :
    lm213_evBoxOk 20 ⟨49, 50, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_8 :
    lm213_evBoxOk 20 ⟨50, 51, 2, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_9 :
    lm213_evBoxOk 20 ⟨51, 52, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_10 :
    lm213_evBoxOk 20 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_11 :
    lm213_evBoxOk 20 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_12 :
    lm213_evBoxOk 20 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_13 :
    lm213_evBoxOk 20 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_14 :
    lm213_evBoxOk 20 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_15 :
    lm213_evBoxOk 20 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_16 :
    lm213_evBoxOk 20 ⟨29, 30, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_17 :
    lm213_evBoxOk 20 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_18 :
    lm213_evBoxOk 20 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_19 :
    lm213_evBoxOk 20 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_20 :
    lm213_evBoxOk 20 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_21 :
    lm213_evBoxOk 20 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev20_22 :
    lm213_evBoxOk 20 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev20_23 :
    lm213_evBoxOk 20 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev20_24 :
    lm213_evBoxOk 20 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev20_25 :
    lm213_evBoxOk 20 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev20_26 :
    lm213_evBoxOk 20 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm213_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm213_m11 lm213_m12 lm213_m22
      lm213_m11Col lm213_m12Col lm213_m22Col
      lm213_hsI lm213_hσI lm213_heI
      20 40 1 21 1 lm213_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev20_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm213_ev22_0 :
    lm213_evBoxOk 22 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_1 :
    lm213_evBoxOk 22 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_2 :
    lm213_evBoxOk 22 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_3 :
    lm213_evBoxOk 22 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_4 :
    lm213_evBoxOk 22 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_5 :
    lm213_evBoxOk 22 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_6 :
    lm213_evBoxOk 22 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_7 :
    lm213_evBoxOk 22 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_8 :
    lm213_evBoxOk 22 ⟨54, 55, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_9 :
    lm213_evBoxOk 22 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_10 :
    lm213_evBoxOk 22 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_11 :
    lm213_evBoxOk 22 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_12 :
    lm213_evBoxOk 22 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_13 :
    lm213_evBoxOk 22 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_14 :
    lm213_evBoxOk 22 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_15 :
    lm213_evBoxOk 22 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_16 :
    lm213_evBoxOk 22 ⟨31, 32, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_17 :
    lm213_evBoxOk 22 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_18 :
    lm213_evBoxOk 22 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_19 :
    lm213_evBoxOk 22 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_20 :
    lm213_evBoxOk 22 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev22_21 :
    lm213_evBoxOk 22 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev22_22 :
    lm213_evBoxOk 22 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev22_23 :
    lm213_evBoxOk 22 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev22_24 :
    lm213_evBoxOk 22 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm213_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm213_m11 lm213_m12 lm213_m22
      lm213_m11Col lm213_m12Col lm213_m22Col
      lm213_hsI lm213_hσI lm213_heI
      22 40 1 23 1 lm213_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev22_24 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
