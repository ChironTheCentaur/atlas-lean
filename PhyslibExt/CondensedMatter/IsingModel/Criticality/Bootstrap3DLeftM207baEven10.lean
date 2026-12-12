/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207baCore

/-!
# Mixed Even Continuum Chunk 10 for `[0.5030, 0.5045] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [22..24]` for `lm207ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207ba_ev22_0 :
    lm207ba_evBoxOk 22 ⟨46, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_1 :
    lm207ba_evBoxOk 22 ⟨47, 48, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_2 :
    lm207ba_evBoxOk 22 ⟨48, 49, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_3 :
    lm207ba_evBoxOk 22 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_4 :
    lm207ba_evBoxOk 22 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_5 :
    lm207ba_evBoxOk 22 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_6 :
    lm207ba_evBoxOk 22 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_7 :
    lm207ba_evBoxOk 22 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_8 :
    lm207ba_evBoxOk 22 ⟨54, 55, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_9 :
    lm207ba_evBoxOk 22 ⟨55, 56, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_10 :
    lm207ba_evBoxOk 22 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_11 :
    lm207ba_evBoxOk 22 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_12 :
    lm207ba_evBoxOk 22 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_13 :
    lm207ba_evBoxOk 22 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_14 :
    lm207ba_evBoxOk 22 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_15 :
    lm207ba_evBoxOk 22 ⟨61, 62, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_16 :
    lm207ba_evBoxOk 22 ⟨31, 32, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_17 :
    lm207ba_evBoxOk 22 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_18 :
    lm207ba_evBoxOk 22 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_19 :
    lm207ba_evBoxOk 22 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_20 :
    lm207ba_evBoxOk 22 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_21 :
    lm207ba_evBoxOk 22 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_22 :
    lm207ba_evBoxOk 22 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_23 :
    lm207ba_evBoxOk 22 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev22_24 :
    lm207ba_evBoxOk 22 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm207ba_ev22_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_m11 lm207ba_m12 lm207ba_m22
      lm207ba_m11Col lm207ba_m12Col lm207ba_m22Col
      lm207ba_hsI lm207ba_hσI lm207ba_heI
      22 40 1 23 1 lm207ba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev22_24 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm207ba_ev24_0 :
    lm207ba_evBoxOk 24 ⟨25, 26, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_1 :
    lm207ba_evBoxOk 24 ⟨26, 27, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_2 :
    lm207ba_evBoxOk 24 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_3 :
    lm207ba_evBoxOk 24 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_4 :
    lm207ba_evBoxOk 24 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_5 :
    lm207ba_evBoxOk 24 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_6 :
    lm207ba_evBoxOk 24 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_7 :
    lm207ba_evBoxOk 24 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_8 :
    lm207ba_evBoxOk 24 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_9 :
    lm207ba_evBoxOk 24 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_10 :
    lm207ba_evBoxOk 24 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_11 :
    lm207ba_evBoxOk 24 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_12 :
    lm207ba_evBoxOk 24 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_13 :
    lm207ba_evBoxOk 24 ⟨65, 66, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_14 :
    lm207ba_evBoxOk 24 ⟨33, 34, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_15 :
    lm207ba_evBoxOk 24 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_16 :
    lm207ba_evBoxOk 24 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_17 :
    lm207ba_evBoxOk 24 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_18 :
    lm207ba_evBoxOk 24 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_19 :
    lm207ba_evBoxOk 24 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev24_20 :
    lm207ba_evBoxOk 24 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm207ba_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_m11 lm207ba_m12 lm207ba_m22
      lm207ba_m11Col lm207ba_m12Col lm207ba_m22Col
      lm207ba_hsI lm207ba_hσI lm207ba_heI
      24 40 1 25 1 lm207ba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev24_20 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
