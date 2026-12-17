/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5145, 0.5170] x [0.5200, 0.5350]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm6LoAR20` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAR20_ev0_0 :
    lm6LoAR20_evBoxOk 0 ⟨12, 13, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_1 :
    lm6LoAR20_evBoxOk 0 ⟨13, 14, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_2 :
    lm6LoAR20_evBoxOk 0 ⟨14, 15, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_3 :
    lm6LoAR20_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_4 :
    lm6LoAR20_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_5 :
    lm6LoAR20_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_6 :
    lm6LoAR20_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_7 :
    lm6LoAR20_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_8 :
    lm6LoAR20_evBoxOk 0 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_9 :
    lm6LoAR20_evBoxOk 0 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_10 :
    lm6LoAR20_evBoxOk 0 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_11 :
    lm6LoAR20_evBoxOk 0 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_12 :
    lm6LoAR20_evBoxOk 0 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_13 :
    lm6LoAR20_evBoxOk 0 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_14 :
    lm6LoAR20_evBoxOk 0 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_15 :
    lm6LoAR20_evBoxOk 0 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_16 :
    lm6LoAR20_evBoxOk 0 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_17 :
    lm6LoAR20_evBoxOk 0 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_18 :
    lm6LoAR20_evBoxOk 0 ⟨30, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_19 :
    lm6LoAR20_evBoxOk 0 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_20 :
    lm6LoAR20_evBoxOk 0 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_21 :
    lm6LoAR20_evBoxOk 0 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_22 :
    lm6LoAR20_evBoxOk 0 ⟨37, 39, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_23 :
    lm6LoAR20_evBoxOk 0 ⟨39, 41, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_24 :
    lm6LoAR20_evBoxOk 0 ⟨41, 45, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_25 :
    lm6LoAR20_evBoxOk 0 ⟨45, 49, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_26 :
    lm6LoAR20_evBoxOk 0 ⟨49, 53, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_27 :
    lm6LoAR20_evBoxOk 0 ⟨53, 57, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_28 :
    lm6LoAR20_evBoxOk 0 ⟨57, 61, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_29 :
    lm6LoAR20_evBoxOk 0 ⟨61, 69, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_30 :
    lm6LoAR20_evBoxOk 0 ⟨138, 149, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev0_31 :
    lm6LoAR20_evBoxOk 0 ⟨149, 160, 8, 1, 0, 0⟩ = true := by
  decide +kernel
theorem lm6LoAR20_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      0 20 1 3 1 lm6LoAR20_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev0_31 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
