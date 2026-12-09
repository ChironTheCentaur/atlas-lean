/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB12Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5090, 0.5120] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm3LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB12_ev0_0 :
    lm3LoB12_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_1 :
    lm3LoB12_evBoxOk 0 ⟨25, 26, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_2 :
    lm3LoB12_evBoxOk 0 ⟨13, 14, 4, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_3 :
    lm3LoB12_evBoxOk 0 ⟨14, 15, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_4 :
    lm3LoB12_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_5 :
    lm3LoB12_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_6 :
    lm3LoB12_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_7 :
    lm3LoB12_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_8 :
    lm3LoB12_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_9 :
    lm3LoB12_evBoxOk 0 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_10 :
    lm3LoB12_evBoxOk 0 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_11 :
    lm3LoB12_evBoxOk 0 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_12 :
    lm3LoB12_evBoxOk 0 ⟨23, 24, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_13 :
    lm3LoB12_evBoxOk 0 ⟨12, 13, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_14 :
    lm3LoB12_evBoxOk 0 ⟨13, 14, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_15 :
    lm3LoB12_evBoxOk 0 ⟨14, 15, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_16 :
    lm3LoB12_evBoxOk 0 ⟨15, 16, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_17 :
    lm3LoB12_evBoxOk 0 ⟨16, 17, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_18 :
    lm3LoB12_evBoxOk 0 ⟨17, 18, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_19 :
    lm3LoB12_evBoxOk 0 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_20 :
    lm3LoB12_evBoxOk 0 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_21 :
    lm3LoB12_evBoxOk 0 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_22 :
    lm3LoB12_evBoxOk 0 ⟨21, 23, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_23 :
    lm3LoB12_evBoxOk 0 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_24 :
    lm3LoB12_evBoxOk 0 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_25 :
    lm3LoB12_evBoxOk 0 ⟨27, 29, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_26 :
    lm3LoB12_evBoxOk 0 ⟨29, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_27 :
    lm3LoB12_evBoxOk 0 ⟨31, 33, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_28 :
    lm3LoB12_evBoxOk 0 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_29 :
    lm3LoB12_evBoxOk 0 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev0_30 :
    lm3LoB12_evBoxOk 0 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm3LoB12_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB12_m11 lm3LoB12_m12 lm3LoB12_m22
      lm3LoB12_m11Col lm3LoB12_m12Col lm3LoB12_m22Col
      lm3LoB12_hsI lm3LoB12_hσI lm3LoB12_heI
      0 20 1 3 1 lm3LoB12_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev0_30 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
