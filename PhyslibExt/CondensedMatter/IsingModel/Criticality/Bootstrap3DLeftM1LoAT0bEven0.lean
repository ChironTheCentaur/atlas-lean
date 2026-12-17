/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT0bCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5000, 0.5030] x [0.6625, 0.7000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm1LoAT0b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoAT0b_ev0_0 :
    lm1LoAT0b_evBoxOk 0 ⟨48, 49, 16, 6, 6, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_1 :
    lm1LoAT0b_evBoxOk 0 ⟨49, 51, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_2 :
    lm1LoAT0b_evBoxOk 0 ⟨51, 53, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_3 :
    lm1LoAT0b_evBoxOk 0 ⟨53, 57, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_4 :
    lm1LoAT0b_evBoxOk 0 ⟨57, 61, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_5 :
    lm1LoAT0b_evBoxOk 0 ⟨61, 65, 16, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_6 :
    lm1LoAT0b_evBoxOk 0 ⟨65, 66, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_7 :
    lm1LoAT0b_evBoxOk 0 ⟨132, 133, 32, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_8 :
    lm1LoAT0b_evBoxOk 0 ⟨266, 267, 64, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_9 :
    lm1LoAT0b_evBoxOk 0 ⟨267, 269, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_10 :
    lm1LoAT0b_evBoxOk 0 ⟨269, 273, 64, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_11 :
    lm1LoAT0b_evBoxOk 0 ⟨273, 277, 64, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_12 :
    lm1LoAT0b_evBoxOk 0 ⟨277, 281, 64, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_13 :
    lm1LoAT0b_evBoxOk 0 ⟨281, 285, 64, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_14 :
    lm1LoAT0b_evBoxOk 0 ⟨285, 289, 64, 5, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_15 :
    lm1LoAT0b_evBoxOk 0 ⟨289, 297, 64, 5, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_16 :
    lm1LoAT0b_evBoxOk 0 ⟨297, 305, 64, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_17 :
    lm1LoAT0b_evBoxOk 0 ⟨305, 313, 64, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_18 :
    lm1LoAT0b_evBoxOk 0 ⟨313, 329, 64, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_19 :
    lm1LoAT0b_evBoxOk 0 ⟨329, 345, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_20 :
    lm1LoAT0b_evBoxOk 0 ⟨345, 361, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_21 :
    lm1LoAT0b_evBoxOk 0 ⟨361, 393, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_22 :
    lm1LoAT0b_evBoxOk 0 ⟨393, 425, 64, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_23 :
    lm1LoAT0b_evBoxOk 0 ⟨425, 457, 64, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_24 :
    lm1LoAT0b_evBoxOk 0 ⟨457, 489, 64, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_25 :
    lm1LoAT0b_evBoxOk 0 ⟨489, 553, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_26 :
    lm1LoAT0b_evBoxOk 0 ⟨553, 617, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_27 :
    lm1LoAT0b_evBoxOk 0 ⟨617, 681, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoAT0b_ev0_28 :
    lm1LoAT0b_evBoxOk 0 ⟨681, 768, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoAT0b_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoAT0b_m11 lm1LoAT0b_m12 lm1LoAT0b_m22
      lm1LoAT0b_m11Col lm1LoAT0b_m12Col lm1LoAT0b_m22Col
      lm1LoAT0b_hsI lm1LoAT0b_hσI lm1LoAT0b_heI
      0 12 1 3 1 lm1LoAT0b_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoAT0b_ev0_28 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
