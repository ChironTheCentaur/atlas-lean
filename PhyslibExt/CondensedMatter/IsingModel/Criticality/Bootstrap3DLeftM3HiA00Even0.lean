/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5060, 0.5090] x [0.9000, 0.9625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm3HiA00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA00_ev0_0 :
    lm3HiA00_evBoxOk 0 ⟨24, 25, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_1 :
    lm3HiA00_evBoxOk 0 ⟨25, 26, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_2 :
    lm3HiA00_evBoxOk 0 ⟨26, 27, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_3 :
    lm3HiA00_evBoxOk 0 ⟨27, 28, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_4 :
    lm3HiA00_evBoxOk 0 ⟨28, 29, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_5 :
    lm3HiA00_evBoxOk 0 ⟨29, 31, 8, 17, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_6 :
    lm3HiA00_evBoxOk 0 ⟨31, 33, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_7 :
    lm3HiA00_evBoxOk 0 ⟨33, 35, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_8 :
    lm3HiA00_evBoxOk 0 ⟨35, 37, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_9 :
    lm3HiA00_evBoxOk 0 ⟨37, 39, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_10 :
    lm3HiA00_evBoxOk 0 ⟨39, 41, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_11 :
    lm3HiA00_evBoxOk 0 ⟨41, 43, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_12 :
    lm3HiA00_evBoxOk 0 ⟨43, 45, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_13 :
    lm3HiA00_evBoxOk 0 ⟨45, 47, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_14 :
    lm3HiA00_evBoxOk 0 ⟨47, 49, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_15 :
    lm3HiA00_evBoxOk 0 ⟨49, 51, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_16 :
    lm3HiA00_evBoxOk 0 ⟨51, 55, 8, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_17 :
    lm3HiA00_evBoxOk 0 ⟨55, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_18 :
    lm3HiA00_evBoxOk 0 ⟨59, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_19 :
    lm3HiA00_evBoxOk 0 ⟨63, 67, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_20 :
    lm3HiA00_evBoxOk 0 ⟨67, 71, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_21 :
    lm3HiA00_evBoxOk 0 ⟨71, 75, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_22 :
    lm3HiA00_evBoxOk 0 ⟨75, 79, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_23 :
    lm3HiA00_evBoxOk 0 ⟨79, 87, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_24 :
    lm3HiA00_evBoxOk 0 ⟨87, 95, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_25 :
    lm3HiA00_evBoxOk 0 ⟨95, 103, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_26 :
    lm3HiA00_evBoxOk 0 ⟨103, 111, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_27 :
    lm3HiA00_evBoxOk 0 ⟨111, 119, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_28 :
    lm3HiA00_evBoxOk 0 ⟨119, 127, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_29 :
    lm3HiA00_evBoxOk 0 ⟨127, 143, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_30 :
    lm3HiA00_evBoxOk 0 ⟨143, 159, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_31 :
    lm3HiA00_evBoxOk 0 ⟨159, 175, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_32 :
    lm3HiA00_evBoxOk 0 ⟨175, 191, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_33 :
    lm3HiA00_evBoxOk 0 ⟨191, 207, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_34 :
    lm3HiA00_evBoxOk 0 ⟨207, 223, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_35 :
    lm3HiA00_evBoxOk 0 ⟨223, 255, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev0_36 :
    lm3HiA00_evBoxOk 0 ⟨255, 288, 8, 3, 3, 0⟩ = true := by
  decide +kernel
theorem lm3HiA00_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_m11 lm3HiA00_m12 lm3HiA00_m22
      lm3HiA00_m11Col lm3HiA00_m12Col lm3HiA00_m22Col
      lm3HiA00_hsI lm3HiA00_hσI lm3HiA00_heI
      0 36 1 3 1 lm3HiA00_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev0_36 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
