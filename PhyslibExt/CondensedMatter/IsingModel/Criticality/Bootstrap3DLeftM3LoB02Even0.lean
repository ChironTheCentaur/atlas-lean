/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5060, 0.5090] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm3LoB02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB02_ev0_0 :
    lm3LoB02_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_1 :
    lm3LoB02_evBoxOk 0 ⟨25, 26, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_2 :
    lm3LoB02_evBoxOk 0 ⟨13, 14, 4, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_3 :
    lm3LoB02_evBoxOk 0 ⟨14, 15, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_4 :
    lm3LoB02_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_5 :
    lm3LoB02_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_6 :
    lm3LoB02_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_7 :
    lm3LoB02_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_8 :
    lm3LoB02_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_9 :
    lm3LoB02_evBoxOk 0 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_10 :
    lm3LoB02_evBoxOk 0 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_11 :
    lm3LoB02_evBoxOk 0 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_12 :
    lm3LoB02_evBoxOk 0 ⟨23, 24, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_13 :
    lm3LoB02_evBoxOk 0 ⟨12, 13, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_14 :
    lm3LoB02_evBoxOk 0 ⟨13, 14, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_15 :
    lm3LoB02_evBoxOk 0 ⟨14, 15, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_16 :
    lm3LoB02_evBoxOk 0 ⟨15, 16, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_17 :
    lm3LoB02_evBoxOk 0 ⟨16, 17, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_18 :
    lm3LoB02_evBoxOk 0 ⟨17, 18, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_19 :
    lm3LoB02_evBoxOk 0 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_20 :
    lm3LoB02_evBoxOk 0 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_21 :
    lm3LoB02_evBoxOk 0 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_22 :
    lm3LoB02_evBoxOk 0 ⟨21, 23, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_23 :
    lm3LoB02_evBoxOk 0 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_24 :
    lm3LoB02_evBoxOk 0 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_25 :
    lm3LoB02_evBoxOk 0 ⟨27, 29, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_26 :
    lm3LoB02_evBoxOk 0 ⟨29, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_27 :
    lm3LoB02_evBoxOk 0 ⟨31, 33, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_28 :
    lm3LoB02_evBoxOk 0 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_29 :
    lm3LoB02_evBoxOk 0 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev0_30 :
    lm3LoB02_evBoxOk 0 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm3LoB02_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB02_m11 lm3LoB02_m12 lm3LoB02_m22
      lm3LoB02_m11Col lm3LoB02_m12Col lm3LoB02_m22Col
      lm3LoB02_hsI lm3LoB02_hσI lm3LoB02_heI
      0 20 1 3 1 lm3LoB02_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev0_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB02_ev2_0 :
    lm3LoB02_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_1 :
    lm3LoB02_evBoxOk 2 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_2 :
    lm3LoB02_evBoxOk 2 ⟨51, 53, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_3 :
    lm3LoB02_evBoxOk 2 ⟨53, 55, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_4 :
    lm3LoB02_evBoxOk 2 ⟨55, 57, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_5 :
    lm3LoB02_evBoxOk 2 ⟨57, 61, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_6 :
    lm3LoB02_evBoxOk 2 ⟨61, 65, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_7 :
    lm3LoB02_evBoxOk 2 ⟨65, 69, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_8 :
    lm3LoB02_evBoxOk 2 ⟨69, 73, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_9 :
    lm3LoB02_evBoxOk 2 ⟨73, 77, 16, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_10 :
    lm3LoB02_evBoxOk 2 ⟨77, 79, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_11 :
    lm3LoB02_evBoxOk 2 ⟨79, 81, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_12 :
    lm3LoB02_evBoxOk 2 ⟨81, 83, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_13 :
    lm3LoB02_evBoxOk 2 ⟨83, 85, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_14 :
    lm3LoB02_evBoxOk 2 ⟨85, 87, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_15 :
    lm3LoB02_evBoxOk 2 ⟨87, 91, 16, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_16 :
    lm3LoB02_evBoxOk 2 ⟨91, 95, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_17 :
    lm3LoB02_evBoxOk 2 ⟨95, 99, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_18 :
    lm3LoB02_evBoxOk 2 ⟨99, 103, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_19 :
    lm3LoB02_evBoxOk 2 ⟨103, 107, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_20 :
    lm3LoB02_evBoxOk 2 ⟨107, 111, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_21 :
    lm3LoB02_evBoxOk 2 ⟨111, 119, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_22 :
    lm3LoB02_evBoxOk 2 ⟨119, 127, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_23 :
    lm3LoB02_evBoxOk 2 ⟨127, 135, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_24 :
    lm3LoB02_evBoxOk 2 ⟨135, 143, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_25 :
    lm3LoB02_evBoxOk 2 ⟨143, 151, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_26 :
    lm3LoB02_evBoxOk 2 ⟨151, 159, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_27 :
    lm3LoB02_evBoxOk 2 ⟨159, 167, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_28 :
    lm3LoB02_evBoxOk 2 ⟨167, 175, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_29 :
    lm3LoB02_evBoxOk 2 ⟨175, 191, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_30 :
    lm3LoB02_evBoxOk 2 ⟨191, 207, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_31 :
    lm3LoB02_evBoxOk 2 ⟨207, 223, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_32 :
    lm3LoB02_evBoxOk 2 ⟨223, 239, 16, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_33 :
    lm3LoB02_evBoxOk 2 ⟨239, 255, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_34 :
    lm3LoB02_evBoxOk 2 ⟨255, 271, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_35 :
    lm3LoB02_evBoxOk 2 ⟨271, 287, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_36 :
    lm3LoB02_evBoxOk 2 ⟨287, 303, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev2_37 :
    lm3LoB02_evBoxOk 2 ⟨303, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB02_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB02_m11 lm3LoB02_m12 lm3LoB02_m22
      lm3LoB02_m11Col lm3LoB02_m12Col lm3LoB02_m22Col
      lm3LoB02_hsI lm3LoB02_hσI lm3LoB02_heI
      2 20 1 3 1 lm3LoB02_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev2_37 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
