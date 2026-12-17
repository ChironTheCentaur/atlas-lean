/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA00Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5120, 0.5145] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm6HiA00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA00_ev0_0 :
    lm6HiA00_evBoxOk 0 ⟨24, 25, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_1 :
    lm6HiA00_evBoxOk 0 ⟨25, 26, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_2 :
    lm6HiA00_evBoxOk 0 ⟨26, 27, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_3 :
    lm6HiA00_evBoxOk 0 ⟨27, 28, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_4 :
    lm6HiA00_evBoxOk 0 ⟨28, 29, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_5 :
    lm6HiA00_evBoxOk 0 ⟨29, 30, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_6 :
    lm6HiA00_evBoxOk 0 ⟨15, 16, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_7 :
    lm6HiA00_evBoxOk 0 ⟨16, 17, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_8 :
    lm6HiA00_evBoxOk 0 ⟨17, 18, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_9 :
    lm6HiA00_evBoxOk 0 ⟨18, 19, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_10 :
    lm6HiA00_evBoxOk 0 ⟨19, 20, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_11 :
    lm6HiA00_evBoxOk 0 ⟨20, 21, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_12 :
    lm6HiA00_evBoxOk 0 ⟨21, 22, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_13 :
    lm6HiA00_evBoxOk 0 ⟨22, 23, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_14 :
    lm6HiA00_evBoxOk 0 ⟨23, 24, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_15 :
    lm6HiA00_evBoxOk 0 ⟨24, 25, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_16 :
    lm6HiA00_evBoxOk 0 ⟨25, 26, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_17 :
    lm6HiA00_evBoxOk 0 ⟨13, 14, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_18 :
    lm6HiA00_evBoxOk 0 ⟨14, 15, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_19 :
    lm6HiA00_evBoxOk 0 ⟨15, 16, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_20 :
    lm6HiA00_evBoxOk 0 ⟨16, 17, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_21 :
    lm6HiA00_evBoxOk 0 ⟨17, 18, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_22 :
    lm6HiA00_evBoxOk 0 ⟨18, 19, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_23 :
    lm6HiA00_evBoxOk 0 ⟨19, 20, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_24 :
    lm6HiA00_evBoxOk 0 ⟨10, 11, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_25 :
    lm6HiA00_evBoxOk 0 ⟨11, 12, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_26 :
    lm6HiA00_evBoxOk 0 ⟨12, 13, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_27 :
    lm6HiA00_evBoxOk 0 ⟨13, 14, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_28 :
    lm6HiA00_evBoxOk 0 ⟨14, 15, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_29 :
    lm6HiA00_evBoxOk 0 ⟨15, 16, 1, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_30 :
    lm6HiA00_evBoxOk 0 ⟨16, 18, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_31 :
    lm6HiA00_evBoxOk 0 ⟨18, 20, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_32 :
    lm6HiA00_evBoxOk 0 ⟨20, 22, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_33 :
    lm6HiA00_evBoxOk 0 ⟨22, 24, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_34 :
    lm6HiA00_evBoxOk 0 ⟨24, 26, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_35 :
    lm6HiA00_evBoxOk 0 ⟨26, 28, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_36 :
    lm6HiA00_evBoxOk 0 ⟨28, 30, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_37 :
    lm6HiA00_evBoxOk 0 ⟨30, 34, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev0_38 :
    lm6HiA00_evBoxOk 0 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiA00_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA00_m11 lm6HiA00_m12 lm6HiA00_m22
      lm6HiA00_m11Col lm6HiA00_m12Col lm6HiA00_m22Col
      lm6HiA00_hsI lm6HiA00_hσI lm6HiA00_heI
      0 36 1 3 1 lm6HiA00_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev0_38 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA00_ev2_0 :
    lm6HiA00_evBoxOk 2 ⟨48, 49, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_1 :
    lm6HiA00_evBoxOk 2 ⟨49, 51, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_2 :
    lm6HiA00_evBoxOk 2 ⟨51, 53, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_3 :
    lm6HiA00_evBoxOk 2 ⟨53, 55, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_4 :
    lm6HiA00_evBoxOk 2 ⟨55, 57, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_5 :
    lm6HiA00_evBoxOk 2 ⟨57, 59, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_6 :
    lm6HiA00_evBoxOk 2 ⟨59, 61, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_7 :
    lm6HiA00_evBoxOk 2 ⟨61, 63, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_8 :
    lm6HiA00_evBoxOk 2 ⟨63, 65, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_9 :
    lm6HiA00_evBoxOk 2 ⟨65, 67, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_10 :
    lm6HiA00_evBoxOk 2 ⟨67, 69, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_11 :
    lm6HiA00_evBoxOk 2 ⟨69, 71, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_12 :
    lm6HiA00_evBoxOk 2 ⟨71, 73, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_13 :
    lm6HiA00_evBoxOk 2 ⟨73, 75, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_14 :
    lm6HiA00_evBoxOk 2 ⟨75, 77, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_15 :
    lm6HiA00_evBoxOk 2 ⟨77, 79, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_16 :
    lm6HiA00_evBoxOk 2 ⟨79, 81, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_17 :
    lm6HiA00_evBoxOk 2 ⟨81, 83, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_18 :
    lm6HiA00_evBoxOk 2 ⟨83, 85, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_19 :
    lm6HiA00_evBoxOk 2 ⟨85, 87, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_20 :
    lm6HiA00_evBoxOk 2 ⟨87, 89, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_21 :
    lm6HiA00_evBoxOk 2 ⟨89, 93, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_22 :
    lm6HiA00_evBoxOk 2 ⟨93, 97, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_23 :
    lm6HiA00_evBoxOk 2 ⟨97, 101, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_24 :
    lm6HiA00_evBoxOk 2 ⟨101, 105, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_25 :
    lm6HiA00_evBoxOk 2 ⟨105, 109, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_26 :
    lm6HiA00_evBoxOk 2 ⟨109, 113, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_27 :
    lm6HiA00_evBoxOk 2 ⟨113, 117, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_28 :
    lm6HiA00_evBoxOk 2 ⟨117, 125, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_29 :
    lm6HiA00_evBoxOk 2 ⟨125, 133, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_30 :
    lm6HiA00_evBoxOk 2 ⟨133, 141, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_31 :
    lm6HiA00_evBoxOk 2 ⟨141, 149, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_32 :
    lm6HiA00_evBoxOk 2 ⟨149, 157, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_33 :
    lm6HiA00_evBoxOk 2 ⟨157, 165, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_34 :
    lm6HiA00_evBoxOk 2 ⟨165, 181, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_35 :
    lm6HiA00_evBoxOk 2 ⟨181, 197, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_36 :
    lm6HiA00_evBoxOk 2 ⟨197, 213, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_37 :
    lm6HiA00_evBoxOk 2 ⟨213, 229, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_38 :
    lm6HiA00_evBoxOk 2 ⟨229, 245, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_39 :
    lm6HiA00_evBoxOk 2 ⟨245, 261, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_40 :
    lm6HiA00_evBoxOk 2 ⟨261, 293, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_41 :
    lm6HiA00_evBoxOk 2 ⟨293, 325, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_42 :
    lm6HiA00_evBoxOk 2 ⟨325, 357, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_43 :
    lm6HiA00_evBoxOk 2 ⟨357, 389, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_44 :
    lm6HiA00_evBoxOk 2 ⟨389, 421, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_45 :
    lm6HiA00_evBoxOk 2 ⟨421, 453, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_46 :
    lm6HiA00_evBoxOk 2 ⟨453, 485, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_47 :
    lm6HiA00_evBoxOk 2 ⟨485, 549, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA00_ev2_48 :
    lm6HiA00_evBoxOk 2 ⟨549, 576, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiA00_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA00_m11 lm6HiA00_m12 lm6HiA00_m22
      lm6HiA00_m11Col lm6HiA00_m12Col lm6HiA00_m22Col
      lm6HiA00_hsI lm6HiA00_hσI lm6HiA00_heI
      2 36 1 3 1 lm6HiA00_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA00_ev2_48 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
