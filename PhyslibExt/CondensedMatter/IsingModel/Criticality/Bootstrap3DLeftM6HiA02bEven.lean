/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bEven2

/-!
# Mixed Even Continuum (Final) for `[0.5120, 0.5145] x [1.0250, 1.0500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..38]` for `lm6HiA02b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA02b_ev8_0 :
    lm6HiA02b_evBoxOk 8 ⟨18, 19, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_1 :
    lm6HiA02b_evBoxOk 8 ⟨19, 20, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_2 :
    lm6HiA02b_evBoxOk 8 ⟨20, 21, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_3 :
    lm6HiA02b_evBoxOk 8 ⟨21, 22, 2, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_4 :
    lm6HiA02b_evBoxOk 8 ⟨11, 12, 1, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_5 :
    lm6HiA02b_evBoxOk 8 ⟨12, 13, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_6 :
    lm6HiA02b_evBoxOk 8 ⟨13, 14, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_7 :
    lm6HiA02b_evBoxOk 8 ⟨14, 15, 1, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_8 :
    lm6HiA02b_evBoxOk 8 ⟨15, 16, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_9 :
    lm6HiA02b_evBoxOk 8 ⟨16, 17, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_10 :
    lm6HiA02b_evBoxOk 8 ⟨17, 18, 1, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_11 :
    lm6HiA02b_evBoxOk 8 ⟨18, 20, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_12 :
    lm6HiA02b_evBoxOk 8 ⟨20, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_13 :
    lm6HiA02b_evBoxOk 8 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_14 :
    lm6HiA02b_evBoxOk 8 ⟨24, 26, 1, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_15 :
    lm6HiA02b_evBoxOk 8 ⟨26, 28, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_16 :
    lm6HiA02b_evBoxOk 8 ⟨28, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_17 :
    lm6HiA02b_evBoxOk 8 ⟨30, 34, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_18 :
    lm6HiA02b_evBoxOk 8 ⟨34, 37, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_19 :
    lm6HiA02b_evBoxOk 8 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      8 40 1 9 1 lm6HiA02b_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev8_19 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev10_0 :
    lm6HiA02b_evBoxOk 10 ⟨22, 23, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_1 :
    lm6HiA02b_evBoxOk 10 ⟨23, 25, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_2 :
    lm6HiA02b_evBoxOk 10 ⟨25, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_3 :
    lm6HiA02b_evBoxOk 10 ⟨27, 29, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_4 :
    lm6HiA02b_evBoxOk 10 ⟨29, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_5 :
    lm6HiA02b_evBoxOk 10 ⟨31, 33, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_6 :
    lm6HiA02b_evBoxOk 10 ⟨33, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_7 :
    lm6HiA02b_evBoxOk 10 ⟨35, 39, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_8 :
    lm6HiA02b_evBoxOk 10 ⟨39, 43, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_9 :
    lm6HiA02b_evBoxOk 10 ⟨43, 47, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_10 :
    lm6HiA02b_evBoxOk 10 ⟨47, 51, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_11 :
    lm6HiA02b_evBoxOk 10 ⟨51, 55, 2, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_12 :
    lm6HiA02b_evBoxOk 10 ⟨55, 59, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_13 :
    lm6HiA02b_evBoxOk 10 ⟨59, 63, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_14 :
    lm6HiA02b_evBoxOk 10 ⟨63, 71, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_15 :
    lm6HiA02b_evBoxOk 10 ⟨71, 80, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      10 40 1 11 1 lm6HiA02b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev10_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev12_0 :
    lm6HiA02b_evBoxOk 12 ⟨13, 14, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_1 :
    lm6HiA02b_evBoxOk 12 ⟨14, 15, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_2 :
    lm6HiA02b_evBoxOk 12 ⟨15, 16, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_3 :
    lm6HiA02b_evBoxOk 12 ⟨16, 17, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_4 :
    lm6HiA02b_evBoxOk 12 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_5 :
    lm6HiA02b_evBoxOk 12 ⟨18, 20, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_6 :
    lm6HiA02b_evBoxOk 12 ⟨20, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_7 :
    lm6HiA02b_evBoxOk 12 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_8 :
    lm6HiA02b_evBoxOk 12 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_9 :
    lm6HiA02b_evBoxOk 12 ⟨26, 28, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_10 :
    lm6HiA02b_evBoxOk 12 ⟨28, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_11 :
    lm6HiA02b_evBoxOk 12 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_12 :
    lm6HiA02b_evBoxOk 12 ⟨32, 36, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_13 :
    lm6HiA02b_evBoxOk 12 ⟨36, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      12 40 1 13 1 lm6HiA02b_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev12_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev14_0 :
    lm6HiA02b_evBoxOk 14 ⟨15, 16, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_1 :
    lm6HiA02b_evBoxOk 14 ⟨16, 17, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_2 :
    lm6HiA02b_evBoxOk 14 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_3 :
    lm6HiA02b_evBoxOk 14 ⟨18, 20, 1, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_4 :
    lm6HiA02b_evBoxOk 14 ⟨20, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_5 :
    lm6HiA02b_evBoxOk 14 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_6 :
    lm6HiA02b_evBoxOk 14 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_7 :
    lm6HiA02b_evBoxOk 14 ⟨26, 28, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_8 :
    lm6HiA02b_evBoxOk 14 ⟨28, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_9 :
    lm6HiA02b_evBoxOk 14 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_10 :
    lm6HiA02b_evBoxOk 14 ⟨32, 36, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_11 :
    lm6HiA02b_evBoxOk 14 ⟨36, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      14 40 1 15 1 lm6HiA02b_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev14_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev16_0 :
    lm6HiA02b_evBoxOk 16 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_1 :
    lm6HiA02b_evBoxOk 16 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_2 :
    lm6HiA02b_evBoxOk 16 ⟨19, 21, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_3 :
    lm6HiA02b_evBoxOk 16 ⟨21, 23, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_4 :
    lm6HiA02b_evBoxOk 16 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_5 :
    lm6HiA02b_evBoxOk 16 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_6 :
    lm6HiA02b_evBoxOk 16 ⟨27, 29, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_7 :
    lm6HiA02b_evBoxOk 16 ⟨29, 31, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_8 :
    lm6HiA02b_evBoxOk 16 ⟨31, 35, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_9 :
    lm6HiA02b_evBoxOk 16 ⟨70, 75, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_10 :
    lm6HiA02b_evBoxOk 16 ⟨75, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      16 40 1 17 1 lm6HiA02b_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev16_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev18_0 :
    lm6HiA02b_evBoxOk 18 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_1 :
    lm6HiA02b_evBoxOk 18 ⟨20, 22, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_2 :
    lm6HiA02b_evBoxOk 18 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_3 :
    lm6HiA02b_evBoxOk 18 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_4 :
    lm6HiA02b_evBoxOk 18 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_5 :
    lm6HiA02b_evBoxOk 18 ⟨28, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_6 :
    lm6HiA02b_evBoxOk 18 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_7 :
    lm6HiA02b_evBoxOk 18 ⟨32, 36, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_8 :
    lm6HiA02b_evBoxOk 18 ⟨36, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      18 40 1 19 1 lm6HiA02b_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev18_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev20_0 :
    lm6HiA02b_evBoxOk 20 ⟨21, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_1 :
    lm6HiA02b_evBoxOk 20 ⟨22, 24, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_2 :
    lm6HiA02b_evBoxOk 20 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_3 :
    lm6HiA02b_evBoxOk 20 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_4 :
    lm6HiA02b_evBoxOk 20 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_5 :
    lm6HiA02b_evBoxOk 20 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_6 :
    lm6HiA02b_evBoxOk 20 ⟨32, 36, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_7 :
    lm6HiA02b_evBoxOk 20 ⟨36, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      20 40 1 21 1 lm6HiA02b_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev20_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev22_0 :
    lm6HiA02b_evBoxOk 22 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev22_1 :
    lm6HiA02b_evBoxOk 22 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev22_2 :
    lm6HiA02b_evBoxOk 22 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev22_3 :
    lm6HiA02b_evBoxOk 22 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev22_4 :
    lm6HiA02b_evBoxOk 22 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev22_5 :
    lm6HiA02b_evBoxOk 22 ⟨32, 36, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev22_6 :
    lm6HiA02b_evBoxOk 22 ⟨36, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      22 40 1 23 1 lm6HiA02b_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev22_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev24_0 :
    lm6HiA02b_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev24_1 :
    lm6HiA02b_evBoxOk 24 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev24_2 :
    lm6HiA02b_evBoxOk 24 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev24_3 :
    lm6HiA02b_evBoxOk 24 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev24_4 :
    lm6HiA02b_evBoxOk 24 ⟨32, 36, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev24_5 :
    lm6HiA02b_evBoxOk 24 ⟨36, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      24 40 1 25 1 lm6HiA02b_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev24_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev26_0 :
    lm6HiA02b_evBoxOk 26 ⟨27, 29, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev26_1 :
    lm6HiA02b_evBoxOk 26 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev26_2 :
    lm6HiA02b_evBoxOk 26 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev26_3 :
    lm6HiA02b_evBoxOk 26 ⟨33, 37, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev26_4 :
    lm6HiA02b_evBoxOk 26 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      26 40 1 27 1 lm6HiA02b_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev26_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev28_0 :
    lm6HiA02b_evBoxOk 28 ⟨29, 31, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev28_1 :
    lm6HiA02b_evBoxOk 28 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev28_2 :
    lm6HiA02b_evBoxOk 28 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev28_3 :
    lm6HiA02b_evBoxOk 28 ⟨35, 39, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev28_4 :
    lm6HiA02b_evBoxOk 28 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      28 40 1 29 1 lm6HiA02b_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev28_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev30_0 :
    lm6HiA02b_evBoxOk 30 ⟨31, 33, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev30_1 :
    lm6HiA02b_evBoxOk 30 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev30_2 :
    lm6HiA02b_evBoxOk 30 ⟨35, 39, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev30_3 :
    lm6HiA02b_evBoxOk 30 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      30 40 1 31 1 lm6HiA02b_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev30_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev32_0 :
    lm6HiA02b_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev32_1 :
    lm6HiA02b_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev32_2 :
    lm6HiA02b_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      32 40 1 33 1 lm6HiA02b_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev34_0 :
    lm6HiA02b_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev34_1 :
    lm6HiA02b_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev34_2 :
    lm6HiA02b_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      34 40 1 35 1 lm6HiA02b_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev36_0 :
    lm6HiA02b_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev36_1 :
    lm6HiA02b_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      36 40 1 37 1 lm6HiA02b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_ev38_0 :
    lm6HiA02b_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      lm6HiA02b_hsI lm6HiA02b_hσI lm6HiA02b_heI
      38 40 1 39 1 lm6HiA02b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6HiA02b_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_m11 lm6HiA02b_m12 lm6HiA02b_m22
      lm6HiA02b_m11Col lm6HiA02b_m12Col lm6HiA02b_m22Col
      1024 1029 2050 2100 2000
      40 1 lm6HiA02b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6HiA02b_ev0_ok
  | 1 => exact lm6HiA02b_ev2_ok
  | 2 => exact lm6HiA02b_ev4_ok
  | 3 => exact lm6HiA02b_ev6_ok
  | 4 => exact lm6HiA02b_ev8_ok
  | 5 => exact lm6HiA02b_ev10_ok
  | 6 => exact lm6HiA02b_ev12_ok
  | 7 => exact lm6HiA02b_ev14_ok
  | 8 => exact lm6HiA02b_ev16_ok
  | 9 => exact lm6HiA02b_ev18_ok
  | 10 => exact lm6HiA02b_ev20_ok
  | 11 => exact lm6HiA02b_ev22_ok
  | 12 => exact lm6HiA02b_ev24_ok
  | 13 => exact lm6HiA02b_ev26_ok
  | 14 => exact lm6HiA02b_ev28_ok
  | 15 => exact lm6HiA02b_ev30_ok
  | 16 => exact lm6HiA02b_ev32_ok
  | 17 => exact lm6HiA02b_ev34_ok
  | 18 => exact lm6HiA02b_ev36_ok
  | 19 => exact lm6HiA02b_ev38_ok
  | _ + 20 => simp [lm6HiA02b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
