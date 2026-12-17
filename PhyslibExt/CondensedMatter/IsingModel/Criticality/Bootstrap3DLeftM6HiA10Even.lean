/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA10Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA10Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA10Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA10Even2

/-!
# Mixed Even Continuum (Final) for `[0.5145, 0.5170] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..34]` for `lm6HiA10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA10_ev12_0 :
    lm6HiA10_evBoxOk 12 ⟨13, 14, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_1 :
    lm6HiA10_evBoxOk 12 ⟨14, 15, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_2 :
    lm6HiA10_evBoxOk 12 ⟨15, 16, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_3 :
    lm6HiA10_evBoxOk 12 ⟨16, 17, 1, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_4 :
    lm6HiA10_evBoxOk 12 ⟨17, 18, 1, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_5 :
    lm6HiA10_evBoxOk 12 ⟨18, 20, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_6 :
    lm6HiA10_evBoxOk 12 ⟨20, 22, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_7 :
    lm6HiA10_evBoxOk 12 ⟨22, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_8 :
    lm6HiA10_evBoxOk 12 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_9 :
    lm6HiA10_evBoxOk 12 ⟨26, 28, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_10 :
    lm6HiA10_evBoxOk 12 ⟨28, 30, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_11 :
    lm6HiA10_evBoxOk 12 ⟨30, 34, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_12 :
    lm6HiA10_evBoxOk 12 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      12 36 1 13 1 lm6HiA10_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev12_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev14_0 :
    lm6HiA10_evBoxOk 14 ⟨15, 16, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_1 :
    lm6HiA10_evBoxOk 14 ⟨16, 17, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_2 :
    lm6HiA10_evBoxOk 14 ⟨17, 18, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_3 :
    lm6HiA10_evBoxOk 14 ⟨18, 20, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_4 :
    lm6HiA10_evBoxOk 14 ⟨20, 22, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_5 :
    lm6HiA10_evBoxOk 14 ⟨22, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_6 :
    lm6HiA10_evBoxOk 14 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_7 :
    lm6HiA10_evBoxOk 14 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_8 :
    lm6HiA10_evBoxOk 14 ⟨28, 30, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_9 :
    lm6HiA10_evBoxOk 14 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_10 :
    lm6HiA10_evBoxOk 14 ⟨32, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      14 36 1 15 1 lm6HiA10_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev14_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev16_0 :
    lm6HiA10_evBoxOk 16 ⟨17, 18, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_1 :
    lm6HiA10_evBoxOk 16 ⟨18, 19, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_2 :
    lm6HiA10_evBoxOk 16 ⟨19, 21, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_3 :
    lm6HiA10_evBoxOk 16 ⟨21, 23, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_4 :
    lm6HiA10_evBoxOk 16 ⟨23, 25, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_5 :
    lm6HiA10_evBoxOk 16 ⟨25, 27, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_6 :
    lm6HiA10_evBoxOk 16 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_7 :
    lm6HiA10_evBoxOk 16 ⟨29, 31, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_8 :
    lm6HiA10_evBoxOk 16 ⟨31, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_9 :
    lm6HiA10_evBoxOk 16 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      16 36 1 17 1 lm6HiA10_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev16_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev18_0 :
    lm6HiA10_evBoxOk 18 ⟨19, 20, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_1 :
    lm6HiA10_evBoxOk 18 ⟨20, 22, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_2 :
    lm6HiA10_evBoxOk 18 ⟨22, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_3 :
    lm6HiA10_evBoxOk 18 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_4 :
    lm6HiA10_evBoxOk 18 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_5 :
    lm6HiA10_evBoxOk 18 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_6 :
    lm6HiA10_evBoxOk 18 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_7 :
    lm6HiA10_evBoxOk 18 ⟨32, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      18 36 1 19 1 lm6HiA10_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev18_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev20_0 :
    lm6HiA10_evBoxOk 20 ⟨21, 22, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev20_1 :
    lm6HiA10_evBoxOk 20 ⟨22, 24, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev20_2 :
    lm6HiA10_evBoxOk 20 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev20_3 :
    lm6HiA10_evBoxOk 20 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev20_4 :
    lm6HiA10_evBoxOk 20 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev20_5 :
    lm6HiA10_evBoxOk 20 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev20_6 :
    lm6HiA10_evBoxOk 20 ⟨32, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      20 36 1 21 1 lm6HiA10_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev20_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev22_0 :
    lm6HiA10_evBoxOk 22 ⟨23, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev22_1 :
    lm6HiA10_evBoxOk 22 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev22_2 :
    lm6HiA10_evBoxOk 22 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev22_3 :
    lm6HiA10_evBoxOk 22 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev22_4 :
    lm6HiA10_evBoxOk 22 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev22_5 :
    lm6HiA10_evBoxOk 22 ⟨32, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      22 36 1 23 1 lm6HiA10_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev22_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev24_0 :
    lm6HiA10_evBoxOk 24 ⟨25, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev24_1 :
    lm6HiA10_evBoxOk 24 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev24_2 :
    lm6HiA10_evBoxOk 24 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev24_3 :
    lm6HiA10_evBoxOk 24 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev24_4 :
    lm6HiA10_evBoxOk 24 ⟨32, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      24 36 1 25 1 lm6HiA10_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev24_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev26_0 :
    lm6HiA10_evBoxOk 26 ⟨27, 29, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev26_1 :
    lm6HiA10_evBoxOk 26 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev26_2 :
    lm6HiA10_evBoxOk 26 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev26_3 :
    lm6HiA10_evBoxOk 26 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      26 36 1 27 1 lm6HiA10_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev26_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev28_0 :
    lm6HiA10_evBoxOk 28 ⟨29, 31, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev28_1 :
    lm6HiA10_evBoxOk 28 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev28_2 :
    lm6HiA10_evBoxOk 28 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      28 36 1 29 1 lm6HiA10_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev28_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev30_0 :
    lm6HiA10_evBoxOk 30 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev30_1 :
    lm6HiA10_evBoxOk 30 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev30_2 :
    lm6HiA10_evBoxOk 30 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      30 36 1 31 1 lm6HiA10_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev30_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev32_0 :
    lm6HiA10_evBoxOk 32 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev32_1 :
    lm6HiA10_evBoxOk 32 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      32 36 1 33 1 lm6HiA10_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev32_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiA10_ev34_0 :
    lm6HiA10_evBoxOk 34 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiA10_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      lm6HiA10_hsI lm6HiA10_hσI lm6HiA10_heI
      34 36 1 35 1 lm6HiA10_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiA10_ev34_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6HiA10_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiA10_m11 lm6HiA10_m12 lm6HiA10_m22
      lm6HiA10_m11Col lm6HiA10_m12Col lm6HiA10_m22Col
      1029 1034 1800 1900 2000
      36 1 lm6HiA10_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6HiA10_ev0_ok
  | 1 => exact lm6HiA10_ev2_ok
  | 2 => exact lm6HiA10_ev4_ok
  | 3 => exact lm6HiA10_ev6_ok
  | 4 => exact lm6HiA10_ev8_ok
  | 5 => exact lm6HiA10_ev10_ok
  | 6 => exact lm6HiA10_ev12_ok
  | 7 => exact lm6HiA10_ev14_ok
  | 8 => exact lm6HiA10_ev16_ok
  | 9 => exact lm6HiA10_ev18_ok
  | 10 => exact lm6HiA10_ev20_ok
  | 11 => exact lm6HiA10_ev22_ok
  | 12 => exact lm6HiA10_ev24_ok
  | 13 => exact lm6HiA10_ev26_ok
  | 14 => exact lm6HiA10_ev28_ok
  | 15 => exact lm6HiA10_ev30_ok
  | 16 => exact lm6HiA10_ev32_ok
  | 17 => exact lm6HiA10_ev34_ok
  | _ + 18 => simp [lm6HiA10_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
