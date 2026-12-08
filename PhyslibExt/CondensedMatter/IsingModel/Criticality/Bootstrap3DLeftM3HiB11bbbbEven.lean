/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbbEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbbEven3

/-!
# Mixed Even Continuum (Final) for `[0.5105, 0.5120] x [1.142187, 1.150000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..38]` for `lm3HiB11bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11bbbb_ev20_0 :
    lm3HiB11bbbb_evBoxOk 20 ⟨21, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_1 :
    lm3HiB11bbbb_evBoxOk 20 ⟨22, 24, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_2 :
    lm3HiB11bbbb_evBoxOk 20 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_3 :
    lm3HiB11bbbb_evBoxOk 20 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_4 :
    lm3HiB11bbbb_evBoxOk 20 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_5 :
    lm3HiB11bbbb_evBoxOk 20 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_6 :
    lm3HiB11bbbb_evBoxOk 20 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_7 :
    lm3HiB11bbbb_evBoxOk 20 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_8 :
    lm3HiB11bbbb_evBoxOk 20 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_9 :
    lm3HiB11bbbb_evBoxOk 20 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      20 40 1 21 1 lm3HiB11bbbb_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev20_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev22_0 :
    lm3HiB11bbbb_evBoxOk 22 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_1 :
    lm3HiB11bbbb_evBoxOk 22 ⟨24, 26, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_2 :
    lm3HiB11bbbb_evBoxOk 22 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_3 :
    lm3HiB11bbbb_evBoxOk 22 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_4 :
    lm3HiB11bbbb_evBoxOk 22 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_5 :
    lm3HiB11bbbb_evBoxOk 22 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_6 :
    lm3HiB11bbbb_evBoxOk 22 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_7 :
    lm3HiB11bbbb_evBoxOk 22 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_8 :
    lm3HiB11bbbb_evBoxOk 22 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      22 40 1 23 1 lm3HiB11bbbb_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev22_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev24_0 :
    lm3HiB11bbbb_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_1 :
    lm3HiB11bbbb_evBoxOk 24 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_2 :
    lm3HiB11bbbb_evBoxOk 24 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_3 :
    lm3HiB11bbbb_evBoxOk 24 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_4 :
    lm3HiB11bbbb_evBoxOk 24 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_5 :
    lm3HiB11bbbb_evBoxOk 24 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_6 :
    lm3HiB11bbbb_evBoxOk 24 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_7 :
    lm3HiB11bbbb_evBoxOk 24 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      24 40 1 25 1 lm3HiB11bbbb_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev24_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev26_0 :
    lm3HiB11bbbb_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev26_1 :
    lm3HiB11bbbb_evBoxOk 26 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev26_2 :
    lm3HiB11bbbb_evBoxOk 26 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev26_3 :
    lm3HiB11bbbb_evBoxOk 26 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev26_4 :
    lm3HiB11bbbb_evBoxOk 26 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev26_5 :
    lm3HiB11bbbb_evBoxOk 26 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev26_6 :
    lm3HiB11bbbb_evBoxOk 26 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      26 40 1 27 1 lm3HiB11bbbb_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev26_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev28_0 :
    lm3HiB11bbbb_evBoxOk 28 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev28_1 :
    lm3HiB11bbbb_evBoxOk 28 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev28_2 :
    lm3HiB11bbbb_evBoxOk 28 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev28_3 :
    lm3HiB11bbbb_evBoxOk 28 ⟨34, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev28_4 :
    lm3HiB11bbbb_evBoxOk 28 ⟨36, 40, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      28 40 1 29 1 lm3HiB11bbbb_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev28_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev30_0 :
    lm3HiB11bbbb_evBoxOk 30 ⟨31, 33, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev30_1 :
    lm3HiB11bbbb_evBoxOk 30 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev30_2 :
    lm3HiB11bbbb_evBoxOk 30 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev30_3 :
    lm3HiB11bbbb_evBoxOk 30 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      30 40 1 31 1 lm3HiB11bbbb_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev30_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev32_0 :
    lm3HiB11bbbb_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev32_1 :
    lm3HiB11bbbb_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev32_2 :
    lm3HiB11bbbb_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      32 40 1 33 1 lm3HiB11bbbb_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev34_0 :
    lm3HiB11bbbb_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev34_1 :
    lm3HiB11bbbb_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev34_2 :
    lm3HiB11bbbb_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      34 40 1 35 1 lm3HiB11bbbb_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev36_0 :
    lm3HiB11bbbb_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev36_1 :
    lm3HiB11bbbb_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      36 40 1 37 1 lm3HiB11bbbb_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11bbbb_ev38_0 :
    lm3HiB11bbbb_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      38 40 1 39 1 lm3HiB11bbbb_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3HiB11bbbb_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      8168 8192 18275 18400 16000
      40 1 lm3HiB11bbbb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3HiB11bbbb_ev0_ok
  | 1 => exact lm3HiB11bbbb_ev2_ok
  | 2 => exact lm3HiB11bbbb_ev4_ok
  | 3 => exact lm3HiB11bbbb_ev6_ok
  | 4 => exact lm3HiB11bbbb_ev8_ok
  | 5 => exact lm3HiB11bbbb_ev10_ok
  | 6 => exact lm3HiB11bbbb_ev12_ok
  | 7 => exact lm3HiB11bbbb_ev14_ok
  | 8 => exact lm3HiB11bbbb_ev16_ok
  | 9 => exact lm3HiB11bbbb_ev18_ok
  | 10 => exact lm3HiB11bbbb_ev20_ok
  | 11 => exact lm3HiB11bbbb_ev22_ok
  | 12 => exact lm3HiB11bbbb_ev24_ok
  | 13 => exact lm3HiB11bbbb_ev26_ok
  | 14 => exact lm3HiB11bbbb_ev28_ok
  | 15 => exact lm3HiB11bbbb_ev30_ok
  | 16 => exact lm3HiB11bbbb_ev32_ok
  | 17 => exact lm3HiB11bbbb_ev34_ok
  | 18 => exact lm3HiB11bbbb_ev36_ok
  | 19 => exact lm3HiB11bbbb_ev38_ok
  | _ + 20 => simp [lm3HiB11bbbb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
