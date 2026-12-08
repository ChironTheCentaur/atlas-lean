/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Even9

/-!
# Mixed Even Continuum (Final) for `[0.501875, 0.5030] x [1.1185, 1.1290]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..38]` for `lm1Cap03` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap03_ev24_0 :
    lm1Cap03_evBoxOk 24 ⟨25, 26, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_1 :
    lm1Cap03_evBoxOk 24 ⟨26, 27, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_2 :
    lm1Cap03_evBoxOk 24 ⟨27, 28, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_3 :
    lm1Cap03_evBoxOk 24 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_4 :
    lm1Cap03_evBoxOk 24 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_5 :
    lm1Cap03_evBoxOk 24 ⟨30, 31, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_6 :
    lm1Cap03_evBoxOk 24 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_7 :
    lm1Cap03_evBoxOk 24 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_8 :
    lm1Cap03_evBoxOk 24 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_9 :
    lm1Cap03_evBoxOk 24 ⟨65, 67, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_10 :
    lm1Cap03_evBoxOk 24 ⟨67, 69, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_11 :
    lm1Cap03_evBoxOk 24 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_12 :
    lm1Cap03_evBoxOk 24 ⟨71, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_13 :
    lm1Cap03_evBoxOk 24 ⟨73, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_14 :
    lm1Cap03_evBoxOk 24 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_15 :
    lm1Cap03_evBoxOk 24 ⟨77, 80, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      24 40 1 25 1 lm1Cap03_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev24_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap03_ev26_0 :
    lm1Cap03_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_1 :
    lm1Cap03_evBoxOk 26 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_2 :
    lm1Cap03_evBoxOk 26 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_3 :
    lm1Cap03_evBoxOk 26 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_4 :
    lm1Cap03_evBoxOk 26 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_5 :
    lm1Cap03_evBoxOk 26 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_6 :
    lm1Cap03_evBoxOk 26 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_7 :
    lm1Cap03_evBoxOk 26 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_8 :
    lm1Cap03_evBoxOk 26 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_9 :
    lm1Cap03_evBoxOk 26 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_10 :
    lm1Cap03_evBoxOk 26 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_11 :
    lm1Cap03_evBoxOk 26 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_12 :
    lm1Cap03_evBoxOk 26 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      26 40 1 27 1 lm1Cap03_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev26_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap03_ev28_0 :
    lm1Cap03_evBoxOk 28 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_1 :
    lm1Cap03_evBoxOk 28 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_2 :
    lm1Cap03_evBoxOk 28 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_3 :
    lm1Cap03_evBoxOk 28 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_4 :
    lm1Cap03_evBoxOk 28 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_5 :
    lm1Cap03_evBoxOk 28 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_6 :
    lm1Cap03_evBoxOk 28 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_7 :
    lm1Cap03_evBoxOk 28 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_8 :
    lm1Cap03_evBoxOk 28 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_9 :
    lm1Cap03_evBoxOk 28 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_10 :
    lm1Cap03_evBoxOk 28 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      28 40 1 29 1 lm1Cap03_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev28_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap03_ev30_0 :
    lm1Cap03_evBoxOk 30 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_1 :
    lm1Cap03_evBoxOk 30 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_2 :
    lm1Cap03_evBoxOk 30 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_3 :
    lm1Cap03_evBoxOk 30 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_4 :
    lm1Cap03_evBoxOk 30 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_5 :
    lm1Cap03_evBoxOk 30 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_6 :
    lm1Cap03_evBoxOk 30 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_7 :
    lm1Cap03_evBoxOk 30 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_8 :
    lm1Cap03_evBoxOk 30 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      30 40 1 31 1 lm1Cap03_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev30_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap03_ev32_0 :
    lm1Cap03_evBoxOk 32 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev32_1 :
    lm1Cap03_evBoxOk 32 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev32_2 :
    lm1Cap03_evBoxOk 32 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev32_3 :
    lm1Cap03_evBoxOk 32 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev32_4 :
    lm1Cap03_evBoxOk 32 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev32_5 :
    lm1Cap03_evBoxOk 32 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev32_6 :
    lm1Cap03_evBoxOk 32 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      32 40 1 33 1 lm1Cap03_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap03_ev34_0 :
    lm1Cap03_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev34_1 :
    lm1Cap03_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev34_2 :
    lm1Cap03_evBoxOk 34 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev34_3 :
    lm1Cap03_evBoxOk 34 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev34_4 :
    lm1Cap03_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      34 40 1 35 1 lm1Cap03_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap03_ev36_0 :
    lm1Cap03_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev36_1 :
    lm1Cap03_evBoxOk 36 ⟨38, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      36 40 1 37 1 lm1Cap03_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Cap03_ev38_0 :
    lm1Cap03_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      38 40 1 39 1 lm1Cap03_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1Cap03_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      4015 4024 8948 9032 8000
      40 1 lm1Cap03_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1Cap03_ev0_ok
  | 1 => exact lm1Cap03_ev2_ok
  | 2 => exact lm1Cap03_ev4_ok
  | 3 => exact lm1Cap03_ev6_ok
  | 4 => exact lm1Cap03_ev8_ok
  | 5 => exact lm1Cap03_ev10_ok
  | 6 => exact lm1Cap03_ev12_ok
  | 7 => exact lm1Cap03_ev14_ok
  | 8 => exact lm1Cap03_ev16_ok
  | 9 => exact lm1Cap03_ev18_ok
  | 10 => exact lm1Cap03_ev20_ok
  | 11 => exact lm1Cap03_ev22_ok
  | 12 => exact lm1Cap03_ev24_ok
  | 13 => exact lm1Cap03_ev26_ok
  | 14 => exact lm1Cap03_ev28_ok
  | 15 => exact lm1Cap03_ev30_ok
  | 16 => exact lm1Cap03_ev32_ok
  | 17 => exact lm1Cap03_ev34_ok
  | 18 => exact lm1Cap03_ev36_ok
  | 19 => exact lm1Cap03_ev38_ok
  | _ + 20 => simp [lm1Cap03_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
