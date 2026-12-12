/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bEven10

/-!
# Mixed Even Continuum (Final) for `[0.5045, 0.5060] x [1.09625, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..38]` for `lm210b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210b_ev26_0 :
    lm210b_evBoxOk 26 ⟨27, 28, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_1 :
    lm210b_evBoxOk 26 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_2 :
    lm210b_evBoxOk 26 ⟨29, 30, 1, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_3 :
    lm210b_evBoxOk 26 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_4 :
    lm210b_evBoxOk 26 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_5 :
    lm210b_evBoxOk 26 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_6 :
    lm210b_evBoxOk 26 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_7 :
    lm210b_evBoxOk 26 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_8 :
    lm210b_evBoxOk 26 ⟨65, 66, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_9 :
    lm210b_evBoxOk 26 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_10 :
    lm210b_evBoxOk 26 ⟨67, 68, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_11 :
    lm210b_evBoxOk 26 ⟨68, 69, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_12 :
    lm210b_evBoxOk 26 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_13 :
    lm210b_evBoxOk 26 ⟨71, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_14 :
    lm210b_evBoxOk 26 ⟨73, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_15 :
    lm210b_evBoxOk 26 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_16 :
    lm210b_evBoxOk 26 ⟨154, 157, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_17 :
    lm210b_evBoxOk 26 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      26 40 1 27 1 lm210b_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev26_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm210b_ev28_0 :
    lm210b_evBoxOk 28 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_1 :
    lm210b_evBoxOk 28 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_2 :
    lm210b_evBoxOk 28 ⟨31, 32, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_3 :
    lm210b_evBoxOk 28 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_4 :
    lm210b_evBoxOk 28 ⟨65, 66, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_5 :
    lm210b_evBoxOk 28 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_6 :
    lm210b_evBoxOk 28 ⟨67, 68, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_7 :
    lm210b_evBoxOk 28 ⟨68, 69, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_8 :
    lm210b_evBoxOk 28 ⟨69, 70, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_9 :
    lm210b_evBoxOk 28 ⟨70, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_10 :
    lm210b_evBoxOk 28 ⟨71, 72, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_11 :
    lm210b_evBoxOk 28 ⟨72, 73, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_12 :
    lm210b_evBoxOk 28 ⟨73, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_13 :
    lm210b_evBoxOk 28 ⟨75, 77, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_14 :
    lm210b_evBoxOk 28 ⟨154, 157, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_15 :
    lm210b_evBoxOk 28 ⟨157, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      28 40 1 29 1 lm210b_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev28_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm210b_ev30_0 :
    lm210b_evBoxOk 30 ⟨31, 32, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_1 :
    lm210b_evBoxOk 30 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_2 :
    lm210b_evBoxOk 30 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_3 :
    lm210b_evBoxOk 30 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_4 :
    lm210b_evBoxOk 30 ⟨70, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_5 :
    lm210b_evBoxOk 30 ⟨71, 72, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_6 :
    lm210b_evBoxOk 30 ⟨72, 73, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_7 :
    lm210b_evBoxOk 30 ⟨73, 74, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_8 :
    lm210b_evBoxOk 30 ⟨74, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_9 :
    lm210b_evBoxOk 30 ⟨75, 76, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_10 :
    lm210b_evBoxOk 30 ⟨76, 77, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_11 :
    lm210b_evBoxOk 30 ⟨77, 78, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_12 :
    lm210b_evBoxOk 30 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      30 40 1 31 1 lm210b_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev30_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm210b_ev32_0 :
    lm210b_evBoxOk 32 ⟨33, 34, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_1 :
    lm210b_evBoxOk 32 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_2 :
    lm210b_evBoxOk 32 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_3 :
    lm210b_evBoxOk 32 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_4 :
    lm210b_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_5 :
    lm210b_evBoxOk 32 ⟨76, 77, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_6 :
    lm210b_evBoxOk 32 ⟨77, 78, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_7 :
    lm210b_evBoxOk 32 ⟨78, 79, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_8 :
    lm210b_evBoxOk 32 ⟨79, 80, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      32 40 1 33 1 lm210b_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev32_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm210b_ev34_0 :
    lm210b_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev34_1 :
    lm210b_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev34_2 :
    lm210b_evBoxOk 34 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev34_3 :
    lm210b_evBoxOk 34 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev34_4 :
    lm210b_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      34 40 1 35 1 lm210b_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm210b_ev36_0 :
    lm210b_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev36_1 :
    lm210b_evBoxOk 36 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev36_2 :
    lm210b_evBoxOk 36 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      36 40 1 37 1 lm210b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm210b_ev38_0 :
    lm210b_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      38 40 1 39 1 lm210b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm210b_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      2018 2024 4385 4410 4000
      40 1 lm210b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm210b_ev0_ok
  | 1 => exact lm210b_ev2_ok
  | 2 => exact lm210b_ev4_ok
  | 3 => exact lm210b_ev6_ok
  | 4 => exact lm210b_ev8_ok
  | 5 => exact lm210b_ev10_ok
  | 6 => exact lm210b_ev12_ok
  | 7 => exact lm210b_ev14_ok
  | 8 => exact lm210b_ev16_ok
  | 9 => exact lm210b_ev18_ok
  | 10 => exact lm210b_ev20_ok
  | 11 => exact lm210b_ev22_ok
  | 12 => exact lm210b_ev24_ok
  | 13 => exact lm210b_ev26_ok
  | 14 => exact lm210b_ev28_ok
  | 15 => exact lm210b_ev30_ok
  | 16 => exact lm210b_ev32_ok
  | 17 => exact lm210b_ev34_ok
  | 18 => exact lm210b_ev36_ok
  | 19 => exact lm210b_ev38_ok
  | _ + 20 => simp [lm210b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
