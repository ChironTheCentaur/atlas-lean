/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20abEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20abEven1

/-!
# Mixed Even Continuum (Final) for `[0.5132, 0.5145] x [0.5200, 0.5275]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..18]` for `lm6LoAL20ab` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAL20ab_ev6_0 :
    lm6LoAL20ab_evBoxOk 6 ⟨28, 29, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_1 :
    lm6LoAL20ab_evBoxOk 6 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_2 :
    lm6LoAL20ab_evBoxOk 6 ⟨30, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_3 :
    lm6LoAL20ab_evBoxOk 6 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_4 :
    lm6LoAL20ab_evBoxOk 6 ⟨33, 35, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_5 :
    lm6LoAL20ab_evBoxOk 6 ⟨35, 37, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_6 :
    lm6LoAL20ab_evBoxOk 6 ⟨37, 39, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_7 :
    lm6LoAL20ab_evBoxOk 6 ⟨39, 43, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_8 :
    lm6LoAL20ab_evBoxOk 6 ⟨43, 47, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_9 :
    lm6LoAL20ab_evBoxOk 6 ⟨47, 51, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_10 :
    lm6LoAL20ab_evBoxOk 6 ⟨51, 55, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_11 :
    lm6LoAL20ab_evBoxOk 6 ⟨55, 59, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_12 :
    lm6LoAL20ab_evBoxOk 6 ⟨59, 67, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_13 :
    lm6LoAL20ab_evBoxOk 6 ⟨134, 147, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_14 :
    lm6LoAL20ab_evBoxOk 6 ⟨147, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      lm6LoAL20ab_hsI lm6LoAL20ab_hσI lm6LoAL20ab_heI
      6 20 1 7 1 lm6LoAL20ab_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev6_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_ev8_0 :
    lm6LoAL20ab_evBoxOk 8 ⟨18, 19, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_1 :
    lm6LoAL20ab_evBoxOk 8 ⟨19, 20, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_2 :
    lm6LoAL20ab_evBoxOk 8 ⟨20, 21, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_3 :
    lm6LoAL20ab_evBoxOk 8 ⟨21, 23, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_4 :
    lm6LoAL20ab_evBoxOk 8 ⟨23, 25, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_5 :
    lm6LoAL20ab_evBoxOk 8 ⟨25, 27, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_6 :
    lm6LoAL20ab_evBoxOk 8 ⟨27, 29, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_7 :
    lm6LoAL20ab_evBoxOk 8 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_8 :
    lm6LoAL20ab_evBoxOk 8 ⟨31, 35, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_9 :
    lm6LoAL20ab_evBoxOk 8 ⟨35, 40, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      lm6LoAL20ab_hsI lm6LoAL20ab_hσI lm6LoAL20ab_heI
      8 20 1 9 1 lm6LoAL20ab_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev8_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_ev10_0 :
    lm6LoAL20ab_evBoxOk 10 ⟨22, 23, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev10_1 :
    lm6LoAL20ab_evBoxOk 10 ⟨23, 25, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev10_2 :
    lm6LoAL20ab_evBoxOk 10 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev10_3 :
    lm6LoAL20ab_evBoxOk 10 ⟨27, 29, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev10_4 :
    lm6LoAL20ab_evBoxOk 10 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev10_5 :
    lm6LoAL20ab_evBoxOk 10 ⟨31, 35, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev10_6 :
    lm6LoAL20ab_evBoxOk 10 ⟨35, 40, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      lm6LoAL20ab_hsI lm6LoAL20ab_hσI lm6LoAL20ab_heI
      10 20 1 11 1 lm6LoAL20ab_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev10_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_ev12_0 :
    lm6LoAL20ab_evBoxOk 12 ⟨13, 14, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev12_1 :
    lm6LoAL20ab_evBoxOk 12 ⟨14, 15, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev12_2 :
    lm6LoAL20ab_evBoxOk 12 ⟨15, 16, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev12_3 :
    lm6LoAL20ab_evBoxOk 12 ⟨16, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev12_4 :
    lm6LoAL20ab_evBoxOk 12 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      lm6LoAL20ab_hsI lm6LoAL20ab_hσI lm6LoAL20ab_heI
      12 20 1 13 1 lm6LoAL20ab_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev12_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_ev14_0 :
    lm6LoAL20ab_evBoxOk 14 ⟨15, 16, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev14_1 :
    lm6LoAL20ab_evBoxOk 14 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev14_2 :
    lm6LoAL20ab_evBoxOk 14 ⟨17, 19, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev14_3 :
    lm6LoAL20ab_evBoxOk 14 ⟨19, 20, 1, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      lm6LoAL20ab_hsI lm6LoAL20ab_hσI lm6LoAL20ab_heI
      14 20 1 15 1 lm6LoAL20ab_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev14_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_ev16_0 :
    lm6LoAL20ab_evBoxOk 16 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev16_1 :
    lm6LoAL20ab_evBoxOk 16 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      lm6LoAL20ab_hsI lm6LoAL20ab_hσI lm6LoAL20ab_heI
      16 20 1 17 1 lm6LoAL20ab_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev16_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_ev18_0 :
    lm6LoAL20ab_evBoxOk 18 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      lm6LoAL20ab_hsI lm6LoAL20ab_hσI lm6LoAL20ab_heI
      18 20 1 19 1 lm6LoAL20ab_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6LoAL20ab_even_ok :
    checkEvenContinuumFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_m11 lm6LoAL20ab_m12 lm6LoAL20ab_m22
      lm6LoAL20ab_m11Col lm6LoAL20ab_m12Col lm6LoAL20ab_m22Col
      2053 2058 2080 2110 4000
      20 1 lm6LoAL20ab_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6LoAL20ab_ev0_ok
  | 1 => exact lm6LoAL20ab_ev2_ok
  | 2 => exact lm6LoAL20ab_ev4_ok
  | 3 => exact lm6LoAL20ab_ev6_ok
  | 4 => exact lm6LoAL20ab_ev8_ok
  | 5 => exact lm6LoAL20ab_ev10_ok
  | 6 => exact lm6LoAL20ab_ev12_ok
  | 7 => exact lm6LoAL20ab_ev14_ok
  | 8 => exact lm6LoAL20ab_ev16_ok
  | 9 => exact lm6LoAL20ab_ev18_ok
  | _ + 10 => simp [lm6LoAL20ab_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
