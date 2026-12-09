/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20Even1

/-!
# Mixed Even Continuum (Final) for `[0.5145, 0.5170] x [0.5200, 0.5350]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..18]` for `lm6LoAR20` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAR20_ev6_0 :
    lm6LoAR20_evBoxOk 6 ⟨56, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_1 :
    lm6LoAR20_evBoxOk 6 ⟨57, 59, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_2 :
    lm6LoAR20_evBoxOk 6 ⟨59, 61, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_3 :
    lm6LoAR20_evBoxOk 6 ⟨61, 65, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_4 :
    lm6LoAR20_evBoxOk 6 ⟨65, 69, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_5 :
    lm6LoAR20_evBoxOk 6 ⟨69, 73, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_6 :
    lm6LoAR20_evBoxOk 6 ⟨73, 77, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_7 :
    lm6LoAR20_evBoxOk 6 ⟨77, 81, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_8 :
    lm6LoAR20_evBoxOk 6 ⟨81, 89, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_9 :
    lm6LoAR20_evBoxOk 6 ⟨89, 97, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_10 :
    lm6LoAR20_evBoxOk 6 ⟨97, 105, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_11 :
    lm6LoAR20_evBoxOk 6 ⟨105, 113, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_12 :
    lm6LoAR20_evBoxOk 6 ⟨113, 121, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_13 :
    lm6LoAR20_evBoxOk 6 ⟨121, 137, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_14 :
    lm6LoAR20_evBoxOk 6 ⟨274, 297, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_15 :
    lm6LoAR20_evBoxOk 6 ⟨297, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      6 20 1 7 1 lm6LoAR20_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev6_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_ev8_0 :
    lm6LoAR20_evBoxOk 8 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_1 :
    lm6LoAR20_evBoxOk 8 ⟨19, 20, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_2 :
    lm6LoAR20_evBoxOk 8 ⟨20, 21, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_3 :
    lm6LoAR20_evBoxOk 8 ⟨21, 23, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_4 :
    lm6LoAR20_evBoxOk 8 ⟨23, 25, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_5 :
    lm6LoAR20_evBoxOk 8 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_6 :
    lm6LoAR20_evBoxOk 8 ⟨27, 29, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_7 :
    lm6LoAR20_evBoxOk 8 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_8 :
    lm6LoAR20_evBoxOk 8 ⟨31, 35, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_9 :
    lm6LoAR20_evBoxOk 8 ⟨35, 40, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      8 20 1 9 1 lm6LoAR20_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev8_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_ev10_0 :
    lm6LoAR20_evBoxOk 10 ⟨22, 23, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev10_1 :
    lm6LoAR20_evBoxOk 10 ⟨23, 25, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev10_2 :
    lm6LoAR20_evBoxOk 10 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev10_3 :
    lm6LoAR20_evBoxOk 10 ⟨27, 29, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev10_4 :
    lm6LoAR20_evBoxOk 10 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev10_5 :
    lm6LoAR20_evBoxOk 10 ⟨31, 35, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev10_6 :
    lm6LoAR20_evBoxOk 10 ⟨35, 40, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      10 20 1 11 1 lm6LoAR20_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev10_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_ev12_0 :
    lm6LoAR20_evBoxOk 12 ⟨13, 14, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev12_1 :
    lm6LoAR20_evBoxOk 12 ⟨14, 15, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev12_2 :
    lm6LoAR20_evBoxOk 12 ⟨15, 16, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev12_3 :
    lm6LoAR20_evBoxOk 12 ⟨16, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev12_4 :
    lm6LoAR20_evBoxOk 12 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      12 20 1 13 1 lm6LoAR20_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev12_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_ev14_0 :
    lm6LoAR20_evBoxOk 14 ⟨15, 16, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev14_1 :
    lm6LoAR20_evBoxOk 14 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev14_2 :
    lm6LoAR20_evBoxOk 14 ⟨17, 19, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev14_3 :
    lm6LoAR20_evBoxOk 14 ⟨19, 20, 1, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      14 20 1 15 1 lm6LoAR20_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev14_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_ev16_0 :
    lm6LoAR20_evBoxOk 16 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev16_1 :
    lm6LoAR20_evBoxOk 16 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      16 20 1 17 1 lm6LoAR20_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev16_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAR20_ev18_0 :
    lm6LoAR20_evBoxOk 18 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAR20_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      lm6LoAR20_hsI lm6LoAR20_hσI lm6LoAR20_heI
      18 20 1 19 1 lm6LoAR20_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAR20_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6LoAR20_even_ok :
    checkEvenContinuumFast s20_scale 9 s20_sqrt2I
      lm6LoAR20_m11 lm6LoAR20_m12 lm6LoAR20_m22
      lm6LoAR20_m11Col lm6LoAR20_m12Col lm6LoAR20_m22Col
      1029 1034 1040 1070 2000
      20 1 lm6LoAR20_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6LoAR20_ev0_ok
  | 1 => exact lm6LoAR20_ev2_ok
  | 2 => exact lm6LoAR20_ev4_ok
  | 3 => exact lm6LoAR20_ev6_ok
  | 4 => exact lm6LoAR20_ev8_ok
  | 5 => exact lm6LoAR20_ev10_ok
  | 6 => exact lm6LoAR20_ev12_ok
  | 7 => exact lm6LoAR20_ev14_ok
  | 8 => exact lm6LoAR20_ev16_ok
  | 9 => exact lm6LoAR20_ev18_ok
  | _ + 10 => simp [lm6LoAR20_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
