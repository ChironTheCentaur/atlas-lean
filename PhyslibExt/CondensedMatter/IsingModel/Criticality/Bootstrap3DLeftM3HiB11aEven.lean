/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aEven3

/-!
# Mixed Even Continuum (Final) for `[0.5090, 0.5120] x [1.0875, 1.11875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..30]` for `lm3HiB11a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11a_ev14_0 :
    lm3HiB11a_evBoxOk 14 ⟨15, 16, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_1 :
    lm3HiB11a_evBoxOk 14 ⟨16, 17, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_2 :
    lm3HiB11a_evBoxOk 14 ⟨17, 18, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_3 :
    lm3HiB11a_evBoxOk 14 ⟨18, 19, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_4 :
    lm3HiB11a_evBoxOk 14 ⟨19, 20, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_5 :
    lm3HiB11a_evBoxOk 14 ⟨20, 21, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_6 :
    lm3HiB11a_evBoxOk 14 ⟨21, 23, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_7 :
    lm3HiB11a_evBoxOk 14 ⟨23, 25, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_8 :
    lm3HiB11a_evBoxOk 14 ⟨25, 27, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_9 :
    lm3HiB11a_evBoxOk 14 ⟨27, 29, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_10 :
    lm3HiB11a_evBoxOk 14 ⟨58, 61, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_11 :
    lm3HiB11a_evBoxOk 14 ⟨61, 64, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      14 32 1 15 1 lm3HiB11a_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev14_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev16_0 :
    lm3HiB11a_evBoxOk 16 ⟨17, 18, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_1 :
    lm3HiB11a_evBoxOk 16 ⟨18, 19, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_2 :
    lm3HiB11a_evBoxOk 16 ⟨19, 20, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_3 :
    lm3HiB11a_evBoxOk 16 ⟨20, 22, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_4 :
    lm3HiB11a_evBoxOk 16 ⟨22, 24, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_5 :
    lm3HiB11a_evBoxOk 16 ⟨24, 26, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_6 :
    lm3HiB11a_evBoxOk 16 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_7 :
    lm3HiB11a_evBoxOk 16 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_8 :
    lm3HiB11a_evBoxOk 16 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      16 32 1 17 1 lm3HiB11a_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev16_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev18_0 :
    lm3HiB11a_evBoxOk 18 ⟨19, 20, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev18_1 :
    lm3HiB11a_evBoxOk 18 ⟨20, 21, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev18_2 :
    lm3HiB11a_evBoxOk 18 ⟨21, 23, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev18_3 :
    lm3HiB11a_evBoxOk 18 ⟨23, 25, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev18_4 :
    lm3HiB11a_evBoxOk 18 ⟨25, 27, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev18_5 :
    lm3HiB11a_evBoxOk 18 ⟨27, 29, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev18_6 :
    lm3HiB11a_evBoxOk 18 ⟨29, 32, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      18 32 1 19 1 lm3HiB11a_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev18_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev20_0 :
    lm3HiB11a_evBoxOk 20 ⟨21, 22, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev20_1 :
    lm3HiB11a_evBoxOk 20 ⟨22, 24, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev20_2 :
    lm3HiB11a_evBoxOk 20 ⟨24, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev20_3 :
    lm3HiB11a_evBoxOk 20 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev20_4 :
    lm3HiB11a_evBoxOk 20 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev20_5 :
    lm3HiB11a_evBoxOk 20 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      20 32 1 21 1 lm3HiB11a_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev20_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev22_0 :
    lm3HiB11a_evBoxOk 22 ⟨23, 24, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev22_1 :
    lm3HiB11a_evBoxOk 22 ⟨24, 26, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev22_2 :
    lm3HiB11a_evBoxOk 22 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev22_3 :
    lm3HiB11a_evBoxOk 22 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev22_4 :
    lm3HiB11a_evBoxOk 22 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      22 32 1 23 1 lm3HiB11a_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev22_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev24_0 :
    lm3HiB11a_evBoxOk 24 ⟨25, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev24_1 :
    lm3HiB11a_evBoxOk 24 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev24_2 :
    lm3HiB11a_evBoxOk 24 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev24_3 :
    lm3HiB11a_evBoxOk 24 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      24 32 1 25 1 lm3HiB11a_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev24_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev26_0 :
    lm3HiB11a_evBoxOk 26 ⟨27, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev26_1 :
    lm3HiB11a_evBoxOk 26 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev26_2 :
    lm3HiB11a_evBoxOk 26 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      26 32 1 27 1 lm3HiB11a_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev26_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev28_0 :
    lm3HiB11a_evBoxOk 28 ⟨29, 31, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev28_1 :
    lm3HiB11a_evBoxOk 28 ⟨31, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      28 32 1 29 1 lm3HiB11a_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev28_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev30_0 :
    lm3HiB11a_evBoxOk 30 ⟨31, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      30 32 1 31 1 lm3HiB11a_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev30_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3HiB11a_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      2036 2048 4350 4475 4000
      32 1 lm3HiB11a_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3HiB11a_ev0_ok
  | 1 => exact lm3HiB11a_ev2_ok
  | 2 => exact lm3HiB11a_ev4_ok
  | 3 => exact lm3HiB11a_ev6_ok
  | 4 => exact lm3HiB11a_ev8_ok
  | 5 => exact lm3HiB11a_ev10_ok
  | 6 => exact lm3HiB11a_ev12_ok
  | 7 => exact lm3HiB11a_ev14_ok
  | 8 => exact lm3HiB11a_ev16_ok
  | 9 => exact lm3HiB11a_ev18_ok
  | 10 => exact lm3HiB11a_ev20_ok
  | 11 => exact lm3HiB11a_ev22_ok
  | 12 => exact lm3HiB11a_ev24_ok
  | 13 => exact lm3HiB11a_ev26_ok
  | 14 => exact lm3HiB11a_ev28_ok
  | 15 => exact lm3HiB11a_ev30_ok
  | _ + 16 => simp [lm3HiB11a_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
