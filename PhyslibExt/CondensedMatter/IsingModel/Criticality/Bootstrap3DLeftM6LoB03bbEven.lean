/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bbEven2

/-!
# Mixed Even Continuum (Final) for `[0.5120, 0.5145] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..18]` for `lm6LoB03bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB03bb_ev10_0 :
    lm6LoB03bb_evBoxOk 10 ⟨22, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_1 :
    lm6LoB03bb_evBoxOk 10 ⟨23, 24, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_2 :
    lm6LoB03bb_evBoxOk 10 ⟨24, 25, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_3 :
    lm6LoB03bb_evBoxOk 10 ⟨25, 27, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_4 :
    lm6LoB03bb_evBoxOk 10 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_5 :
    lm6LoB03bb_evBoxOk 10 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_6 :
    lm6LoB03bb_evBoxOk 10 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_7 :
    lm6LoB03bb_evBoxOk 10 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_8 :
    lm6LoB03bb_evBoxOk 10 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_9 :
    lm6LoB03bb_evBoxOk 10 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      10 20 1 11 1 lm6LoB03bb_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev10_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB03bb_ev12_0 :
    lm6LoB03bb_evBoxOk 12 ⟨26, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev12_1 :
    lm6LoB03bb_evBoxOk 12 ⟨27, 29, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev12_2 :
    lm6LoB03bb_evBoxOk 12 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev12_3 :
    lm6LoB03bb_evBoxOk 12 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev12_4 :
    lm6LoB03bb_evBoxOk 12 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev12_5 :
    lm6LoB03bb_evBoxOk 12 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev12_6 :
    lm6LoB03bb_evBoxOk 12 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      12 20 1 13 1 lm6LoB03bb_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev12_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB03bb_ev14_0 :
    lm6LoB03bb_evBoxOk 14 ⟨30, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev14_1 :
    lm6LoB03bb_evBoxOk 14 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev14_2 :
    lm6LoB03bb_evBoxOk 14 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev14_3 :
    lm6LoB03bb_evBoxOk 14 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev14_4 :
    lm6LoB03bb_evBoxOk 14 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      14 20 1 15 1 lm6LoB03bb_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev14_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB03bb_ev16_0 :
    lm6LoB03bb_evBoxOk 16 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev16_1 :
    lm6LoB03bb_evBoxOk 16 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev16_2 :
    lm6LoB03bb_evBoxOk 16 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      16 20 1 17 1 lm6LoB03bb_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev16_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB03bb_ev18_0 :
    lm6LoB03bb_evBoxOk 18 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB03bb_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      lm6LoB03bb_hsI lm6LoB03bb_hσI lm6LoB03bb_heI
      18 20 1 19 1 lm6LoB03bb_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB03bb_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6LoB03bb_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoB03bb_m11 lm6LoB03bb_m12 lm6LoB03bb_m22
      lm6LoB03bb_m11Col lm6LoB03bb_m12Col lm6LoB03bb_m22Col
      1024 1029 1775 1800 2000
      20 1 lm6LoB03bb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6LoB03bb_ev0_ok
  | 1 => exact lm6LoB03bb_ev2_ok
  | 2 => exact lm6LoB03bb_ev4_ok
  | 3 => exact lm6LoB03bb_ev6_ok
  | 4 => exact lm6LoB03bb_ev8_ok
  | 5 => exact lm6LoB03bb_ev10_ok
  | 6 => exact lm6LoB03bb_ev12_ok
  | 7 => exact lm6LoB03bb_ev14_ok
  | 8 => exact lm6LoB03bb_ev16_ok
  | 9 => exact lm6LoB03bb_ev18_ok
  | _ + 10 => simp [lm6LoB03bb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
