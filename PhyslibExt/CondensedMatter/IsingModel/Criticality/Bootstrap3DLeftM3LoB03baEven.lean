/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03baEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03baEven1

/-!
# Mixed Even Continuum (Final) for `[0.5060, 0.5090] x [0.8750, 0.8875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..22]` for `lm3LoB03ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB03ba_ev12_0 :
    lm3LoB03ba_evBoxOk 12 ⟨26, 27, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_1 :
    lm3LoB03ba_evBoxOk 12 ⟨27, 28, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_2 :
    lm3LoB03ba_evBoxOk 12 ⟨14, 15, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_3 :
    lm3LoB03ba_evBoxOk 12 ⟨15, 16, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_4 :
    lm3LoB03ba_evBoxOk 12 ⟨16, 17, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_5 :
    lm3LoB03ba_evBoxOk 12 ⟨17, 18, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_6 :
    lm3LoB03ba_evBoxOk 12 ⟨18, 19, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_7 :
    lm3LoB03ba_evBoxOk 12 ⟨19, 20, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_8 :
    lm3LoB03ba_evBoxOk 12 ⟨20, 21, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_9 :
    lm3LoB03ba_evBoxOk 12 ⟨21, 22, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_10 :
    lm3LoB03ba_evBoxOk 12 ⟨22, 23, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_11 :
    lm3LoB03ba_evBoxOk 12 ⟨23, 24, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      12 24 1 13 1 lm3LoB03ba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev12_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03ba_ev14_0 :
    lm3LoB03ba_evBoxOk 14 ⟨30, 31, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_1 :
    lm3LoB03ba_evBoxOk 14 ⟨31, 33, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_2 :
    lm3LoB03ba_evBoxOk 14 ⟨33, 35, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_3 :
    lm3LoB03ba_evBoxOk 14 ⟨35, 37, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_4 :
    lm3LoB03ba_evBoxOk 14 ⟨37, 39, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_5 :
    lm3LoB03ba_evBoxOk 14 ⟨39, 41, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_6 :
    lm3LoB03ba_evBoxOk 14 ⟨41, 43, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_7 :
    lm3LoB03ba_evBoxOk 14 ⟨43, 45, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_8 :
    lm3LoB03ba_evBoxOk 14 ⟨45, 48, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      14 24 1 15 1 lm3LoB03ba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev14_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03ba_ev16_0 :
    lm3LoB03ba_evBoxOk 16 ⟨17, 18, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev16_1 :
    lm3LoB03ba_evBoxOk 16 ⟨18, 19, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev16_2 :
    lm3LoB03ba_evBoxOk 16 ⟨19, 20, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev16_3 :
    lm3LoB03ba_evBoxOk 16 ⟨20, 21, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev16_4 :
    lm3LoB03ba_evBoxOk 16 ⟨21, 22, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev16_5 :
    lm3LoB03ba_evBoxOk 16 ⟨22, 24, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      16 24 1 17 1 lm3LoB03ba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev16_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03ba_ev18_0 :
    lm3LoB03ba_evBoxOk 18 ⟨19, 20, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev18_1 :
    lm3LoB03ba_evBoxOk 18 ⟨20, 21, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev18_2 :
    lm3LoB03ba_evBoxOk 18 ⟨21, 22, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev18_3 :
    lm3LoB03ba_evBoxOk 18 ⟨22, 24, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      18 24 1 19 1 lm3LoB03ba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev18_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03ba_ev20_0 :
    lm3LoB03ba_evBoxOk 20 ⟨21, 22, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev20_1 :
    lm3LoB03ba_evBoxOk 20 ⟨22, 23, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev20_2 :
    lm3LoB03ba_evBoxOk 20 ⟨23, 24, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      20 24 1 21 1 lm3LoB03ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev20_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB03ba_ev22_0 :
    lm3LoB03ba_evBoxOk 22 ⟨23, 24, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB03ba_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      lm3LoB03ba_hsI lm3LoB03ba_hσI lm3LoB03ba_heI
      22 24 1 23 1 lm3LoB03ba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB03ba_ev22_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3LoB03ba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoB03ba_m11 lm3LoB03ba_m12 lm3LoB03ba_m22
      lm3LoB03ba_m11Col lm3LoB03ba_m12Col lm3LoB03ba_m22Col
      1012 1018 1750 1775 2000
      24 1 lm3LoB03ba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3LoB03ba_ev0_ok
  | 1 => exact lm3LoB03ba_ev2_ok
  | 2 => exact lm3LoB03ba_ev4_ok
  | 3 => exact lm3LoB03ba_ev6_ok
  | 4 => exact lm3LoB03ba_ev8_ok
  | 5 => exact lm3LoB03ba_ev10_ok
  | 6 => exact lm3LoB03ba_ev12_ok
  | 7 => exact lm3LoB03ba_ev14_ok
  | 8 => exact lm3LoB03ba_ev16_ok
  | 9 => exact lm3LoB03ba_ev18_ok
  | 10 => exact lm3LoB03ba_ev20_ok
  | 11 => exact lm3LoB03ba_ev22_ok
  | _ + 12 => simp [lm3LoB03ba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
