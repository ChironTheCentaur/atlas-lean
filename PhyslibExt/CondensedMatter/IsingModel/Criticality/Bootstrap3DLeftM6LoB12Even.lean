/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Even1

/-!
# Mixed Even Continuum (Final) for `[0.5145, 0.5170] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..18]` for `lm6LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB12_ev14_0 :
    lm6LoB12_evBoxOk 14 ⟨30, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev14_1 :
    lm6LoB12_evBoxOk 14 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev14_2 :
    lm6LoB12_evBoxOk 14 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev14_3 :
    lm6LoB12_evBoxOk 14 ⟨35, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev14_4 :
    lm6LoB12_evBoxOk 14 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_m11 lm6LoB12_m12 lm6LoB12_m22
      lm6LoB12_m11Col lm6LoB12_m12Col lm6LoB12_m22Col
      lm6LoB12_hsI lm6LoB12_hσI lm6LoB12_heI
      14 20 1 15 1 lm6LoB12_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev14_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_ev16_0 :
    lm6LoB12_evBoxOk 16 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev16_1 :
    lm6LoB12_evBoxOk 16 ⟨18, 19, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev16_2 :
    lm6LoB12_evBoxOk 16 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_m11 lm6LoB12_m12 lm6LoB12_m22
      lm6LoB12_m11Col lm6LoB12_m12Col lm6LoB12_m22Col
      lm6LoB12_hsI lm6LoB12_hσI lm6LoB12_heI
      16 20 1 17 1 lm6LoB12_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev16_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_ev18_0 :
    lm6LoB12_evBoxOk 18 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB12_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_m11 lm6LoB12_m12 lm6LoB12_m22
      lm6LoB12_m11Col lm6LoB12_m12Col lm6LoB12_m22Col
      lm6LoB12_hsI lm6LoB12_hσI lm6LoB12_heI
      18 20 1 19 1 lm6LoB12_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6LoB12_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoB12_m11 lm6LoB12_m12 lm6LoB12_m22
      lm6LoB12_m11Col lm6LoB12_m12Col lm6LoB12_m22Col
      1029 1034 1600 1700 2000
      20 1 lm6LoB12_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6LoB12_ev0_ok
  | 1 => exact lm6LoB12_ev2_ok
  | 2 => exact lm6LoB12_ev4_ok
  | 3 => exact lm6LoB12_ev6_ok
  | 4 => exact lm6LoB12_ev8_ok
  | 5 => exact lm6LoB12_ev10_ok
  | 6 => exact lm6LoB12_ev12_ok
  | 7 => exact lm6LoB12_ev14_ok
  | 8 => exact lm6LoB12_ev16_ok
  | 9 => exact lm6LoB12_ev18_ok
  | _ + 10 => simp [lm6LoB12_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
