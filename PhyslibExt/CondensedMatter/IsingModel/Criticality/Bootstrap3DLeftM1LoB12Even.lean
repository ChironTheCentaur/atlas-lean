/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB12Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB12Even0

/-!
# Mixed Even Continuum (Final) for `[0.5030, 0.5060] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..18]` for `lm1LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB12_ev10_0 :
    lm1LoB12_evBoxOk 10 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_1 :
    lm1LoB12_evBoxOk 10 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_2 :
    lm1LoB12_evBoxOk 10 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_3 :
    lm1LoB12_evBoxOk 10 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_4 :
    lm1LoB12_evBoxOk 10 ⟨29, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_5 :
    lm1LoB12_evBoxOk 10 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_6 :
    lm1LoB12_evBoxOk 10 ⟨33, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_7 :
    lm1LoB12_evBoxOk 10 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      10 20 1 11 1 lm1LoB12_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev10_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev12_0 :
    lm1LoB12_evBoxOk 12 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev12_1 :
    lm1LoB12_evBoxOk 12 ⟨14, 15, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev12_2 :
    lm1LoB12_evBoxOk 12 ⟨15, 16, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev12_3 :
    lm1LoB12_evBoxOk 12 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev12_4 :
    lm1LoB12_evBoxOk 12 ⟨17, 19, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev12_5 :
    lm1LoB12_evBoxOk 12 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      12 20 1 13 1 lm1LoB12_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev12_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev14_0 :
    lm1LoB12_evBoxOk 14 ⟨15, 16, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev14_1 :
    lm1LoB12_evBoxOk 14 ⟨16, 17, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev14_2 :
    lm1LoB12_evBoxOk 14 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev14_3 :
    lm1LoB12_evBoxOk 14 ⟨18, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      14 20 1 15 1 lm1LoB12_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev14_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev16_0 :
    lm1LoB12_evBoxOk 16 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev16_1 :
    lm1LoB12_evBoxOk 16 ⟨18, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      16 20 1 17 1 lm1LoB12_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev16_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB12_ev18_0 :
    lm1LoB12_evBoxOk 18 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB12_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      lm1LoB12_hsI lm1LoB12_hσI lm1LoB12_heI
      18 20 1 19 1 lm1LoB12_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB12_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1LoB12_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1LoB12_m11 lm1LoB12_m12 lm1LoB12_m22
      lm1LoB12_m11Col lm1LoB12_m12Col lm1LoB12_m22Col
      503 506 800 850 1000
      20 1 lm1LoB12_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1LoB12_ev0_ok
  | 1 => exact lm1LoB12_ev2_ok
  | 2 => exact lm1LoB12_ev4_ok
  | 3 => exact lm1LoB12_ev6_ok
  | 4 => exact lm1LoB12_ev8_ok
  | 5 => exact lm1LoB12_ev10_ok
  | 6 => exact lm1LoB12_ev12_ok
  | 7 => exact lm1LoB12_ev14_ok
  | 8 => exact lm1LoB12_ev16_ok
  | 9 => exact lm1LoB12_ev18_ok
  | _ + 10 => simp [lm1LoB12_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
