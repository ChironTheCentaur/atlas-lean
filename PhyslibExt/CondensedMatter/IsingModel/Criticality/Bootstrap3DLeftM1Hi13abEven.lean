/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abEven3

/-!
# Mixed Even Continuum (Final) for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..34]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_ev26_0 :
    lm1Hi13ab_evBoxOk 26 ⟨27, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev26_1 :
    lm1Hi13ab_evBoxOk 26 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev26_2 :
    lm1Hi13ab_evBoxOk 26 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev26_3 :
    lm1Hi13ab_evBoxOk 26 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev26_4 :
    lm1Hi13ab_evBoxOk 26 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      26 36 1 27 1 lm1Hi13ab_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev26_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_ev28_0 :
    lm1Hi13ab_evBoxOk 28 ⟨29, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev28_1 :
    lm1Hi13ab_evBoxOk 28 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev28_2 :
    lm1Hi13ab_evBoxOk 28 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev28_3 :
    lm1Hi13ab_evBoxOk 28 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      28 36 1 29 1 lm1Hi13ab_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev28_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_ev30_0 :
    lm1Hi13ab_evBoxOk 30 ⟨31, 33, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev30_1 :
    lm1Hi13ab_evBoxOk 30 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev30_2 :
    lm1Hi13ab_evBoxOk 30 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      30 36 1 31 1 lm1Hi13ab_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev30_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_ev32_0 :
    lm1Hi13ab_evBoxOk 32 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev32_1 :
    lm1Hi13ab_evBoxOk 32 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      32 36 1 33 1 lm1Hi13ab_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev32_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_ev34_0 :
    lm1Hi13ab_evBoxOk 34 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      34 36 1 35 1 lm1Hi13ab_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev34_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1Hi13ab_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      2012 2018 4225 4360 4000
      36 1 lm1Hi13ab_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1Hi13ab_ev0_ok
  | 1 => exact lm1Hi13ab_ev2_ok
  | 2 => exact lm1Hi13ab_ev4_ok
  | 3 => exact lm1Hi13ab_ev6_ok
  | 4 => exact lm1Hi13ab_ev8_ok
  | 5 => exact lm1Hi13ab_ev10_ok
  | 6 => exact lm1Hi13ab_ev12_ok
  | 7 => exact lm1Hi13ab_ev14_ok
  | 8 => exact lm1Hi13ab_ev16_ok
  | 9 => exact lm1Hi13ab_ev18_ok
  | 10 => exact lm1Hi13ab_ev20_ok
  | 11 => exact lm1Hi13ab_ev22_ok
  | 12 => exact lm1Hi13ab_ev24_ok
  | 13 => exact lm1Hi13ab_ev26_ok
  | 14 => exact lm1Hi13ab_ev28_ok
  | 15 => exact lm1Hi13ab_ev30_ok
  | 16 => exact lm1Hi13ab_ev32_ok
  | 17 => exact lm1Hi13ab_ev34_ok
  | _ + 18 => simp [lm1Hi13ab_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
