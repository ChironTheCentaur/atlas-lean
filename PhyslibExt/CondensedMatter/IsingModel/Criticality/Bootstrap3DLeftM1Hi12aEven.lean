/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aEven3

/-!
# Mixed Even Continuum (Final) for `[0.5030, 0.5060] x [1.0000, 1.0225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..34]` for `lm1Hi12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12a_ev18_0 :
    lm1Hi12a_evBoxOk 18 ⟨19, 20, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_1 :
    lm1Hi12a_evBoxOk 18 ⟨20, 21, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_2 :
    lm1Hi12a_evBoxOk 18 ⟨21, 23, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_3 :
    lm1Hi12a_evBoxOk 18 ⟨23, 25, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_4 :
    lm1Hi12a_evBoxOk 18 ⟨25, 27, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_5 :
    lm1Hi12a_evBoxOk 18 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_6 :
    lm1Hi12a_evBoxOk 18 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_7 :
    lm1Hi12a_evBoxOk 18 ⟨31, 33, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_8 :
    lm1Hi12a_evBoxOk 18 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      18 36 1 19 1 lm1Hi12a_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev18_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev20_0 :
    lm1Hi12a_evBoxOk 20 ⟨21, 22, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_1 :
    lm1Hi12a_evBoxOk 20 ⟨22, 24, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_2 :
    lm1Hi12a_evBoxOk 20 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_3 :
    lm1Hi12a_evBoxOk 20 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_4 :
    lm1Hi12a_evBoxOk 20 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_5 :
    lm1Hi12a_evBoxOk 20 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_6 :
    lm1Hi12a_evBoxOk 20 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_7 :
    lm1Hi12a_evBoxOk 20 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      20 36 1 21 1 lm1Hi12a_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev20_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev22_0 :
    lm1Hi12a_evBoxOk 22 ⟨23, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev22_1 :
    lm1Hi12a_evBoxOk 22 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev22_2 :
    lm1Hi12a_evBoxOk 22 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev22_3 :
    lm1Hi12a_evBoxOk 22 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev22_4 :
    lm1Hi12a_evBoxOk 22 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev22_5 :
    lm1Hi12a_evBoxOk 22 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev22_6 :
    lm1Hi12a_evBoxOk 22 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      22 36 1 23 1 lm1Hi12a_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev22_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev24_0 :
    lm1Hi12a_evBoxOk 24 ⟨25, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev24_1 :
    lm1Hi12a_evBoxOk 24 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev24_2 :
    lm1Hi12a_evBoxOk 24 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev24_3 :
    lm1Hi12a_evBoxOk 24 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev24_4 :
    lm1Hi12a_evBoxOk 24 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev24_5 :
    lm1Hi12a_evBoxOk 24 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      24 36 1 25 1 lm1Hi12a_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev24_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev26_0 :
    lm1Hi12a_evBoxOk 26 ⟨27, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev26_1 :
    lm1Hi12a_evBoxOk 26 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev26_2 :
    lm1Hi12a_evBoxOk 26 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev26_3 :
    lm1Hi12a_evBoxOk 26 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev26_4 :
    lm1Hi12a_evBoxOk 26 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      26 36 1 27 1 lm1Hi12a_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev26_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev28_0 :
    lm1Hi12a_evBoxOk 28 ⟨29, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev28_1 :
    lm1Hi12a_evBoxOk 28 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev28_2 :
    lm1Hi12a_evBoxOk 28 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev28_3 :
    lm1Hi12a_evBoxOk 28 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      28 36 1 29 1 lm1Hi12a_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev28_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev30_0 :
    lm1Hi12a_evBoxOk 30 ⟨31, 33, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev30_1 :
    lm1Hi12a_evBoxOk 30 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev30_2 :
    lm1Hi12a_evBoxOk 30 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      30 36 1 31 1 lm1Hi12a_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev30_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev32_0 :
    lm1Hi12a_evBoxOk 32 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev32_1 :
    lm1Hi12a_evBoxOk 32 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      32 36 1 33 1 lm1Hi12a_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev32_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev34_0 :
    lm1Hi12a_evBoxOk 34 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      34 36 1 35 1 lm1Hi12a_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev34_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1Hi12a_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      1006 1012 2000 2045 2000
      36 1 lm1Hi12a_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1Hi12a_ev0_ok
  | 1 => exact lm1Hi12a_ev2_ok
  | 2 => exact lm1Hi12a_ev4_ok
  | 3 => exact lm1Hi12a_ev6_ok
  | 4 => exact lm1Hi12a_ev8_ok
  | 5 => exact lm1Hi12a_ev10_ok
  | 6 => exact lm1Hi12a_ev12_ok
  | 7 => exact lm1Hi12a_ev14_ok
  | 8 => exact lm1Hi12a_ev16_ok
  | 9 => exact lm1Hi12a_ev18_ok
  | 10 => exact lm1Hi12a_ev20_ok
  | 11 => exact lm1Hi12a_ev22_ok
  | 12 => exact lm1Hi12a_ev24_ok
  | 13 => exact lm1Hi12a_ev26_ok
  | 14 => exact lm1Hi12a_ev28_ok
  | 15 => exact lm1Hi12a_ev30_ok
  | 16 => exact lm1Hi12a_ev32_ok
  | 17 => exact lm1Hi12a_ev34_ok
  | _ + 18 => simp [lm1Hi12a_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
