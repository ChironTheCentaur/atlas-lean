/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Even10

/-!
# Mixed Even Continuum (Final) for `[0.501828125, 0.501875] x [1.0905, 1.1055]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..38]` for `lm1CapSl0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl0_ev28_0 :
    lm1CapSl0_evBoxOk 28 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_1 :
    lm1CapSl0_evBoxOk 28 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_2 :
    lm1CapSl0_evBoxOk 28 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_3 :
    lm1CapSl0_evBoxOk 28 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_4 :
    lm1CapSl0_evBoxOk 28 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_5 :
    lm1CapSl0_evBoxOk 28 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_6 :
    lm1CapSl0_evBoxOk 28 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_7 :
    lm1CapSl0_evBoxOk 28 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_8 :
    lm1CapSl0_evBoxOk 28 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_9 :
    lm1CapSl0_evBoxOk 28 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_10 :
    lm1CapSl0_evBoxOk 28 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      28 40 1 29 1 lm1CapSl0_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev28_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl0_ev30_0 :
    lm1CapSl0_evBoxOk 30 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_1 :
    lm1CapSl0_evBoxOk 30 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_2 :
    lm1CapSl0_evBoxOk 30 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_3 :
    lm1CapSl0_evBoxOk 30 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_4 :
    lm1CapSl0_evBoxOk 30 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_5 :
    lm1CapSl0_evBoxOk 30 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_6 :
    lm1CapSl0_evBoxOk 30 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_7 :
    lm1CapSl0_evBoxOk 30 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_8 :
    lm1CapSl0_evBoxOk 30 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      30 40 1 31 1 lm1CapSl0_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev30_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl0_ev32_0 :
    lm1CapSl0_evBoxOk 32 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev32_1 :
    lm1CapSl0_evBoxOk 32 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev32_2 :
    lm1CapSl0_evBoxOk 32 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev32_3 :
    lm1CapSl0_evBoxOk 32 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev32_4 :
    lm1CapSl0_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev32_5 :
    lm1CapSl0_evBoxOk 32 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev32_6 :
    lm1CapSl0_evBoxOk 32 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      32 40 1 33 1 lm1CapSl0_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev32_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl0_ev34_0 :
    lm1CapSl0_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev34_1 :
    lm1CapSl0_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev34_2 :
    lm1CapSl0_evBoxOk 34 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev34_3 :
    lm1CapSl0_evBoxOk 34 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev34_4 :
    lm1CapSl0_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      34 40 1 35 1 lm1CapSl0_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl0_ev36_0 :
    lm1CapSl0_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev36_1 :
    lm1CapSl0_evBoxOk 36 ⟨38, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      36 40 1 37 1 lm1CapSl0_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1CapSl0_ev38_0 :
    lm1CapSl0_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      38 40 1 39 1 lm1CapSl0_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1CapSl0_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      32117 32120 69792 70752 64000
      40 1 lm1CapSl0_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1CapSl0_ev0_ok
  | 1 => exact lm1CapSl0_ev2_ok
  | 2 => exact lm1CapSl0_ev4_ok
  | 3 => exact lm1CapSl0_ev6_ok
  | 4 => exact lm1CapSl0_ev8_ok
  | 5 => exact lm1CapSl0_ev10_ok
  | 6 => exact lm1CapSl0_ev12_ok
  | 7 => exact lm1CapSl0_ev14_ok
  | 8 => exact lm1CapSl0_ev16_ok
  | 9 => exact lm1CapSl0_ev18_ok
  | 10 => exact lm1CapSl0_ev20_ok
  | 11 => exact lm1CapSl0_ev22_ok
  | 12 => exact lm1CapSl0_ev24_ok
  | 13 => exact lm1CapSl0_ev26_ok
  | 14 => exact lm1CapSl0_ev28_ok
  | 15 => exact lm1CapSl0_ev30_ok
  | 16 => exact lm1CapSl0_ev32_ok
  | 17 => exact lm1CapSl0_ev34_ok
  | 18 => exact lm1CapSl0_ev36_ok
  | 19 => exact lm1CapSl0_ev38_ok
  | _ + 20 => simp [lm1CapSl0_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
