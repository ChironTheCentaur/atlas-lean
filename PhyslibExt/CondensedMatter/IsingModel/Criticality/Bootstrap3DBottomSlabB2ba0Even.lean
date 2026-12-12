/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Even3

/-!
# Mixed Even Continuum (Final) for `[0.5170, 0.5184] x [1.0500, 1.0875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..38]` for `botB2ba0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba0_ev28_0 :
    botB2ba0_evBoxOk 28 ⟨29, 31, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev28_1 :
    botB2ba0_evBoxOk 28 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev28_2 :
    botB2ba0_evBoxOk 28 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev28_3 :
    botB2ba0_evBoxOk 28 ⟨35, 39, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev28_4 :
    botB2ba0_evBoxOk 28 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      28 40 1 29 1 botB2ba0_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev28_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev30_0 :
    botB2ba0_evBoxOk 30 ⟨31, 33, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev30_1 :
    botB2ba0_evBoxOk 30 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev30_2 :
    botB2ba0_evBoxOk 30 ⟨35, 39, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev30_3 :
    botB2ba0_evBoxOk 30 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      30 40 1 31 1 botB2ba0_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev30_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev32_0 :
    botB2ba0_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev32_1 :
    botB2ba0_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev32_2 :
    botB2ba0_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      32 40 1 33 1 botB2ba0_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev34_0 :
    botB2ba0_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev34_1 :
    botB2ba0_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev34_2 :
    botB2ba0_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      34 40 1 35 1 botB2ba0_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev36_0 :
    botB2ba0_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev36_1 :
    botB2ba0_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      36 40 1 37 1 botB2ba0_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev38_0 :
    botB2ba0_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      38 40 1 39 1 botB2ba0_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem botB2ba0_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      5170 5184 10500 10875 10000
      40 1 botB2ba0_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact botB2ba0_ev0_ok
  | 1 => exact botB2ba0_ev2_ok
  | 2 => exact botB2ba0_ev4_ok
  | 3 => exact botB2ba0_ev6_ok
  | 4 => exact botB2ba0_ev8_ok
  | 5 => exact botB2ba0_ev10_ok
  | 6 => exact botB2ba0_ev12_ok
  | 7 => exact botB2ba0_ev14_ok
  | 8 => exact botB2ba0_ev16_ok
  | 9 => exact botB2ba0_ev18_ok
  | 10 => exact botB2ba0_ev20_ok
  | 11 => exact botB2ba0_ev22_ok
  | 12 => exact botB2ba0_ev24_ok
  | 13 => exact botB2ba0_ev26_ok
  | 14 => exact botB2ba0_ev28_ok
  | 15 => exact botB2ba0_ev30_ok
  | 16 => exact botB2ba0_ev32_ok
  | 17 => exact botB2ba0_ev34_ok
  | 18 => exact botB2ba0_ev36_ok
  | 19 => exact botB2ba0_ev38_ok
  | _ + 20 => simp [botB2ba0_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
