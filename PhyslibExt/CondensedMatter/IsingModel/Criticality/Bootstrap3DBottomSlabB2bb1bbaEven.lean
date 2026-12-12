/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaEven3

/-!
# Mixed Even Continuum (Final) for `[0.5170, 0.5184] x [1.190625, 1.195312]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..34]` for `botB2bb1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bba_ev28_0 :
    botB2bb1bba_evBoxOk 28 ⟨29, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev28_1 :
    botB2bb1bba_evBoxOk 28 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev28_2 :
    botB2bb1bba_evBoxOk 28 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev28_3 :
    botB2bb1bba_evBoxOk 28 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      botB2bb1bba_m11Col botB2bb1bba_m12Col botB2bb1bba_m22Col
      botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      28 36 1 29 1 botB2bb1bba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev28_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_ev30_0 :
    botB2bb1bba_evBoxOk 30 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev30_1 :
    botB2bb1bba_evBoxOk 30 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev30_2 :
    botB2bb1bba_evBoxOk 30 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      botB2bb1bba_m11Col botB2bb1bba_m12Col botB2bb1bba_m22Col
      botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      30 36 1 31 1 botB2bb1bba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev30_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_ev32_0 :
    botB2bb1bba_evBoxOk 32 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev32_1 :
    botB2bb1bba_evBoxOk 32 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      botB2bb1bba_m11Col botB2bb1bba_m12Col botB2bb1bba_m22Col
      botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      32 36 1 33 1 botB2bb1bba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev32_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_ev34_0 :
    botB2bb1bba_evBoxOk 34 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      botB2bb1bba_m11Col botB2bb1bba_m12Col botB2bb1bba_m22Col
      botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      34 36 1 35 1 botB2bb1bba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev34_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem botB2bb1bba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      botB2bb1bba_m11Col botB2bb1bba_m12Col botB2bb1bba_m22Col
      41360 41472 95250 95625 80000
      36 1 botB2bb1bba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact botB2bb1bba_ev0_ok
  | 1 => exact botB2bb1bba_ev2_ok
  | 2 => exact botB2bb1bba_ev4_ok
  | 3 => exact botB2bb1bba_ev6_ok
  | 4 => exact botB2bb1bba_ev8_ok
  | 5 => exact botB2bb1bba_ev10_ok
  | 6 => exact botB2bb1bba_ev12_ok
  | 7 => exact botB2bb1bba_ev14_ok
  | 8 => exact botB2bb1bba_ev16_ok
  | 9 => exact botB2bb1bba_ev18_ok
  | 10 => exact botB2bb1bba_ev20_ok
  | 11 => exact botB2bb1bba_ev22_ok
  | 12 => exact botB2bb1bba_ev24_ok
  | 13 => exact botB2bb1bba_ev26_ok
  | 14 => exact botB2bb1bba_ev28_ok
  | 15 => exact botB2bb1bba_ev30_ok
  | 16 => exact botB2bb1bba_ev32_ok
  | 17 => exact botB2bb1bba_ev34_ok
  | _ + 18 => simp [botB2bb1bba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
