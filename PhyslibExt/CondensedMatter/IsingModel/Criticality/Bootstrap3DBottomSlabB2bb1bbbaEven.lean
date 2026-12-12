/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaEven3

/-!
# Mixed Even Continuum (Final) for `[0.5170, 0.5184] x [1.1953125, 1.19765625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..38]` for `botB2bb1bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bbba_ev30_0 :
    botB2bb1bbba_evBoxOk 30 ⟨31, 33, 1, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev30_1 :
    botB2bb1bbba_evBoxOk 30 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev30_2 :
    botB2bb1bbba_evBoxOk 30 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev30_3 :
    botB2bb1bbba_evBoxOk 30 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      30 40 1 31 1 botB2bb1bbba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev30_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev32_0 :
    botB2bb1bbba_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev32_1 :
    botB2bb1bbba_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev32_2 :
    botB2bb1bbba_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      32 40 1 33 1 botB2bb1bbba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev34_0 :
    botB2bb1bbba_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev34_1 :
    botB2bb1bbba_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev34_2 :
    botB2bb1bbba_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      34 40 1 35 1 botB2bb1bbba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev36_0 :
    botB2bb1bbba_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev36_1 :
    botB2bb1bbba_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      36 40 1 37 1 botB2bb1bbba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_ev38_0 :
    botB2bb1bbba_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      botB2bb1bbba_hsI botB2bb1bbba_hσI botB2bb1bbba_heI
      38 40 1 39 1 botB2bb1bbba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem botB2bb1bbba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_m11 botB2bb1bbba_m12 botB2bb1bbba_m22
      botB2bb1bbba_m11Col botB2bb1bbba_m12Col botB2bb1bbba_m22Col
      82720 82944 191250 191625 160000
      40 1 botB2bb1bbba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact botB2bb1bbba_ev0_ok
  | 1 => exact botB2bb1bbba_ev2_ok
  | 2 => exact botB2bb1bbba_ev4_ok
  | 3 => exact botB2bb1bbba_ev6_ok
  | 4 => exact botB2bb1bbba_ev8_ok
  | 5 => exact botB2bb1bbba_ev10_ok
  | 6 => exact botB2bb1bbba_ev12_ok
  | 7 => exact botB2bb1bbba_ev14_ok
  | 8 => exact botB2bb1bbba_ev16_ok
  | 9 => exact botB2bb1bbba_ev18_ok
  | 10 => exact botB2bb1bbba_ev20_ok
  | 11 => exact botB2bb1bbba_ev22_ok
  | 12 => exact botB2bb1bbba_ev24_ok
  | 13 => exact botB2bb1bbba_ev26_ok
  | 14 => exact botB2bb1bbba_ev28_ok
  | 15 => exact botB2bb1bbba_ev30_ok
  | 16 => exact botB2bb1bbba_ev32_ok
  | 17 => exact botB2bb1bbba_ev34_ok
  | 18 => exact botB2bb1bbba_ev36_ok
  | 19 => exact botB2bb1bbba_ev38_ok
  | _ + 20 => simp [botB2bb1bbba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
