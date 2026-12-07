/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b0Even0

/-!
# Mixed Even Continuum (Final) for `[0.5170, 0.5184] x [0.7000, 0.7500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..18]` for `botB1b0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1b0_ev8_0 :
    botB1b0_evBoxOk 8 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_1 :
    botB1b0_evBoxOk 8 ⟨19, 20, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_2 :
    botB1b0_evBoxOk 8 ⟨20, 21, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_3 :
    botB1b0_evBoxOk 8 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_4 :
    botB1b0_evBoxOk 8 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_5 :
    botB1b0_evBoxOk 8 ⟨23, 24, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_6 :
    botB1b0_evBoxOk 8 ⟨12, 13, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_7 :
    botB1b0_evBoxOk 8 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_8 :
    botB1b0_evBoxOk 8 ⟨14, 15, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_9 :
    botB1b0_evBoxOk 8 ⟨15, 16, 1, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_10 :
    botB1b0_evBoxOk 8 ⟨16, 17, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_11 :
    botB1b0_evBoxOk 8 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_12 :
    botB1b0_evBoxOk 8 ⟨18, 19, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_13 :
    botB1b0_evBoxOk 8 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1b0_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      8 20 1 9 1 botB1b0_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev8_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev10_0 :
    botB1b0_evBoxOk 10 ⟨22, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_1 :
    botB1b0_evBoxOk 10 ⟨23, 24, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_2 :
    botB1b0_evBoxOk 10 ⟨24, 25, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_3 :
    botB1b0_evBoxOk 10 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_4 :
    botB1b0_evBoxOk 10 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_5 :
    botB1b0_evBoxOk 10 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_6 :
    botB1b0_evBoxOk 10 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_7 :
    botB1b0_evBoxOk 10 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_8 :
    botB1b0_evBoxOk 10 ⟨35, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_9 :
    botB1b0_evBoxOk 10 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      10 20 1 11 1 botB1b0_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev10_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev12_0 :
    botB1b0_evBoxOk 12 ⟨26, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev12_1 :
    botB1b0_evBoxOk 12 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev12_2 :
    botB1b0_evBoxOk 12 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev12_3 :
    botB1b0_evBoxOk 12 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev12_4 :
    botB1b0_evBoxOk 12 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev12_5 :
    botB1b0_evBoxOk 12 ⟨35, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev12_6 :
    botB1b0_evBoxOk 12 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      12 20 1 13 1 botB1b0_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev12_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev14_0 :
    botB1b0_evBoxOk 14 ⟨30, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev14_1 :
    botB1b0_evBoxOk 14 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev14_2 :
    botB1b0_evBoxOk 14 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev14_3 :
    botB1b0_evBoxOk 14 ⟨35, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev14_4 :
    botB1b0_evBoxOk 14 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      14 20 1 15 1 botB1b0_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev14_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev16_0 :
    botB1b0_evBoxOk 16 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev16_1 :
    botB1b0_evBoxOk 16 ⟨18, 19, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev16_2 :
    botB1b0_evBoxOk 16 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      16 20 1 17 1 botB1b0_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev16_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1b0_ev18_0 :
    botB1b0_evBoxOk 18 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1b0_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col botB1b0_hsI botB1b0_hσI botB1b0_heI
      18 20 1 19 1 botB1b0_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1b0_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem botB1b0_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I botB1b0_m11 botB1b0_m12 botB1b0_m22
      botB1b0_m11Col botB1b0_m12Col botB1b0_m22Col 2585 2592 3500 3750 5000
      20 1 botB1b0_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact botB1b0_ev0_ok
  | 1 => exact botB1b0_ev2_ok
  | 2 => exact botB1b0_ev4_ok
  | 3 => exact botB1b0_ev6_ok
  | 4 => exact botB1b0_ev8_ok
  | 5 => exact botB1b0_ev10_ok
  | 6 => exact botB1b0_ev12_ok
  | 7 => exact botB1b0_ev14_ok
  | 8 => exact botB1b0_ev16_ok
  | 9 => exact botB1b0_ev18_ok
  | _ + 10 => simp [botB1b0_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
