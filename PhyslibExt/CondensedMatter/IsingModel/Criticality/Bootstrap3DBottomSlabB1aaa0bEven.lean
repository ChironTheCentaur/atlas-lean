/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0bEven0

/-!
# Mixed Even Continuum (Final) for `[0.5170, 0.5184] x [0.5050, 0.5150]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..10]` for `botB1aaa0b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1aaa0b_ev4_0 :
    botB1aaa0b_evBoxOk 4 ⟨40, 41, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_1 :
    botB1aaa0b_evBoxOk 4 ⟨41, 43, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_2 :
    botB1aaa0b_evBoxOk 4 ⟨43, 45, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_3 :
    botB1aaa0b_evBoxOk 4 ⟨45, 47, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_4 :
    botB1aaa0b_evBoxOk 4 ⟨47, 49, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_5 :
    botB1aaa0b_evBoxOk 4 ⟨49, 51, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_6 :
    botB1aaa0b_evBoxOk 4 ⟨51, 53, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_7 :
    botB1aaa0b_evBoxOk 4 ⟨53, 55, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_8 :
    botB1aaa0b_evBoxOk 4 ⟨55, 57, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_9 :
    botB1aaa0b_evBoxOk 4 ⟨57, 59, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_10 :
    botB1aaa0b_evBoxOk 4 ⟨59, 63, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_11 :
    botB1aaa0b_evBoxOk 4 ⟨63, 67, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_12 :
    botB1aaa0b_evBoxOk 4 ⟨67, 71, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_13 :
    botB1aaa0b_evBoxOk 4 ⟨71, 75, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_14 :
    botB1aaa0b_evBoxOk 4 ⟨75, 79, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_15 :
    botB1aaa0b_evBoxOk 4 ⟨79, 87, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_16 :
    botB1aaa0b_evBoxOk 4 ⟨87, 96, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      botB1aaa0b_m11 botB1aaa0b_m12 botB1aaa0b_m22
      botB1aaa0b_m11Col botB1aaa0b_m12Col botB1aaa0b_m22Col
      botB1aaa0b_hsI botB1aaa0b_hσI botB1aaa0b_heI
      4 12 1 5 1 botB1aaa0b_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev4_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1aaa0b_ev6_0 :
    botB1aaa0b_evBoxOk 6 ⟨56, 57, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_1 :
    botB1aaa0b_evBoxOk 6 ⟨57, 59, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_2 :
    botB1aaa0b_evBoxOk 6 ⟨59, 61, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_3 :
    botB1aaa0b_evBoxOk 6 ⟨61, 65, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_4 :
    botB1aaa0b_evBoxOk 6 ⟨65, 69, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_5 :
    botB1aaa0b_evBoxOk 6 ⟨69, 73, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_6 :
    botB1aaa0b_evBoxOk 6 ⟨73, 77, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_7 :
    botB1aaa0b_evBoxOk 6 ⟨77, 85, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_8 :
    botB1aaa0b_evBoxOk 6 ⟨170, 181, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_9 :
    botB1aaa0b_evBoxOk 6 ⟨181, 192, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      botB1aaa0b_m11 botB1aaa0b_m12 botB1aaa0b_m22
      botB1aaa0b_m11Col botB1aaa0b_m12Col botB1aaa0b_m22Col
      botB1aaa0b_hsI botB1aaa0b_hσI botB1aaa0b_heI
      6 12 1 7 1 botB1aaa0b_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev6_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1aaa0b_ev8_0 :
    botB1aaa0b_evBoxOk 8 ⟨18, 19, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev8_1 :
    botB1aaa0b_evBoxOk 8 ⟨19, 20, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev8_2 :
    botB1aaa0b_evBoxOk 8 ⟨10, 11, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev8_3 :
    botB1aaa0b_evBoxOk 8 ⟨11, 12, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      botB1aaa0b_m11 botB1aaa0b_m12 botB1aaa0b_m22
      botB1aaa0b_m11Col botB1aaa0b_m12Col botB1aaa0b_m22Col
      botB1aaa0b_hsI botB1aaa0b_hσI botB1aaa0b_heI
      8 12 1 9 1 botB1aaa0b_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev8_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1aaa0b_ev10_0 :
    botB1aaa0b_evBoxOk 10 ⟨11, 12, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB1aaa0b_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      botB1aaa0b_m11 botB1aaa0b_m12 botB1aaa0b_m22
      botB1aaa0b_m11Col botB1aaa0b_m12Col botB1aaa0b_m22Col
      botB1aaa0b_hsI botB1aaa0b_hσI botB1aaa0b_heI
      10 12 1 11 1 botB1aaa0b_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa0b_ev10_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem botB1aaa0b_even_ok :
    checkEvenContinuumFast s20_scale 9 s20_sqrt2I
      botB1aaa0b_m11 botB1aaa0b_m12 botB1aaa0b_m22
      botB1aaa0b_m11Col botB1aaa0b_m12Col botB1aaa0b_m22Col 2585 2592 2525 2575 5000
      12 1 botB1aaa0b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact botB1aaa0b_ev0_ok
  | 1 => exact botB1aaa0b_ev2_ok
  | 2 => exact botB1aaa0b_ev4_ok
  | 3 => exact botB1aaa0b_ev6_ok
  | 4 => exact botB1aaa0b_ev8_ok
  | 5 => exact botB1aaa0b_ev10_ok
  | _ + 6 => simp [botB1aaa0b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
