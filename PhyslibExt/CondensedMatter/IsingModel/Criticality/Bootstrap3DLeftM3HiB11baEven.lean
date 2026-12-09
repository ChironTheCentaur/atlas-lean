/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baEven3

/-!
# Mixed Even Continuum (Final) for `[0.5090, 0.5120] x [1.11875, 1.134375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..30]` for `lm3HiB11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11ba_ev20_0 :
    lm3HiB11ba_evBoxOk 20 ⟨21, 22, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev20_1 :
    lm3HiB11ba_evBoxOk 20 ⟨22, 24, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev20_2 :
    lm3HiB11ba_evBoxOk 20 ⟨24, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev20_3 :
    lm3HiB11ba_evBoxOk 20 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev20_4 :
    lm3HiB11ba_evBoxOk 20 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev20_5 :
    lm3HiB11ba_evBoxOk 20 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      20 32 1 21 1 lm3HiB11ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev20_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_ev22_0 :
    lm3HiB11ba_evBoxOk 22 ⟨23, 24, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev22_1 :
    lm3HiB11ba_evBoxOk 22 ⟨24, 26, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev22_2 :
    lm3HiB11ba_evBoxOk 22 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev22_3 :
    lm3HiB11ba_evBoxOk 22 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev22_4 :
    lm3HiB11ba_evBoxOk 22 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      22 32 1 23 1 lm3HiB11ba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev22_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_ev24_0 :
    lm3HiB11ba_evBoxOk 24 ⟨25, 26, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev24_1 :
    lm3HiB11ba_evBoxOk 24 ⟨26, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev24_2 :
    lm3HiB11ba_evBoxOk 24 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev24_3 :
    lm3HiB11ba_evBoxOk 24 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      24 32 1 25 1 lm3HiB11ba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev24_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_ev26_0 :
    lm3HiB11ba_evBoxOk 26 ⟨27, 28, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev26_1 :
    lm3HiB11ba_evBoxOk 26 ⟨28, 30, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev26_2 :
    lm3HiB11ba_evBoxOk 26 ⟨30, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      26 32 1 27 1 lm3HiB11ba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev26_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_ev28_0 :
    lm3HiB11ba_evBoxOk 28 ⟨29, 31, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev28_1 :
    lm3HiB11ba_evBoxOk 28 ⟨31, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      28 32 1 29 1 lm3HiB11ba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev28_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_ev30_0 :
    lm3HiB11ba_evBoxOk 30 ⟨31, 32, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      lm3HiB11ba_hsI lm3HiB11ba_hσI lm3HiB11ba_heI
      30 32 1 31 1 lm3HiB11ba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_ev30_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3HiB11ba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_m11 lm3HiB11ba_m12 lm3HiB11ba_m22
      lm3HiB11ba_m11Col lm3HiB11ba_m12Col lm3HiB11ba_m22Col
      4072 4096 8950 9075 8000
      32 1 lm3HiB11ba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3HiB11ba_ev0_ok
  | 1 => exact lm3HiB11ba_ev2_ok
  | 2 => exact lm3HiB11ba_ev4_ok
  | 3 => exact lm3HiB11ba_ev6_ok
  | 4 => exact lm3HiB11ba_ev8_ok
  | 5 => exact lm3HiB11ba_ev10_ok
  | 6 => exact lm3HiB11ba_ev12_ok
  | 7 => exact lm3HiB11ba_ev14_ok
  | 8 => exact lm3HiB11ba_ev16_ok
  | 9 => exact lm3HiB11ba_ev18_ok
  | 10 => exact lm3HiB11ba_ev20_ok
  | 11 => exact lm3HiB11ba_ev22_ok
  | 12 => exact lm3HiB11ba_ev24_ok
  | 13 => exact lm3HiB11ba_ev26_ok
  | 14 => exact lm3HiB11ba_ev28_ok
  | 15 => exact lm3HiB11ba_ev30_ok
  | _ + 16 => simp [lm3HiB11ba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
