/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbbaEven3

/-!
# Mixed Even Continuum (Final) for `[0.51575, 0.5170] x [1.190625, 1.1953125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..38]` for `lm6HiB13bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13bbba_ev24_0 :
    lm6HiB13bbba_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_1 :
    lm6HiB13bbba_evBoxOk 24 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_2 :
    lm6HiB13bbba_evBoxOk 24 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_3 :
    lm6HiB13bbba_evBoxOk 24 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_4 :
    lm6HiB13bbba_evBoxOk 24 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_5 :
    lm6HiB13bbba_evBoxOk 24 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_6 :
    lm6HiB13bbba_evBoxOk 24 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_7 :
    lm6HiB13bbba_evBoxOk 24 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      24 40 1 25 1 lm6HiB13bbba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev24_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbba_ev26_0 :
    lm6HiB13bbba_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev26_1 :
    lm6HiB13bbba_evBoxOk 26 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev26_2 :
    lm6HiB13bbba_evBoxOk 26 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev26_3 :
    lm6HiB13bbba_evBoxOk 26 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev26_4 :
    lm6HiB13bbba_evBoxOk 26 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev26_5 :
    lm6HiB13bbba_evBoxOk 26 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev26_6 :
    lm6HiB13bbba_evBoxOk 26 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      26 40 1 27 1 lm6HiB13bbba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev26_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbba_ev28_0 :
    lm6HiB13bbba_evBoxOk 28 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev28_1 :
    lm6HiB13bbba_evBoxOk 28 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev28_2 :
    lm6HiB13bbba_evBoxOk 28 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev28_3 :
    lm6HiB13bbba_evBoxOk 28 ⟨34, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev28_4 :
    lm6HiB13bbba_evBoxOk 28 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev28_5 :
    lm6HiB13bbba_evBoxOk 28 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      28 40 1 29 1 lm6HiB13bbba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev28_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbba_ev30_0 :
    lm6HiB13bbba_evBoxOk 30 ⟨31, 33, 1, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev30_1 :
    lm6HiB13bbba_evBoxOk 30 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev30_2 :
    lm6HiB13bbba_evBoxOk 30 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev30_3 :
    lm6HiB13bbba_evBoxOk 30 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      30 40 1 31 1 lm6HiB13bbba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev30_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbba_ev32_0 :
    lm6HiB13bbba_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev32_1 :
    lm6HiB13bbba_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev32_2 :
    lm6HiB13bbba_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      32 40 1 33 1 lm6HiB13bbba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbba_ev34_0 :
    lm6HiB13bbba_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev34_1 :
    lm6HiB13bbba_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev34_2 :
    lm6HiB13bbba_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      34 40 1 35 1 lm6HiB13bbba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbba_ev36_0 :
    lm6HiB13bbba_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev36_1 :
    lm6HiB13bbba_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      36 40 1 37 1 lm6HiB13bbba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbba_ev38_0 :
    lm6HiB13bbba_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbba_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      lm6HiB13bbba_hsI lm6HiB13bbba_hσI lm6HiB13bbba_heI
      38 40 1 39 1 lm6HiB13bbba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbba_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6HiB13bbba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbba_m11 lm6HiB13bbba_m12 lm6HiB13bbba_m22
      lm6HiB13bbba_m11Col lm6HiB13bbba_m12Col lm6HiB13bbba_m22Col
      8252 8272 19050 19125 16000
      40 1 lm6HiB13bbba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6HiB13bbba_ev0_ok
  | 1 => exact lm6HiB13bbba_ev2_ok
  | 2 => exact lm6HiB13bbba_ev4_ok
  | 3 => exact lm6HiB13bbba_ev6_ok
  | 4 => exact lm6HiB13bbba_ev8_ok
  | 5 => exact lm6HiB13bbba_ev10_ok
  | 6 => exact lm6HiB13bbba_ev12_ok
  | 7 => exact lm6HiB13bbba_ev14_ok
  | 8 => exact lm6HiB13bbba_ev16_ok
  | 9 => exact lm6HiB13bbba_ev18_ok
  | 10 => exact lm6HiB13bbba_ev20_ok
  | 11 => exact lm6HiB13bbba_ev22_ok
  | 12 => exact lm6HiB13bbba_ev24_ok
  | 13 => exact lm6HiB13bbba_ev26_ok
  | 14 => exact lm6HiB13bbba_ev28_ok
  | 15 => exact lm6HiB13bbba_ev30_ok
  | 16 => exact lm6HiB13bbba_ev32_ok
  | 17 => exact lm6HiB13bbba_ev34_ok
  | 18 => exact lm6HiB13bbba_ev36_ok
  | 19 => exact lm6HiB13bbba_ev38_ok
  | _ + 20 => simp [lm6HiB13bbba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
