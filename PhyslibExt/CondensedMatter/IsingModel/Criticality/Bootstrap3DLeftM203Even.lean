/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203Even11

/-!
# Mixed Even Continuum (Final) for `[0.5030, 0.5045] x [1.1275, 1.1400]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..38]` for `lm203` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm203_ev28_0 :
    lm203_evBoxOk 28 ⟨29, 30, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_1 :
    lm203_evBoxOk 28 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_2 :
    lm203_evBoxOk 28 ⟨31, 32, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_3 :
    lm203_evBoxOk 28 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_4 :
    lm203_evBoxOk 28 ⟨65, 66, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_5 :
    lm203_evBoxOk 28 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_6 :
    lm203_evBoxOk 28 ⟨67, 68, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_7 :
    lm203_evBoxOk 28 ⟨68, 69, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_8 :
    lm203_evBoxOk 28 ⟨69, 70, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_9 :
    lm203_evBoxOk 28 ⟨70, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_10 :
    lm203_evBoxOk 28 ⟨71, 72, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_11 :
    lm203_evBoxOk 28 ⟨72, 73, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_12 :
    lm203_evBoxOk 28 ⟨73, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_13 :
    lm203_evBoxOk 28 ⟨75, 77, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_14 :
    lm203_evBoxOk 28 ⟨154, 157, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_15 :
    lm203_evBoxOk 28 ⟨157, 160, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev28_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      28 40 1 29 1 lm203_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev28_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm203_ev30_0 :
    lm203_evBoxOk 30 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_1 :
    lm203_evBoxOk 30 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_2 :
    lm203_evBoxOk 30 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_3 :
    lm203_evBoxOk 30 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_4 :
    lm203_evBoxOk 30 ⟨70, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_5 :
    lm203_evBoxOk 30 ⟨71, 72, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_6 :
    lm203_evBoxOk 30 ⟨72, 73, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_7 :
    lm203_evBoxOk 30 ⟨73, 74, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_8 :
    lm203_evBoxOk 30 ⟨74, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_9 :
    lm203_evBoxOk 30 ⟨75, 76, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_10 :
    lm203_evBoxOk 30 ⟨76, 77, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_11 :
    lm203_evBoxOk 30 ⟨77, 78, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_12 :
    lm203_evBoxOk 30 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      30 40 1 31 1 lm203_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev30_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm203_ev32_0 :
    lm203_evBoxOk 32 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_1 :
    lm203_evBoxOk 32 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_2 :
    lm203_evBoxOk 32 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_3 :
    lm203_evBoxOk 32 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_4 :
    lm203_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_5 :
    lm203_evBoxOk 32 ⟨76, 77, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_6 :
    lm203_evBoxOk 32 ⟨77, 78, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_7 :
    lm203_evBoxOk 32 ⟨78, 79, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_8 :
    lm203_evBoxOk 32 ⟨79, 80, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      32 40 1 33 1 lm203_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev32_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm203_ev34_0 :
    lm203_evBoxOk 34 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev34_1 :
    lm203_evBoxOk 34 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev34_2 :
    lm203_evBoxOk 34 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev34_3 :
    lm203_evBoxOk 34 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev34_4 :
    lm203_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      34 40 1 35 1 lm203_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm203_ev36_0 :
    lm203_evBoxOk 36 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev36_1 :
    lm203_evBoxOk 36 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev36_2 :
    lm203_evBoxOk 36 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm203_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      36 40 1 37 1 lm203_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm203_ev38_0 :
    lm203_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm203_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      lm203_hsI lm203_hσI lm203_heI
      38 40 1 39 1 lm203_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm203_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm203_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      lm203_m11 lm203_m12 lm203_m22
      lm203_m11Col lm203_m12Col lm203_m22Col
      1006 1009 2255 2280 2000
      40 1 lm203_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm203_ev0_ok
  | 1 => exact lm203_ev2_ok
  | 2 => exact lm203_ev4_ok
  | 3 => exact lm203_ev6_ok
  | 4 => exact lm203_ev8_ok
  | 5 => exact lm203_ev10_ok
  | 6 => exact lm203_ev12_ok
  | 7 => exact lm203_ev14_ok
  | 8 => exact lm203_ev16_ok
  | 9 => exact lm203_ev18_ok
  | 10 => exact lm203_ev20_ok
  | 11 => exact lm203_ev22_ok
  | 12 => exact lm203_ev24_ok
  | 13 => exact lm203_ev26_ok
  | 14 => exact lm203_ev28_ok
  | 15 => exact lm203_ev30_ok
  | 16 => exact lm203_ev32_ok
  | 17 => exact lm203_ev34_ok
  | 18 => exact lm203_ev36_ok
  | 19 => exact lm203_ev38_ok
  | _ + 20 => simp [lm203_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
