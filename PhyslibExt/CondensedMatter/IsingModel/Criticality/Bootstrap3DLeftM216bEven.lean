/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bEven11

/-!
# Mixed Even Continuum (Final) for `[0.5045, 0.5060] x [1.17125, 1.1775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..38]` for `lm216b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216b_ev30_0 :
    lm216b_evBoxOk 30 ⟨31, 32, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_1 :
    lm216b_evBoxOk 30 ⟨32, 33, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_2 :
    lm216b_evBoxOk 30 ⟨33, 34, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_3 :
    lm216b_evBoxOk 30 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_4 :
    lm216b_evBoxOk 30 ⟨70, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_5 :
    lm216b_evBoxOk 30 ⟨71, 72, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_6 :
    lm216b_evBoxOk 30 ⟨72, 73, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_7 :
    lm216b_evBoxOk 30 ⟨73, 74, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_8 :
    lm216b_evBoxOk 30 ⟨74, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_9 :
    lm216b_evBoxOk 30 ⟨75, 76, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_10 :
    lm216b_evBoxOk 30 ⟨76, 77, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_11 :
    lm216b_evBoxOk 30 ⟨77, 78, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_12 :
    lm216b_evBoxOk 30 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev30_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      30 40 1 31 1 lm216b_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev30_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm216b_ev32_0 :
    lm216b_evBoxOk 32 ⟨33, 34, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_1 :
    lm216b_evBoxOk 32 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_2 :
    lm216b_evBoxOk 32 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_3 :
    lm216b_evBoxOk 32 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_4 :
    lm216b_evBoxOk 32 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_5 :
    lm216b_evBoxOk 32 ⟨76, 77, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_6 :
    lm216b_evBoxOk 32 ⟨77, 78, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_7 :
    lm216b_evBoxOk 32 ⟨78, 79, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_8 :
    lm216b_evBoxOk 32 ⟨79, 80, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev32_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      32 40 1 33 1 lm216b_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev32_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm216b_ev34_0 :
    lm216b_evBoxOk 34 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev34_1 :
    lm216b_evBoxOk 34 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev34_2 :
    lm216b_evBoxOk 34 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev34_3 :
    lm216b_evBoxOk 34 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev34_4 :
    lm216b_evBoxOk 34 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev34_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      34 40 1 35 1 lm216b_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev34_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm216b_ev36_0 :
    lm216b_evBoxOk 36 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev36_1 :
    lm216b_evBoxOk 36 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev36_2 :
    lm216b_evBoxOk 36 ⟨39, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev36_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      36 40 1 37 1 lm216b_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev36_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm216b_ev38_0 :
    lm216b_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev38_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      38 40 1 39 1 lm216b_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm216b_even_ok :
    checkEvenContinuumFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      2018 2024 4685 4710 4000
      40 1 lm216b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm216b_ev0_ok
  | 1 => exact lm216b_ev2_ok
  | 2 => exact lm216b_ev4_ok
  | 3 => exact lm216b_ev6_ok
  | 4 => exact lm216b_ev8_ok
  | 5 => exact lm216b_ev10_ok
  | 6 => exact lm216b_ev12_ok
  | 7 => exact lm216b_ev14_ok
  | 8 => exact lm216b_ev16_ok
  | 9 => exact lm216b_ev18_ok
  | 10 => exact lm216b_ev20_ok
  | 11 => exact lm216b_ev22_ok
  | 12 => exact lm216b_ev24_ok
  | 13 => exact lm216b_ev26_ok
  | 14 => exact lm216b_ev28_ok
  | 15 => exact lm216b_ev30_ok
  | 16 => exact lm216b_ev32_ok
  | 17 => exact lm216b_ev34_ok
  | 18 => exact lm216b_ev36_ok
  | 19 => exact lm216b_ev38_ok
  | _ + 20 => simp [lm216b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
