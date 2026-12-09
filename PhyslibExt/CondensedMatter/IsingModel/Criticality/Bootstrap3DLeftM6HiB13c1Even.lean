/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Even3

/-!
# Mixed Even Continuum (Final) for `[0.516375, 0.517000] x [1.19765625, 1.20000000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..38]` for `lm6HiB13c1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13c1_ev32_0 :
    lm6HiB13c1_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev32_1 :
    lm6HiB13c1_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev32_2 :
    lm6HiB13c1_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_m11 lm6HiB13c1_m12 lm6HiB13c1_m22
      lm6HiB13c1_m11Col lm6HiB13c1_m12Col lm6HiB13c1_m22Col
      lm6HiB13c1_hsI lm6HiB13c1_hσI lm6HiB13c1_heI
      32 40 1 33 1 lm6HiB13c1_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_ev34_0 :
    lm6HiB13c1_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev34_1 :
    lm6HiB13c1_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev34_2 :
    lm6HiB13c1_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_m11 lm6HiB13c1_m12 lm6HiB13c1_m22
      lm6HiB13c1_m11Col lm6HiB13c1_m12Col lm6HiB13c1_m22Col
      lm6HiB13c1_hsI lm6HiB13c1_hσI lm6HiB13c1_heI
      34 40 1 35 1 lm6HiB13c1_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_ev36_0 :
    lm6HiB13c1_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev36_1 :
    lm6HiB13c1_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_m11 lm6HiB13c1_m12 lm6HiB13c1_m22
      lm6HiB13c1_m11Col lm6HiB13c1_m12Col lm6HiB13c1_m22Col
      lm6HiB13c1_hsI lm6HiB13c1_hσI lm6HiB13c1_heI
      36 40 1 37 1 lm6HiB13c1_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_ev38_0 :
    lm6HiB13c1_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_m11 lm6HiB13c1_m12 lm6HiB13c1_m22
      lm6HiB13c1_m11Col lm6HiB13c1_m12Col lm6HiB13c1_m22Col
      lm6HiB13c1_hsI lm6HiB13c1_hσI lm6HiB13c1_heI
      38 40 1 39 1 lm6HiB13c1_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6HiB13c1_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_m11 lm6HiB13c1_m12 lm6HiB13c1_m22
      lm6HiB13c1_m11Col lm6HiB13c1_m12Col lm6HiB13c1_m22Col
      16524 16544 38325 38400 32000
      40 1 lm6HiB13c1_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6HiB13c1_ev0_ok
  | 1 => exact lm6HiB13c1_ev2_ok
  | 2 => exact lm6HiB13c1_ev4_ok
  | 3 => exact lm6HiB13c1_ev6_ok
  | 4 => exact lm6HiB13c1_ev8_ok
  | 5 => exact lm6HiB13c1_ev10_ok
  | 6 => exact lm6HiB13c1_ev12_ok
  | 7 => exact lm6HiB13c1_ev14_ok
  | 8 => exact lm6HiB13c1_ev16_ok
  | 9 => exact lm6HiB13c1_ev18_ok
  | 10 => exact lm6HiB13c1_ev20_ok
  | 11 => exact lm6HiB13c1_ev22_ok
  | 12 => exact lm6HiB13c1_ev24_ok
  | 13 => exact lm6HiB13c1_ev26_ok
  | 14 => exact lm6HiB13c1_ev28_ok
  | 15 => exact lm6HiB13c1_ev30_ok
  | 16 => exact lm6HiB13c1_ev32_ok
  | 17 => exact lm6HiB13c1_ev34_ok
  | 18 => exact lm6HiB13c1_ev36_ok
  | 19 => exact lm6HiB13c1_ev38_ok
  | _ + 20 => simp [lm6HiB13c1_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
