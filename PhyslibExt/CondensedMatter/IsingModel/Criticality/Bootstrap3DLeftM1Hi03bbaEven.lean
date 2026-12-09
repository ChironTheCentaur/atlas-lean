/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbaEven3

/-!
# Mixed Even Continuum (Final) for `[0.5000, 0.5030] x [1.07875, 1.084375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [34..38]` for `lm1Hi03bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03bba_ev34_0 :
    lm1Hi03bba_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bba_ev34_1 :
    lm1Hi03bba_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bba_ev34_2 :
    lm1Hi03bba_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bba_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bba_m11 lm1Hi03bba_m12 lm1Hi03bba_m22
      lm1Hi03bba_m11Col lm1Hi03bba_m12Col lm1Hi03bba_m22Col
      lm1Hi03bba_hsI lm1Hi03bba_hσI lm1Hi03bba_heI
      34 40 1 35 1 lm1Hi03bba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bba_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bba_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bba_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bba_ev36_0 :
    lm1Hi03bba_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bba_ev36_1 :
    lm1Hi03bba_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bba_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bba_m11 lm1Hi03bba_m12 lm1Hi03bba_m22
      lm1Hi03bba_m11Col lm1Hi03bba_m12Col lm1Hi03bba_m22Col
      lm1Hi03bba_hsI lm1Hi03bba_hσI lm1Hi03bba_heI
      36 40 1 37 1 lm1Hi03bba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bba_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bba_ev38_0 :
    lm1Hi03bba_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bba_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bba_m11 lm1Hi03bba_m12 lm1Hi03bba_m22
      lm1Hi03bba_m11Col lm1Hi03bba_m12Col lm1Hi03bba_m22Col
      lm1Hi03bba_hsI lm1Hi03bba_hσI lm1Hi03bba_heI
      38 40 1 39 1 lm1Hi03bba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bba_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1Hi03bba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi03bba_m11 lm1Hi03bba_m12 lm1Hi03bba_m22
      lm1Hi03bba_m11Col lm1Hi03bba_m12Col lm1Hi03bba_m22Col
      4000 4024 8630 8675 8000
      40 1 lm1Hi03bba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1Hi03bba_ev0_ok
  | 1 => exact lm1Hi03bba_ev2_ok
  | 2 => exact lm1Hi03bba_ev4_ok
  | 3 => exact lm1Hi03bba_ev6_ok
  | 4 => exact lm1Hi03bba_ev8_ok
  | 5 => exact lm1Hi03bba_ev10_ok
  | 6 => exact lm1Hi03bba_ev12_ok
  | 7 => exact lm1Hi03bba_ev14_ok
  | 8 => exact lm1Hi03bba_ev16_ok
  | 9 => exact lm1Hi03bba_ev18_ok
  | 10 => exact lm1Hi03bba_ev20_ok
  | 11 => exact lm1Hi03bba_ev22_ok
  | 12 => exact lm1Hi03bba_ev24_ok
  | 13 => exact lm1Hi03bba_ev26_ok
  | 14 => exact lm1Hi03bba_ev28_ok
  | 15 => exact lm1Hi03bba_ev30_ok
  | 16 => exact lm1Hi03bba_ev32_ok
  | 17 => exact lm1Hi03bba_ev34_ok
  | 18 => exact lm1Hi03bba_ev36_ok
  | 19 => exact lm1Hi03bba_ev38_ok
  | _ + 20 => simp [lm1Hi03bba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
