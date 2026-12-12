/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02Even1

/-!
# Mixed Even Continuum (Final) for `[0.5060, 0.5090] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..18]` for `lm3LoB02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB02_ev16_0 :
    lm3LoB02_evBoxOk 16 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev16_1 :
    lm3LoB02_evBoxOk 16 ⟨18, 19, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev16_2 :
    lm3LoB02_evBoxOk 16 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB02_m11 lm3LoB02_m12 lm3LoB02_m22
      lm3LoB02_m11Col lm3LoB02_m12Col lm3LoB02_m22Col
      lm3LoB02_hsI lm3LoB02_hσI lm3LoB02_heI
      16 20 1 17 1 lm3LoB02_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev16_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB02_ev18_0 :
    lm3LoB02_evBoxOk 18 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB02_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB02_m11 lm3LoB02_m12 lm3LoB02_m22
      lm3LoB02_m11Col lm3LoB02_m12Col lm3LoB02_m22Col
      lm3LoB02_hsI lm3LoB02_hσI lm3LoB02_heI
      18 20 1 19 1 lm3LoB02_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB02_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3LoB02_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoB02_m11 lm3LoB02_m12 lm3LoB02_m22
      lm3LoB02_m11Col lm3LoB02_m12Col lm3LoB02_m22Col
      506 509 800 850 1000
      20 1 lm3LoB02_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3LoB02_ev0_ok
  | 1 => exact lm3LoB02_ev2_ok
  | 2 => exact lm3LoB02_ev4_ok
  | 3 => exact lm3LoB02_ev6_ok
  | 4 => exact lm3LoB02_ev8_ok
  | 5 => exact lm3LoB02_ev10_ok
  | 6 => exact lm3LoB02_ev12_ok
  | 7 => exact lm3LoB02_ev14_ok
  | 8 => exact lm3LoB02_ev16_ok
  | 9 => exact lm3LoB02_ev18_ok
  | _ + 10 => simp [lm3LoB02_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
