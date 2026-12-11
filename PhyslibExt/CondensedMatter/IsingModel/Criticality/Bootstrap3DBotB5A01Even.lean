/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01Even15

/-!
# Mixed Even (Final) for `[0.517,0.5177]x[1.376417,1.377833]` (`P46-C2b-7`)

Even spins `ℓ ∈ [46..46]` for `b5a_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a_01_ev46_0 :
    b5a_01_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5a_01_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_01_m11 b5a_01_m12 b5a_01_m22
      b5a_01_m11Col b5a_01_m12Col b5a_01_m22Col
      b5a_01_hsI b5a_01_hσI b5a_01_heI
      46 48 1 47 1 b5a_01_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_01_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b5a_01_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b5a_01_m11 b5a_01_m12 b5a_01_m22
      b5a_01_m11Col b5a_01_m12Col b5a_01_m22Col
      31020 31062 82585 82670 60000
      48 1 b5a_01_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b5a_01_ev0_ok
  | 1 => exact b5a_01_ev2_ok
  | 2 => exact b5a_01_ev4_ok
  | 3 => exact b5a_01_ev6_ok
  | 4 => exact b5a_01_ev8_ok
  | 5 => exact b5a_01_ev10_ok
  | 6 => exact b5a_01_ev12_ok
  | 7 => exact b5a_01_ev14_ok
  | 8 => exact b5a_01_ev16_ok
  | 9 => exact b5a_01_ev18_ok
  | 10 => exact b5a_01_ev20_ok
  | 11 => exact b5a_01_ev22_ok
  | 12 => exact b5a_01_ev24_ok
  | 13 => exact b5a_01_ev26_ok
  | 14 => exact b5a_01_ev28_ok
  | 15 => exact b5a_01_ev30_ok
  | 16 => exact b5a_01_ev32_ok
  | 17 => exact b5a_01_ev34_ok
  | 18 => exact b5a_01_ev36_ok
  | 19 => exact b5a_01_ev38_ok
  | 20 => exact b5a_01_ev40_ok
  | 21 => exact b5a_01_ev42_ok
  | 22 => exact b5a_01_ev44_ok
  | 23 => exact b5a_01_ev46_ok
  | _ + 24 => simp [b5a_01_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
