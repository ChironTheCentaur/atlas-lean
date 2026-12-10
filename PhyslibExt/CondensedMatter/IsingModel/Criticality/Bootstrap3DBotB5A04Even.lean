/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Even15

/-!
# Mixed Even (Final) for `[0.517,0.5177]x[1.380667,1.382083]` (`P46-C2b-7`)

Even spins `ℓ ∈ [46..46]` for `b5a_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a_04_ev46_0 :
    b5a_04_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      46 48 1 47 1 b5a_04_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b5a_04_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      31020 31062 82840 82925 60000
      48 1 b5a_04_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b5a_04_ev0_ok
  | 1 => exact b5a_04_ev2_ok
  | 2 => exact b5a_04_ev4_ok
  | 3 => exact b5a_04_ev6_ok
  | 4 => exact b5a_04_ev8_ok
  | 5 => exact b5a_04_ev10_ok
  | 6 => exact b5a_04_ev12_ok
  | 7 => exact b5a_04_ev14_ok
  | 8 => exact b5a_04_ev16_ok
  | 9 => exact b5a_04_ev18_ok
  | 10 => exact b5a_04_ev20_ok
  | 11 => exact b5a_04_ev22_ok
  | 12 => exact b5a_04_ev24_ok
  | 13 => exact b5a_04_ev26_ok
  | 14 => exact b5a_04_ev28_ok
  | 15 => exact b5a_04_ev30_ok
  | 16 => exact b5a_04_ev32_ok
  | 17 => exact b5a_04_ev34_ok
  | 18 => exact b5a_04_ev36_ok
  | 19 => exact b5a_04_ev38_ok
  | 20 => exact b5a_04_ev40_ok
  | 21 => exact b5a_04_ev42_ok
  | 22 => exact b5a_04_ev44_ok
  | 23 => exact b5a_04_ev46_ok
  | _ + 24 => simp [b5a_04_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
