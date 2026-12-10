/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Even15

/-!
# Mixed Even (Final) for `[0.5177,0.5184]x[1.37925,1.380667]` (`P46-C2b-7`)

Even spins `ℓ ∈ [46..46]` for `b5ar_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_03_ev46_0 :
    b5ar_03_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5ar_03_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_m11 b5ar_03_m12 b5ar_03_m22
      b5ar_03_m11Col b5ar_03_m12Col b5ar_03_m22Col
      b5ar_03_hsI b5ar_03_hσI b5ar_03_heI
      46 48 1 47 1 b5ar_03_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_03_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b5ar_03_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b5ar_03_m11 b5ar_03_m12 b5ar_03_m22
      b5ar_03_m11Col b5ar_03_m12Col b5ar_03_m22Col
      31062 31104 82755 82840 60000
      48 1 b5ar_03_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b5ar_03_ev0_ok
  | 1 => exact b5ar_03_ev2_ok
  | 2 => exact b5ar_03_ev4_ok
  | 3 => exact b5ar_03_ev6_ok
  | 4 => exact b5ar_03_ev8_ok
  | 5 => exact b5ar_03_ev10_ok
  | 6 => exact b5ar_03_ev12_ok
  | 7 => exact b5ar_03_ev14_ok
  | 8 => exact b5ar_03_ev16_ok
  | 9 => exact b5ar_03_ev18_ok
  | 10 => exact b5ar_03_ev20_ok
  | 11 => exact b5ar_03_ev22_ok
  | 12 => exact b5ar_03_ev24_ok
  | 13 => exact b5ar_03_ev26_ok
  | 14 => exact b5ar_03_ev28_ok
  | 15 => exact b5ar_03_ev30_ok
  | 16 => exact b5ar_03_ev32_ok
  | 17 => exact b5ar_03_ev34_ok
  | 18 => exact b5ar_03_ev36_ok
  | 19 => exact b5ar_03_ev38_ok
  | 20 => exact b5ar_03_ev40_ok
  | 21 => exact b5ar_03_ev42_ok
  | 22 => exact b5ar_03_ev44_ok
  | 23 => exact b5ar_03_ev46_ok
  | _ + 24 => simp [b5ar_03_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
