/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even15

/-!
# Mixed Even (Final) for `[0.5155,0.516]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..46]` for `m9a3r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a3r_00_ev42_0 :
    m9a3r_00_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev42_1 :
    m9a3r_00_evBoxOk 42 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev42_2 :
    m9a3r_00_evBoxOk 42 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev42_3 :
    m9a3r_00_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev42_4 :
    m9a3r_00_evBoxOk 42 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_m11 m9a3r_00_m12 m9a3r_00_m22
      m9a3r_00_m11Col m9a3r_00_m12Col m9a3r_00_m22Col
      m9a3r_00_hsI m9a3r_00_hσI m9a3r_00_heI
      42 48 1 43 1 m9a3r_00_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_ev44_0 :
    m9a3r_00_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev44_1 :
    m9a3r_00_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev44_2 :
    m9a3r_00_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_m11 m9a3r_00_m12 m9a3r_00_m22
      m9a3r_00_m11Col m9a3r_00_m12Col m9a3r_00_m22Col
      m9a3r_00_hsI m9a3r_00_hσI m9a3r_00_heI
      44 48 1 45 1 m9a3r_00_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_ev46_0 :
    m9a3r_00_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9a3r_00_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_m11 m9a3r_00_m12 m9a3r_00_m22
      m9a3r_00_m11Col m9a3r_00_m12Col m9a3r_00_m22Col
      m9a3r_00_hsI m9a3r_00_hσI m9a3r_00_heI
      46 48 1 47 1 m9a3r_00_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9a3r_00_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9a3r_00_m11 m9a3r_00_m12 m9a3r_00_m22
      m9a3r_00_m11Col m9a3r_00_m12Col m9a3r_00_m22Col
      8248 8256 21835 21860 16000
      48 1 m9a3r_00_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9a3r_00_ev0_ok
  | 1 => exact m9a3r_00_ev2_ok
  | 2 => exact m9a3r_00_ev4_ok
  | 3 => exact m9a3r_00_ev6_ok
  | 4 => exact m9a3r_00_ev8_ok
  | 5 => exact m9a3r_00_ev10_ok
  | 6 => exact m9a3r_00_ev12_ok
  | 7 => exact m9a3r_00_ev14_ok
  | 8 => exact m9a3r_00_ev16_ok
  | 9 => exact m9a3r_00_ev18_ok
  | 10 => exact m9a3r_00_ev20_ok
  | 11 => exact m9a3r_00_ev22_ok
  | 12 => exact m9a3r_00_ev24_ok
  | 13 => exact m9a3r_00_ev26_ok
  | 14 => exact m9a3r_00_ev28_ok
  | 15 => exact m9a3r_00_ev30_ok
  | 16 => exact m9a3r_00_ev32_ok
  | 17 => exact m9a3r_00_ev34_ok
  | 18 => exact m9a3r_00_ev36_ok
  | 19 => exact m9a3r_00_ev38_ok
  | 20 => exact m9a3r_00_ev40_ok
  | 21 => exact m9a3r_00_ev42_ok
  | 22 => exact m9a3r_00_ev44_ok
  | 23 => exact m9a3r_00_ev46_ok
  | _ + 24 => simp [m9a3r_00_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
