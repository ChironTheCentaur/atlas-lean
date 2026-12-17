/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbbEven12

/-!
# Mixed Even (Final) for `[0.511625,0.512]x[1.329375,1.33]` (`P46-C2b-7`)

Even spins `ℓ ∈ [44..46]` for `m5b_35bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbbb_ev44_0 :
    m5b_35bbbbb_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_ev44_1 :
    m5b_35bbbbb_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_ev44_2 :
    m5b_35bbbbb_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbbb_m11 m5b_35bbbbb_m12 m5b_35bbbbb_m22
      m5b_35bbbbb_m11Col m5b_35bbbbb_m12Col m5b_35bbbbb_m22Col
      m5b_35bbbbb_hsI m5b_35bbbbb_hσI m5b_35bbbbb_heI
      44 48 1 45 1 m5b_35bbbbb_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbbb_ev46_0 :
    m5b_35bbbbb_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbbb_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbbb_m11 m5b_35bbbbb_m12 m5b_35bbbbb_m22
      m5b_35bbbbb_m11Col m5b_35bbbbb_m12Col m5b_35bbbbb_m22Col
      m5b_35bbbbb_hsI m5b_35bbbbb_hσI m5b_35bbbbb_heI
      46 48 1 47 1 m5b_35bbbbb_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbbb_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m5b_35bbbbb_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m5b_35bbbbb_m11 m5b_35bbbbb_m12 m5b_35bbbbb_m22
      m5b_35bbbbb_m11Col m5b_35bbbbb_m12Col m5b_35bbbbb_m22Col
      4093 4096 10635 10640 8000
      48 1 m5b_35bbbbb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m5b_35bbbbb_ev0_ok
  | 1 => exact m5b_35bbbbb_ev2_ok
  | 2 => exact m5b_35bbbbb_ev4_ok
  | 3 => exact m5b_35bbbbb_ev6_ok
  | 4 => exact m5b_35bbbbb_ev8_ok
  | 5 => exact m5b_35bbbbb_ev10_ok
  | 6 => exact m5b_35bbbbb_ev12_ok
  | 7 => exact m5b_35bbbbb_ev14_ok
  | 8 => exact m5b_35bbbbb_ev16_ok
  | 9 => exact m5b_35bbbbb_ev18_ok
  | 10 => exact m5b_35bbbbb_ev20_ok
  | 11 => exact m5b_35bbbbb_ev22_ok
  | 12 => exact m5b_35bbbbb_ev24_ok
  | 13 => exact m5b_35bbbbb_ev26_ok
  | 14 => exact m5b_35bbbbb_ev28_ok
  | 15 => exact m5b_35bbbbb_ev30_ok
  | 16 => exact m5b_35bbbbb_ev32_ok
  | 17 => exact m5b_35bbbbb_ev34_ok
  | 18 => exact m5b_35bbbbb_ev36_ok
  | 19 => exact m5b_35bbbbb_ev38_ok
  | 20 => exact m5b_35bbbbb_ev40_ok
  | 21 => exact m5b_35bbbbb_ev42_ok
  | 22 => exact m5b_35bbbbb_ev44_ok
  | 23 => exact m5b_35bbbbb_ev46_ok
  | _ + 24 => simp [m5b_35bbbbb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
