/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abEven14

/-!
# Mixed Even (Final) for `[0.51275,0.5135]x[1.365,1.366875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..46]` for `m7bbhab_00ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00ab_ev42_0 :
    m7bbhab_00ab_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev42_1 :
    m7bbhab_00ab_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev42_2 :
    m7bbhab_00ab_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev42_3 :
    m7bbhab_00ab_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev42_4 :
    m7bbhab_00ab_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_m11 m7bbhab_00ab_m12 m7bbhab_00ab_m22
      m7bbhab_00ab_m11Col m7bbhab_00ab_m12Col m7bbhab_00ab_m22Col
      m7bbhab_00ab_hsI m7bbhab_00ab_hσI m7bbhab_00ab_heI
      42 48 1 43 1 m7bbhab_00ab_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbhab_00ab_ev44_0 :
    m7bbhab_00ab_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev44_1 :
    m7bbhab_00ab_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev44_2 :
    m7bbhab_00ab_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_m11 m7bbhab_00ab_m12 m7bbhab_00ab_m22
      m7bbhab_00ab_m11Col m7bbhab_00ab_m12Col m7bbhab_00ab_m22Col
      m7bbhab_00ab_hsI m7bbhab_00ab_hσI m7bbhab_00ab_heI
      44 48 1 45 1 m7bbhab_00ab_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbhab_00ab_ev46_0 :
    m7bbhab_00ab_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_m11 m7bbhab_00ab_m12 m7bbhab_00ab_m22
      m7bbhab_00ab_m11Col m7bbhab_00ab_m12Col m7bbhab_00ab_m22Col
      m7bbhab_00ab_hsI m7bbhab_00ab_hσI m7bbhab_00ab_heI
      46 48 1 47 1 m7bbhab_00ab_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7bbhab_00ab_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_m11 m7bbhab_00ab_m12 m7bbhab_00ab_m22
      m7bbhab_00ab_m11Col m7bbhab_00ab_m12Col m7bbhab_00ab_m22Col
      4102 4108 10920 10935 8000
      48 1 m7bbhab_00ab_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7bbhab_00ab_ev0_ok
  | 1 => exact m7bbhab_00ab_ev2_ok
  | 2 => exact m7bbhab_00ab_ev4_ok
  | 3 => exact m7bbhab_00ab_ev6_ok
  | 4 => exact m7bbhab_00ab_ev8_ok
  | 5 => exact m7bbhab_00ab_ev10_ok
  | 6 => exact m7bbhab_00ab_ev12_ok
  | 7 => exact m7bbhab_00ab_ev14_ok
  | 8 => exact m7bbhab_00ab_ev16_ok
  | 9 => exact m7bbhab_00ab_ev18_ok
  | 10 => exact m7bbhab_00ab_ev20_ok
  | 11 => exact m7bbhab_00ab_ev22_ok
  | 12 => exact m7bbhab_00ab_ev24_ok
  | 13 => exact m7bbhab_00ab_ev26_ok
  | 14 => exact m7bbhab_00ab_ev28_ok
  | 15 => exact m7bbhab_00ab_ev30_ok
  | 16 => exact m7bbhab_00ab_ev32_ok
  | 17 => exact m7bbhab_00ab_ev34_ok
  | 18 => exact m7bbhab_00ab_ev36_ok
  | 19 => exact m7bbhab_00ab_ev38_ok
  | 20 => exact m7bbhab_00ab_ev40_ok
  | 21 => exact m7bbhab_00ab_ev42_ok
  | 22 => exact m7bbhab_00ab_ev44_ok
  | 23 => exact m7bbhab_00ab_ev46_ok
  | _ + 24 => simp [m7bbhab_00ab_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
