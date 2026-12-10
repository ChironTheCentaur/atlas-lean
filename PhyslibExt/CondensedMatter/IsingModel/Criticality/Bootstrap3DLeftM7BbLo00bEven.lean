/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bEven14

/-!
# Mixed Even (Final) for `[0.512,0.5135]x[1.336875,1.33875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..46]` for `m7bblo_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_00b_ev40_0 :
    m7bblo_00b_evBoxOk 40 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev40_1 :
    m7bblo_00b_evBoxOk 40 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev40_2 :
    m7bblo_00b_evBoxOk 40 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev40_3 :
    m7bblo_00b_evBoxOk 40 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev40_4 :
    m7bblo_00b_evBoxOk 40 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev40_5 :
    m7bblo_00b_evBoxOk 40 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev40_6 :
    m7bblo_00b_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      40 48 1 41 1 m7bblo_00b_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bblo_00b_ev42_0 :
    m7bblo_00b_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev42_1 :
    m7bblo_00b_evBoxOk 42 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev42_2 :
    m7bblo_00b_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev42_3 :
    m7bblo_00b_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev42_4 :
    m7bblo_00b_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      42 48 1 43 1 m7bblo_00b_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bblo_00b_ev44_0 :
    m7bblo_00b_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev44_1 :
    m7bblo_00b_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev44_2 :
    m7bblo_00b_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      44 48 1 45 1 m7bblo_00b_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bblo_00b_ev46_0 :
    m7bblo_00b_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      46 48 1 47 1 m7bblo_00b_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7bblo_00b_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      4096 4108 10695 10710 8000
      48 1 m7bblo_00b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7bblo_00b_ev0_ok
  | 1 => exact m7bblo_00b_ev2_ok
  | 2 => exact m7bblo_00b_ev4_ok
  | 3 => exact m7bblo_00b_ev6_ok
  | 4 => exact m7bblo_00b_ev8_ok
  | 5 => exact m7bblo_00b_ev10_ok
  | 6 => exact m7bblo_00b_ev12_ok
  | 7 => exact m7bblo_00b_ev14_ok
  | 8 => exact m7bblo_00b_ev16_ok
  | 9 => exact m7bblo_00b_ev18_ok
  | 10 => exact m7bblo_00b_ev20_ok
  | 11 => exact m7bblo_00b_ev22_ok
  | 12 => exact m7bblo_00b_ev24_ok
  | 13 => exact m7bblo_00b_ev26_ok
  | 14 => exact m7bblo_00b_ev28_ok
  | 15 => exact m7bblo_00b_ev30_ok
  | 16 => exact m7bblo_00b_ev32_ok
  | 17 => exact m7bblo_00b_ev34_ok
  | 18 => exact m7bblo_00b_ev36_ok
  | 19 => exact m7bblo_00b_ev38_ok
  | 20 => exact m7bblo_00b_ev40_ok
  | 21 => exact m7bblo_00b_ev42_ok
  | 22 => exact m7bblo_00b_ev44_ok
  | 23 => exact m7bblo_00b_ev46_ok
  | _ + 24 => simp [m7bblo_00b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
