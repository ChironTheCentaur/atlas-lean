/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaEven11

/-!
# Mixed Even (Final) for `[0.51425,0.514625]x[1.25125,1.2525]` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..46]` for `m7a_28abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_28abba_ev42_0 :
    m7a_28abba_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev42_1 :
    m7a_28abba_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev42_2 :
    m7a_28abba_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev42_3 :
    m7a_28abba_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev42_4 :
    m7a_28abba_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28abba_m11 m7a_28abba_m12 m7a_28abba_m22
      m7a_28abba_m11Col m7a_28abba_m12Col m7a_28abba_m22Col
      m7a_28abba_hsI m7a_28abba_hσI m7a_28abba_heI
      42 48 1 43 1 m7a_28abba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_28abba_ev44_0 :
    m7a_28abba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev44_1 :
    m7a_28abba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev44_2 :
    m7a_28abba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28abba_m11 m7a_28abba_m12 m7a_28abba_m22
      m7a_28abba_m11Col m7a_28abba_m12Col m7a_28abba_m22Col
      m7a_28abba_hsI m7a_28abba_hσI m7a_28abba_heI
      44 48 1 45 1 m7a_28abba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7a_28abba_ev46_0 :
    m7a_28abba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7a_28abba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28abba_m11 m7a_28abba_m12 m7a_28abba_m22
      m7a_28abba_m11Col m7a_28abba_m12Col m7a_28abba_m22Col
      m7a_28abba_hsI m7a_28abba_hσI m7a_28abba_heI
      46 48 1 47 1 m7a_28abba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7a_28abba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7a_28abba_m11 m7a_28abba_m12 m7a_28abba_m22
      m7a_28abba_m11Col m7a_28abba_m12Col m7a_28abba_m22Col
      4114 4117 10010 10020 8000
      48 1 m7a_28abba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7a_28abba_ev0_ok
  | 1 => exact m7a_28abba_ev2_ok
  | 2 => exact m7a_28abba_ev4_ok
  | 3 => exact m7a_28abba_ev6_ok
  | 4 => exact m7a_28abba_ev8_ok
  | 5 => exact m7a_28abba_ev10_ok
  | 6 => exact m7a_28abba_ev12_ok
  | 7 => exact m7a_28abba_ev14_ok
  | 8 => exact m7a_28abba_ev16_ok
  | 9 => exact m7a_28abba_ev18_ok
  | 10 => exact m7a_28abba_ev20_ok
  | 11 => exact m7a_28abba_ev22_ok
  | 12 => exact m7a_28abba_ev24_ok
  | 13 => exact m7a_28abba_ev26_ok
  | 14 => exact m7a_28abba_ev28_ok
  | 15 => exact m7a_28abba_ev30_ok
  | 16 => exact m7a_28abba_ev32_ok
  | 17 => exact m7a_28abba_ev34_ok
  | 18 => exact m7a_28abba_ev36_ok
  | 19 => exact m7a_28abba_ev38_ok
  | 20 => exact m7a_28abba_ev40_ok
  | 21 => exact m7a_28abba_ev42_ok
  | 22 => exact m7a_28abba_ev44_ok
  | 23 => exact m7a_28abba_ev46_ok
  | _ + 24 => simp [m7a_28abba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
