/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaEven12

/-!
# Mixed Even (Final) for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [44..46]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_ev44_0 :
    m5b_35bbbba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev44_1 :
    m5b_35bbbba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev44_2 :
    m5b_35bbbba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      44 48 1 45 1 m5b_35bbbba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m5b_35bbbba_ev46_0 :
    m5b_35bbbba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      46 48 1 47 1 m5b_35bbbba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m5b_35bbbba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      4093 4096 10630 10635 8000
      48 1 m5b_35bbbba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m5b_35bbbba_ev0_ok
  | 1 => exact m5b_35bbbba_ev2_ok
  | 2 => exact m5b_35bbbba_ev4_ok
  | 3 => exact m5b_35bbbba_ev6_ok
  | 4 => exact m5b_35bbbba_ev8_ok
  | 5 => exact m5b_35bbbba_ev10_ok
  | 6 => exact m5b_35bbbba_ev12_ok
  | 7 => exact m5b_35bbbba_ev14_ok
  | 8 => exact m5b_35bbbba_ev16_ok
  | 9 => exact m5b_35bbbba_ev18_ok
  | 10 => exact m5b_35bbbba_ev20_ok
  | 11 => exact m5b_35bbbba_ev22_ok
  | 12 => exact m5b_35bbbba_ev24_ok
  | 13 => exact m5b_35bbbba_ev26_ok
  | 14 => exact m5b_35bbbba_ev28_ok
  | 15 => exact m5b_35bbbba_ev30_ok
  | 16 => exact m5b_35bbbba_ev32_ok
  | 17 => exact m5b_35bbbba_ev34_ok
  | 18 => exact m5b_35bbbba_ev36_ok
  | 19 => exact m5b_35bbbba_ev38_ok
  | 20 => exact m5b_35bbbba_ev40_ok
  | 21 => exact m5b_35bbbba_ev42_ok
  | 22 => exact m5b_35bbbba_ev44_ok
  | 23 => exact m5b_35bbbba_ev46_ok
  | _ + 24 => simp [m5b_35bbbba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
