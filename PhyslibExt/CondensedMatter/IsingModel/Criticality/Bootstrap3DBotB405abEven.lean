/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abEven15

/-!
# Mixed Even (Final) for `[0.5177,0.5184]x[1.345,1.3475]` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..46]` for `b4_05ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_05ab_ev42_0 :
    b4_05ab_evBoxOk 42 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev42_1 :
    b4_05ab_evBoxOk 42 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev42_2 :
    b4_05ab_evBoxOk 42 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev42_3 :
    b4_05ab_evBoxOk 42 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev42_4 :
    b4_05ab_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev42_5 :
    b4_05ab_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_m11 b4_05ab_m12 b4_05ab_m22
      b4_05ab_m11Col b4_05ab_m12Col b4_05ab_m22Col
      b4_05ab_hsI b4_05ab_hσI b4_05ab_heI
      42 48 1 43 1 b4_05ab_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_05ab_ev44_0 :
    b4_05ab_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev44_1 :
    b4_05ab_evBoxOk 44 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev44_2 :
    b4_05ab_evBoxOk 44 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_m11 b4_05ab_m12 b4_05ab_m22
      b4_05ab_m11Col b4_05ab_m12Col b4_05ab_m22Col
      b4_05ab_hsI b4_05ab_hσI b4_05ab_heI
      44 48 1 45 1 b4_05ab_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b4_05ab_ev46_0 :
    b4_05ab_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b4_05ab_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_m11 b4_05ab_m12 b4_05ab_m22
      b4_05ab_m11Col b4_05ab_m12Col b4_05ab_m22Col
      b4_05ab_hsI b4_05ab_hσI b4_05ab_heI
      46 48 1 47 1 b4_05ab_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05ab_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b4_05ab_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b4_05ab_m11 b4_05ab_m12 b4_05ab_m22
      b4_05ab_m11Col b4_05ab_m12Col b4_05ab_m22Col
      5177 5184 13450 13475 10000
      48 1 b4_05ab_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b4_05ab_ev0_ok
  | 1 => exact b4_05ab_ev2_ok
  | 2 => exact b4_05ab_ev4_ok
  | 3 => exact b4_05ab_ev6_ok
  | 4 => exact b4_05ab_ev8_ok
  | 5 => exact b4_05ab_ev10_ok
  | 6 => exact b4_05ab_ev12_ok
  | 7 => exact b4_05ab_ev14_ok
  | 8 => exact b4_05ab_ev16_ok
  | 9 => exact b4_05ab_ev18_ok
  | 10 => exact b4_05ab_ev20_ok
  | 11 => exact b4_05ab_ev22_ok
  | 12 => exact b4_05ab_ev24_ok
  | 13 => exact b4_05ab_ev26_ok
  | 14 => exact b4_05ab_ev28_ok
  | 15 => exact b4_05ab_ev30_ok
  | 16 => exact b4_05ab_ev32_ok
  | 17 => exact b4_05ab_ev34_ok
  | 18 => exact b4_05ab_ev36_ok
  | 19 => exact b4_05ab_ev38_ok
  | 20 => exact b4_05ab_ev40_ok
  | 21 => exact b4_05ab_ev42_ok
  | 22 => exact b4_05ab_ev44_ok
  | 23 => exact b4_05ab_ev46_ok
  | _ + 24 => simp [b4_05ab_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
