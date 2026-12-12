/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B20bEven15

/-!
# Mixed Even (Final) for `[0.516,0.517]x[1.3025,1.305]` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..46]` for `m8b_20b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_20b_ev40_0 :
    m8b_20b_evBoxOk 40 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_1 :
    m8b_20b_evBoxOk 40 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_2 :
    m8b_20b_evBoxOk 40 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_3 :
    m8b_20b_evBoxOk 40 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_4 :
    m8b_20b_evBoxOk 40 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_5 :
    m8b_20b_evBoxOk 40 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_6 :
    m8b_20b_evBoxOk 40 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_7 :
    m8b_20b_evBoxOk 40 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20b_m11 m8b_20b_m12 m8b_20b_m22
      m8b_20b_m11Col m8b_20b_m12Col m8b_20b_m22Col
      m8b_20b_hsI m8b_20b_hσI m8b_20b_heI
      40 48 1 41 1 m8b_20b_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8b_20b_ev42_0 :
    m8b_20b_evBoxOk 42 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev42_1 :
    m8b_20b_evBoxOk 42 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev42_2 :
    m8b_20b_evBoxOk 42 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev42_3 :
    m8b_20b_evBoxOk 42 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev42_4 :
    m8b_20b_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev42_5 :
    m8b_20b_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20b_m11 m8b_20b_m12 m8b_20b_m22
      m8b_20b_m11Col m8b_20b_m12Col m8b_20b_m22Col
      m8b_20b_hsI m8b_20b_hσI m8b_20b_heI
      42 48 1 43 1 m8b_20b_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8b_20b_ev44_0 :
    m8b_20b_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev44_1 :
    m8b_20b_evBoxOk 44 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev44_2 :
    m8b_20b_evBoxOk 44 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20b_m11 m8b_20b_m12 m8b_20b_m22
      m8b_20b_m11Col m8b_20b_m12Col m8b_20b_m22Col
      m8b_20b_hsI m8b_20b_hσI m8b_20b_heI
      44 48 1 45 1 m8b_20b_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m8b_20b_ev46_0 :
    m8b_20b_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8b_20b_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_20b_m11 m8b_20b_m12 m8b_20b_m22
      m8b_20b_m11Col m8b_20b_m12Col m8b_20b_m22Col
      m8b_20b_hsI m8b_20b_hσI m8b_20b_heI
      46 48 1 47 1 m8b_20b_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_20b_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m8b_20b_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m8b_20b_m11 m8b_20b_m12 m8b_20b_m22
      m8b_20b_m11Col m8b_20b_m12Col m8b_20b_m22Col
      1032 1034 2605 2610 2000
      48 1 m8b_20b_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m8b_20b_ev0_ok
  | 1 => exact m8b_20b_ev2_ok
  | 2 => exact m8b_20b_ev4_ok
  | 3 => exact m8b_20b_ev6_ok
  | 4 => exact m8b_20b_ev8_ok
  | 5 => exact m8b_20b_ev10_ok
  | 6 => exact m8b_20b_ev12_ok
  | 7 => exact m8b_20b_ev14_ok
  | 8 => exact m8b_20b_ev16_ok
  | 9 => exact m8b_20b_ev18_ok
  | 10 => exact m8b_20b_ev20_ok
  | 11 => exact m8b_20b_ev22_ok
  | 12 => exact m8b_20b_ev24_ok
  | 13 => exact m8b_20b_ev26_ok
  | 14 => exact m8b_20b_ev28_ok
  | 15 => exact m8b_20b_ev30_ok
  | 16 => exact m8b_20b_ev32_ok
  | 17 => exact m8b_20b_ev34_ok
  | 18 => exact m8b_20b_ev36_ok
  | 19 => exact m8b_20b_ev38_ok
  | 20 => exact m8b_20b_ev40_ok
  | 21 => exact m8b_20b_ev42_ok
  | 22 => exact m8b_20b_ev44_ok
  | 23 => exact m8b_20b_ev46_ok
  | _ + 24 => simp [m8b_20b_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
