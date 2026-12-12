/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba12aaEven14

/-!
# Mixed Even (Final) for `[0.5135,0.51425]x[1.305,1.3075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [36..46]` for `m7ba_12aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_12aa_ev36_0 :
    m7ba_12aa_evBoxOk 36 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_1 :
    m7ba_12aa_evBoxOk 36 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_2 :
    m7ba_12aa_evBoxOk 36 ⟨76, 77, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_3 :
    m7ba_12aa_evBoxOk 36 ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_4 :
    m7ba_12aa_evBoxOk 36 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_5 :
    m7ba_12aa_evBoxOk 36 ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_6 :
    m7ba_12aa_evBoxOk 36 ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_7 :
    m7ba_12aa_evBoxOk 36 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_8 :
    m7ba_12aa_evBoxOk 36 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_9 :
    m7ba_12aa_evBoxOk 36 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_10 :
    m7ba_12aa_evBoxOk 36 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_11 :
    m7ba_12aa_evBoxOk 36 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_12 :
    m7ba_12aa_evBoxOk 36 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12aa_m11 m7ba_12aa_m12 m7ba_12aa_m22
      m7ba_12aa_m11Col m7ba_12aa_m12Col m7ba_12aa_m22Col
      m7ba_12aa_hsI m7ba_12aa_hσI m7ba_12aa_heI
      36 48 1 37 1 m7ba_12aa_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev36_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_12aa_ev38_0 :
    m7ba_12aa_evBoxOk 38 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_1 :
    m7ba_12aa_evBoxOk 38 ⟨79, 80, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_2 :
    m7ba_12aa_evBoxOk 38 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_3 :
    m7ba_12aa_evBoxOk 38 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_4 :
    m7ba_12aa_evBoxOk 38 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_5 :
    m7ba_12aa_evBoxOk 38 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_6 :
    m7ba_12aa_evBoxOk 38 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_7 :
    m7ba_12aa_evBoxOk 38 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_8 :
    m7ba_12aa_evBoxOk 38 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_9 :
    m7ba_12aa_evBoxOk 38 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12aa_m11 m7ba_12aa_m12 m7ba_12aa_m22
      m7ba_12aa_m11Col m7ba_12aa_m12Col m7ba_12aa_m22Col
      m7ba_12aa_hsI m7ba_12aa_hσI m7ba_12aa_heI
      38 48 1 39 1 m7ba_12aa_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev38_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_12aa_ev40_0 :
    m7ba_12aa_evBoxOk 40 ⟨82, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_1 :
    m7ba_12aa_evBoxOk 40 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_2 :
    m7ba_12aa_evBoxOk 40 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_3 :
    m7ba_12aa_evBoxOk 40 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_4 :
    m7ba_12aa_evBoxOk 40 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_5 :
    m7ba_12aa_evBoxOk 40 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_6 :
    m7ba_12aa_evBoxOk 40 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_7 :
    m7ba_12aa_evBoxOk 40 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12aa_m11 m7ba_12aa_m12 m7ba_12aa_m22
      m7ba_12aa_m11Col m7ba_12aa_m12Col m7ba_12aa_m22Col
      m7ba_12aa_hsI m7ba_12aa_hσI m7ba_12aa_heI
      40 48 1 41 1 m7ba_12aa_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_12aa_ev42_0 :
    m7ba_12aa_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev42_1 :
    m7ba_12aa_evBoxOk 42 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev42_2 :
    m7ba_12aa_evBoxOk 42 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev42_3 :
    m7ba_12aa_evBoxOk 42 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev42_4 :
    m7ba_12aa_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev42_5 :
    m7ba_12aa_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12aa_m11 m7ba_12aa_m12 m7ba_12aa_m22
      m7ba_12aa_m11Col m7ba_12aa_m12Col m7ba_12aa_m22Col
      m7ba_12aa_hsI m7ba_12aa_hσI m7ba_12aa_heI
      42 48 1 43 1 m7ba_12aa_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_12aa_ev44_0 :
    m7ba_12aa_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev44_1 :
    m7ba_12aa_evBoxOk 44 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev44_2 :
    m7ba_12aa_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12aa_m11 m7ba_12aa_m12 m7ba_12aa_m22
      m7ba_12aa_m11Col m7ba_12aa_m12Col m7ba_12aa_m22Col
      m7ba_12aa_hsI m7ba_12aa_hσI m7ba_12aa_heI
      44 48 1 45 1 m7ba_12aa_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_12aa_ev46_0 :
    m7ba_12aa_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7ba_12aa_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_12aa_m11 m7ba_12aa_m12 m7ba_12aa_m22
      m7ba_12aa_m11Col m7ba_12aa_m12Col m7ba_12aa_m22Col
      m7ba_12aa_hsI m7ba_12aa_hσI m7ba_12aa_heI
      46 48 1 47 1 m7ba_12aa_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_12aa_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7ba_12aa_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7ba_12aa_m11 m7ba_12aa_m12 m7ba_12aa_m22
      m7ba_12aa_m11Col m7ba_12aa_m12Col m7ba_12aa_m22Col
      2054 2057 5220 5230 4000
      48 1 m7ba_12aa_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7ba_12aa_ev0_ok
  | 1 => exact m7ba_12aa_ev2_ok
  | 2 => exact m7ba_12aa_ev4_ok
  | 3 => exact m7ba_12aa_ev6_ok
  | 4 => exact m7ba_12aa_ev8_ok
  | 5 => exact m7ba_12aa_ev10_ok
  | 6 => exact m7ba_12aa_ev12_ok
  | 7 => exact m7ba_12aa_ev14_ok
  | 8 => exact m7ba_12aa_ev16_ok
  | 9 => exact m7ba_12aa_ev18_ok
  | 10 => exact m7ba_12aa_ev20_ok
  | 11 => exact m7ba_12aa_ev22_ok
  | 12 => exact m7ba_12aa_ev24_ok
  | 13 => exact m7ba_12aa_ev26_ok
  | 14 => exact m7ba_12aa_ev28_ok
  | 15 => exact m7ba_12aa_ev30_ok
  | 16 => exact m7ba_12aa_ev32_ok
  | 17 => exact m7ba_12aa_ev34_ok
  | 18 => exact m7ba_12aa_ev36_ok
  | 19 => exact m7ba_12aa_ev38_ok
  | 20 => exact m7ba_12aa_ev40_ok
  | 21 => exact m7ba_12aa_ev42_ok
  | 22 => exact m7ba_12aa_ev44_ok
  | 23 => exact m7ba_12aa_ev46_ok
  | _ + 24 => simp [m7ba_12aa_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
