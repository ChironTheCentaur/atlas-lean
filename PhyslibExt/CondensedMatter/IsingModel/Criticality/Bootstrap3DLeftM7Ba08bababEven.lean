/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bababEven11

/-!
# Mixed Even (Final) for `[0.512,0.512375]x[1.334375,1.335]` (`P46-C2b-7`)

Even spins `ℓ ∈ [34..46]` for `m7ba_08babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babab_ev34_0 :
    m7ba_08babab_evBoxOk 34 ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_1 :
    m7ba_08babab_evBoxOk 34 ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_2 :
    m7ba_08babab_evBoxOk 34 ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_3 :
    m7ba_08babab_evBoxOk 34 ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_4 :
    m7ba_08babab_evBoxOk 34 ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_5 :
    m7ba_08babab_evBoxOk 34 ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_6 :
    m7ba_08babab_evBoxOk 34 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_7 :
    m7ba_08babab_evBoxOk 34 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_8 :
    m7ba_08babab_evBoxOk 34 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_9 :
    m7ba_08babab_evBoxOk 34 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_10 :
    m7ba_08babab_evBoxOk 34 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_11 :
    m7ba_08babab_evBoxOk 34 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_12 :
    m7ba_08babab_evBoxOk 34 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_13 :
    m7ba_08babab_evBoxOk 34 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_14 :
    m7ba_08babab_evBoxOk 34 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      m7ba_08babab_hsI m7ba_08babab_hσI m7ba_08babab_heI
      34 48 1 35 1 m7ba_08babab_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev34_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_ev36_0 :
    m7ba_08babab_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_1 :
    m7ba_08babab_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_2 :
    m7ba_08babab_evBoxOk 36 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_3 :
    m7ba_08babab_evBoxOk 36 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_4 :
    m7ba_08babab_evBoxOk 36 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_5 :
    m7ba_08babab_evBoxOk 36 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_6 :
    m7ba_08babab_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_7 :
    m7ba_08babab_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_8 :
    m7ba_08babab_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_9 :
    m7ba_08babab_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_10 :
    m7ba_08babab_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_11 :
    m7ba_08babab_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      m7ba_08babab_hsI m7ba_08babab_hσI m7ba_08babab_heI
      36 48 1 37 1 m7ba_08babab_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev36_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_ev38_0 :
    m7ba_08babab_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_1 :
    m7ba_08babab_evBoxOk 38 ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_2 :
    m7ba_08babab_evBoxOk 38 ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_3 :
    m7ba_08babab_evBoxOk 38 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_4 :
    m7ba_08babab_evBoxOk 38 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_5 :
    m7ba_08babab_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_6 :
    m7ba_08babab_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_7 :
    m7ba_08babab_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_8 :
    m7ba_08babab_evBoxOk 38 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_9 :
    m7ba_08babab_evBoxOk 38 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      m7ba_08babab_hsI m7ba_08babab_hσI m7ba_08babab_heI
      38 48 1 39 1 m7ba_08babab_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev38_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_ev40_0 :
    m7ba_08babab_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_1 :
    m7ba_08babab_evBoxOk 40 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_2 :
    m7ba_08babab_evBoxOk 40 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_3 :
    m7ba_08babab_evBoxOk 40 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_4 :
    m7ba_08babab_evBoxOk 40 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_5 :
    m7ba_08babab_evBoxOk 40 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_6 :
    m7ba_08babab_evBoxOk 40 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_7 :
    m7ba_08babab_evBoxOk 40 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      m7ba_08babab_hsI m7ba_08babab_hσI m7ba_08babab_heI
      40 48 1 41 1 m7ba_08babab_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_ev42_0 :
    m7ba_08babab_evBoxOk 42 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev42_1 :
    m7ba_08babab_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev42_2 :
    m7ba_08babab_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev42_3 :
    m7ba_08babab_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev42_4 :
    m7ba_08babab_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      m7ba_08babab_hsI m7ba_08babab_hσI m7ba_08babab_heI
      42 48 1 43 1 m7ba_08babab_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_ev44_0 :
    m7ba_08babab_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev44_1 :
    m7ba_08babab_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev44_2 :
    m7ba_08babab_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      m7ba_08babab_hsI m7ba_08babab_hσI m7ba_08babab_heI
      44 48 1 45 1 m7ba_08babab_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7ba_08babab_ev46_0 :
    m7ba_08babab_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_08babab_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      m7ba_08babab_hsI m7ba_08babab_hσI m7ba_08babab_heI
      46 48 1 47 1 m7ba_08babab_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_08babab_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m7ba_08babab_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m7ba_08babab_m11 m7ba_08babab_m12 m7ba_08babab_m22
      m7ba_08babab_m11Col m7ba_08babab_m12Col m7ba_08babab_m22Col
      4096 4099 10675 10680 8000
      48 1 m7ba_08babab_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m7ba_08babab_ev0_ok
  | 1 => exact m7ba_08babab_ev2_ok
  | 2 => exact m7ba_08babab_ev4_ok
  | 3 => exact m7ba_08babab_ev6_ok
  | 4 => exact m7ba_08babab_ev8_ok
  | 5 => exact m7ba_08babab_ev10_ok
  | 6 => exact m7ba_08babab_ev12_ok
  | 7 => exact m7ba_08babab_ev14_ok
  | 8 => exact m7ba_08babab_ev16_ok
  | 9 => exact m7ba_08babab_ev18_ok
  | 10 => exact m7ba_08babab_ev20_ok
  | 11 => exact m7ba_08babab_ev22_ok
  | 12 => exact m7ba_08babab_ev24_ok
  | 13 => exact m7ba_08babab_ev26_ok
  | 14 => exact m7ba_08babab_ev28_ok
  | 15 => exact m7ba_08babab_ev30_ok
  | 16 => exact m7ba_08babab_ev32_ok
  | 17 => exact m7ba_08babab_ev34_ok
  | 18 => exact m7ba_08babab_ev36_ok
  | 19 => exact m7ba_08babab_ev38_ok
  | 20 => exact m7ba_08babab_ev40_ok
  | 21 => exact m7ba_08babab_ev42_ok
  | 22 => exact m7ba_08babab_ev44_ok
  | 23 => exact m7ba_08babab_ev46_ok
  | _ + 24 => simp [m7ba_08babab_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
