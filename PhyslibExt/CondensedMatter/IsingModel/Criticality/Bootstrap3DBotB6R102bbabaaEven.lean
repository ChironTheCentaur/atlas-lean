/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaEven10

/-!
# Mixed Even (Final) for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [38..46]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbabaa_ev38_0 :
    b6r1_02bbabaa_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_1 :
    b6r1_02bbabaa_evBoxOk 38 ⟨79, 81, 2, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_2 :
    b6r1_02bbabaa_evBoxOk 38 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_3 :
    b6r1_02bbabaa_evBoxOk 38 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_4 :
    b6r1_02bbabaa_evBoxOk 38 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_5 :
    b6r1_02bbabaa_evBoxOk 38 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_6 :
    b6r1_02bbabaa_evBoxOk 38 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_7 :
    b6r1_02bbabaa_evBoxOk 38 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_8 :
    b6r1_02bbabaa_evBoxOk 38 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      38 48 1 39 1 b6r1_02bbabaa_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r1_02bbabaa_ev40_0 :
    b6r1_02bbabaa_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev40_1 :
    b6r1_02bbabaa_evBoxOk 40 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev40_2 :
    b6r1_02bbabaa_evBoxOk 40 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev40_3 :
    b6r1_02bbabaa_evBoxOk 40 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev40_4 :
    b6r1_02bbabaa_evBoxOk 40 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev40_5 :
    b6r1_02bbabaa_evBoxOk 40 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev40_6 :
    b6r1_02bbabaa_evBoxOk 40 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      40 48 1 41 1 b6r1_02bbabaa_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r1_02bbabaa_ev42_0 :
    b6r1_02bbabaa_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev42_1 :
    b6r1_02bbabaa_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev42_2 :
    b6r1_02bbabaa_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev42_3 :
    b6r1_02bbabaa_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev42_4 :
    b6r1_02bbabaa_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      42 48 1 43 1 b6r1_02bbabaa_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r1_02bbabaa_ev44_0 :
    b6r1_02bbabaa_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev44_1 :
    b6r1_02bbabaa_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev44_2 :
    b6r1_02bbabaa_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      44 48 1 45 1 b6r1_02bbabaa_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6r1_02bbabaa_ev46_0 :
    b6r1_02bbabaa_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      46 48 1 47 1 b6r1_02bbabaa_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b6r1_02bbabaa_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      82930 82937 223440 223460 160000
      48 1 b6r1_02bbabaa_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b6r1_02bbabaa_ev0_ok
  | 1 => exact b6r1_02bbabaa_ev2_ok
  | 2 => exact b6r1_02bbabaa_ev4_ok
  | 3 => exact b6r1_02bbabaa_ev6_ok
  | 4 => exact b6r1_02bbabaa_ev8_ok
  | 5 => exact b6r1_02bbabaa_ev10_ok
  | 6 => exact b6r1_02bbabaa_ev12_ok
  | 7 => exact b6r1_02bbabaa_ev14_ok
  | 8 => exact b6r1_02bbabaa_ev16_ok
  | 9 => exact b6r1_02bbabaa_ev18_ok
  | 10 => exact b6r1_02bbabaa_ev20_ok
  | 11 => exact b6r1_02bbabaa_ev22_ok
  | 12 => exact b6r1_02bbabaa_ev24_ok
  | 13 => exact b6r1_02bbabaa_ev26_ok
  | 14 => exact b6r1_02bbabaa_ev28_ok
  | 15 => exact b6r1_02bbabaa_ev30_ok
  | 16 => exact b6r1_02bbabaa_ev32_ok
  | 17 => exact b6r1_02bbabaa_ev34_ok
  | 18 => exact b6r1_02bbabaa_ev36_ok
  | 19 => exact b6r1_02bbabaa_ev38_ok
  | 20 => exact b6r1_02bbabaa_ev40_ok
  | 21 => exact b6r1_02bbabaa_ev42_ok
  | 22 => exact b6r1_02bbabaa_ev44_ok
  | 23 => exact b6r1_02bbabaa_ev46_ok
  | _ + 24 => simp [b6r1_02bbabaa_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
