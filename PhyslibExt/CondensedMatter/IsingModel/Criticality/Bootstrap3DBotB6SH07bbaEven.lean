/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbaEven9

/-!
# Mixed Even (Final) for `[0.517613,0.5177]x[1.39775,1.397875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [36..46]` for `b6sh_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bba_ev36_0 :
    b6sh_07bba_evBoxOk 36 ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_1 :
    b6sh_07bba_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_2 :
    b6sh_07bba_evBoxOk 36 ⟨38, 39, 1, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_3 :
    b6sh_07bba_evBoxOk 36 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_4 :
    b6sh_07bba_evBoxOk 36 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_5 :
    b6sh_07bba_evBoxOk 36 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_6 :
    b6sh_07bba_evBoxOk 36 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_7 :
    b6sh_07bba_evBoxOk 36 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_8 :
    b6sh_07bba_evBoxOk 36 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_9 :
    b6sh_07bba_evBoxOk 36 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_10 :
    b6sh_07bba_evBoxOk 36 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_11 :
    b6sh_07bba_evBoxOk 36 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_m11 b6sh_07bba_m12 b6sh_07bba_m22
      b6sh_07bba_m11Col b6sh_07bba_m12Col b6sh_07bba_m22Col
      b6sh_07bba_hsI b6sh_07bba_hσI b6sh_07bba_heI
      36 48 1 37 1 b6sh_07bba_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev36_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sh_07bba_ev38_0 :
    b6sh_07bba_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_1 :
    b6sh_07bba_evBoxOk 38 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_2 :
    b6sh_07bba_evBoxOk 38 ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_3 :
    b6sh_07bba_evBoxOk 38 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_4 :
    b6sh_07bba_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_5 :
    b6sh_07bba_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_6 :
    b6sh_07bba_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_7 :
    b6sh_07bba_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_8 :
    b6sh_07bba_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_9 :
    b6sh_07bba_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_m11 b6sh_07bba_m12 b6sh_07bba_m22
      b6sh_07bba_m11Col b6sh_07bba_m12Col b6sh_07bba_m22Col
      b6sh_07bba_hsI b6sh_07bba_hσI b6sh_07bba_heI
      38 48 1 39 1 b6sh_07bba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev38_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sh_07bba_ev40_0 :
    b6sh_07bba_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev40_1 :
    b6sh_07bba_evBoxOk 40 ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev40_2 :
    b6sh_07bba_evBoxOk 40 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev40_3 :
    b6sh_07bba_evBoxOk 40 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev40_4 :
    b6sh_07bba_evBoxOk 40 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev40_5 :
    b6sh_07bba_evBoxOk 40 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev40_6 :
    b6sh_07bba_evBoxOk 40 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_m11 b6sh_07bba_m12 b6sh_07bba_m22
      b6sh_07bba_m11Col b6sh_07bba_m12Col b6sh_07bba_m22Col
      b6sh_07bba_hsI b6sh_07bba_hσI b6sh_07bba_heI
      40 48 1 41 1 b6sh_07bba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sh_07bba_ev42_0 :
    b6sh_07bba_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev42_1 :
    b6sh_07bba_evBoxOk 42 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev42_2 :
    b6sh_07bba_evBoxOk 42 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev42_3 :
    b6sh_07bba_evBoxOk 42 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev42_4 :
    b6sh_07bba_evBoxOk 42 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_m11 b6sh_07bba_m12 b6sh_07bba_m22
      b6sh_07bba_m11Col b6sh_07bba_m12Col b6sh_07bba_m22Col
      b6sh_07bba_hsI b6sh_07bba_hσI b6sh_07bba_heI
      42 48 1 43 1 b6sh_07bba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sh_07bba_ev44_0 :
    b6sh_07bba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev44_1 :
    b6sh_07bba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev44_2 :
    b6sh_07bba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_m11 b6sh_07bba_m12 b6sh_07bba_m22
      b6sh_07bba_m11Col b6sh_07bba_m12Col b6sh_07bba_m22Col
      b6sh_07bba_hsI b6sh_07bba_hσI b6sh_07bba_heI
      44 48 1 45 1 b6sh_07bba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6sh_07bba_ev46_0 :
    b6sh_07bba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_07bba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_m11 b6sh_07bba_m12 b6sh_07bba_m22
      b6sh_07bba_m11Col b6sh_07bba_m12Col b6sh_07bba_m22Col
      b6sh_07bba_hsI b6sh_07bba_hσI b6sh_07bba_heI
      46 48 1 47 1 b6sh_07bba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_07bba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b6sh_07bba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b6sh_07bba_m11 b6sh_07bba_m12 b6sh_07bba_m22
      b6sh_07bba_m11Col b6sh_07bba_m12Col b6sh_07bba_m22Col
      41409 41416 111820 111830 80000
      48 1 b6sh_07bba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b6sh_07bba_ev0_ok
  | 1 => exact b6sh_07bba_ev2_ok
  | 2 => exact b6sh_07bba_ev4_ok
  | 3 => exact b6sh_07bba_ev6_ok
  | 4 => exact b6sh_07bba_ev8_ok
  | 5 => exact b6sh_07bba_ev10_ok
  | 6 => exact b6sh_07bba_ev12_ok
  | 7 => exact b6sh_07bba_ev14_ok
  | 8 => exact b6sh_07bba_ev16_ok
  | 9 => exact b6sh_07bba_ev18_ok
  | 10 => exact b6sh_07bba_ev20_ok
  | 11 => exact b6sh_07bba_ev22_ok
  | 12 => exact b6sh_07bba_ev24_ok
  | 13 => exact b6sh_07bba_ev26_ok
  | 14 => exact b6sh_07bba_ev28_ok
  | 15 => exact b6sh_07bba_ev30_ok
  | 16 => exact b6sh_07bba_ev32_ok
  | 17 => exact b6sh_07bba_ev34_ok
  | 18 => exact b6sh_07bba_ev36_ok
  | 19 => exact b6sh_07bba_ev38_ok
  | 20 => exact b6sh_07bba_ev40_ok
  | 21 => exact b6sh_07bba_ev42_ok
  | 22 => exact b6sh_07bba_ev44_ok
  | 23 => exact b6sh_07bba_ev46_ok
  | _ + 24 => simp [b6sh_07bba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
