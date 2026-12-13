/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07baEven12

/-!
# Mixed Even (Final) for `[0.51805,0.5184]x[1.390688,1.391094]` (`P46-C2b-7`)

Even spins `ℓ ∈ [38..46]` for `b5bh_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07ba_ev38_0 :
    b5bh_07ba_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_1 :
    b5bh_07ba_evBoxOk 38 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_2 :
    b5bh_07ba_evBoxOk 38 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_3 :
    b5bh_07ba_evBoxOk 38 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_4 :
    b5bh_07ba_evBoxOk 38 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_5 :
    b5bh_07ba_evBoxOk 38 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_6 :
    b5bh_07ba_evBoxOk 38 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_7 :
    b5bh_07ba_evBoxOk 38 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_8 :
    b5bh_07ba_evBoxOk 38 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_9 :
    b5bh_07ba_evBoxOk 38 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_10 :
    b5bh_07ba_evBoxOk 38 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_11 :
    b5bh_07ba_evBoxOk 38 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_12 :
    b5bh_07ba_evBoxOk 38 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_m11 b5bh_07ba_m12 b5bh_07ba_m22
      b5bh_07ba_m11Col b5bh_07ba_m12Col b5bh_07ba_m22Col
      b5bh_07ba_hsI b5bh_07ba_hσI b5bh_07ba_heI
      38 48 1 39 1 b5bh_07ba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev38_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_07ba_ev40_0 :
    b5bh_07ba_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_1 :
    b5bh_07ba_evBoxOk 40 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_2 :
    b5bh_07ba_evBoxOk 40 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_3 :
    b5bh_07ba_evBoxOk 40 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_4 :
    b5bh_07ba_evBoxOk 40 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_5 :
    b5bh_07ba_evBoxOk 40 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_6 :
    b5bh_07ba_evBoxOk 40 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_7 :
    b5bh_07ba_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_8 :
    b5bh_07ba_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_m11 b5bh_07ba_m12 b5bh_07ba_m22
      b5bh_07ba_m11Col b5bh_07ba_m12Col b5bh_07ba_m22Col
      b5bh_07ba_hsI b5bh_07ba_hσI b5bh_07ba_heI
      40 48 1 41 1 b5bh_07ba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev40_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_07ba_ev42_0 :
    b5bh_07ba_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev42_1 :
    b5bh_07ba_evBoxOk 42 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev42_2 :
    b5bh_07ba_evBoxOk 42 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev42_3 :
    b5bh_07ba_evBoxOk 42 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev42_4 :
    b5bh_07ba_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev42_5 :
    b5bh_07ba_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_m11 b5bh_07ba_m12 b5bh_07ba_m22
      b5bh_07ba_m11Col b5bh_07ba_m12Col b5bh_07ba_m22Col
      b5bh_07ba_hsI b5bh_07ba_hσI b5bh_07ba_heI
      42 48 1 43 1 b5bh_07ba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_07ba_ev44_0 :
    b5bh_07ba_evBoxOk 44 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev44_1 :
    b5bh_07ba_evBoxOk 44 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev44_2 :
    b5bh_07ba_evBoxOk 44 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev44_3 :
    b5bh_07ba_evBoxOk 44 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_m11 b5bh_07ba_m12 b5bh_07ba_m22
      b5bh_07ba_m11Col b5bh_07ba_m12Col b5bh_07ba_m22Col
      b5bh_07ba_hsI b5bh_07ba_hσI b5bh_07ba_heI
      44 48 1 45 1 b5bh_07ba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev44_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev44_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_07ba_ev46_0 :
    b5bh_07ba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_07ba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_m11 b5bh_07ba_m12 b5bh_07ba_m22
      b5bh_07ba_m11Col b5bh_07ba_m12Col b5bh_07ba_m22Col
      b5bh_07ba_hsI b5bh_07ba_hσI b5bh_07ba_heI
      46 48 1 47 1 b5bh_07ba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_07ba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b5bh_07ba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b5bh_07ba_m11 b5bh_07ba_m12 b5bh_07ba_m22
      b5bh_07ba_m11Col b5bh_07ba_m12Col b5bh_07ba_m22Col
      82888 82944 222510 222575 160000
      48 1 b5bh_07ba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b5bh_07ba_ev0_ok
  | 1 => exact b5bh_07ba_ev2_ok
  | 2 => exact b5bh_07ba_ev4_ok
  | 3 => exact b5bh_07ba_ev6_ok
  | 4 => exact b5bh_07ba_ev8_ok
  | 5 => exact b5bh_07ba_ev10_ok
  | 6 => exact b5bh_07ba_ev12_ok
  | 7 => exact b5bh_07ba_ev14_ok
  | 8 => exact b5bh_07ba_ev16_ok
  | 9 => exact b5bh_07ba_ev18_ok
  | 10 => exact b5bh_07ba_ev20_ok
  | 11 => exact b5bh_07ba_ev22_ok
  | 12 => exact b5bh_07ba_ev24_ok
  | 13 => exact b5bh_07ba_ev26_ok
  | 14 => exact b5bh_07ba_ev28_ok
  | 15 => exact b5bh_07ba_ev30_ok
  | 16 => exact b5bh_07ba_ev32_ok
  | 17 => exact b5bh_07ba_ev34_ok
  | 18 => exact b5bh_07ba_ev36_ok
  | 19 => exact b5bh_07ba_ev38_ok
  | 20 => exact b5bh_07ba_ev40_ok
  | 21 => exact b5bh_07ba_ev42_ok
  | 22 => exact b5bh_07ba_ev44_ok
  | 23 => exact b5bh_07ba_ev46_ok
  | _ + 24 => simp [b5bh_07ba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
