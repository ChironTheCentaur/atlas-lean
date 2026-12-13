/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05Even13

/-!
# Mixed Even (Final) for `[0.5177,0.5184]x[1.389063,1.389875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [38..46]` for `b5bh_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_05_ev38_0 :
    b5bh_05_evBoxOk 38 ⟨78, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_1 :
    b5bh_05_evBoxOk 38 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_2 :
    b5bh_05_evBoxOk 38 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_3 :
    b5bh_05_evBoxOk 38 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_4 :
    b5bh_05_evBoxOk 38 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_5 :
    b5bh_05_evBoxOk 38 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_6 :
    b5bh_05_evBoxOk 38 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_7 :
    b5bh_05_evBoxOk 38 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_8 :
    b5bh_05_evBoxOk 38 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_9 :
    b5bh_05_evBoxOk 38 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_10 :
    b5bh_05_evBoxOk 38 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_11 :
    b5bh_05_evBoxOk 38 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_12 :
    b5bh_05_evBoxOk 38 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_05_m11 b5bh_05_m12 b5bh_05_m22
      b5bh_05_m11Col b5bh_05_m12Col b5bh_05_m22Col
      b5bh_05_hsI b5bh_05_hσI b5bh_05_heI
      38 48 1 39 1 b5bh_05_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev38_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_05_ev40_0 :
    b5bh_05_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_1 :
    b5bh_05_evBoxOk 40 ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_2 :
    b5bh_05_evBoxOk 40 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_3 :
    b5bh_05_evBoxOk 40 ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_4 :
    b5bh_05_evBoxOk 40 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_5 :
    b5bh_05_evBoxOk 40 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_6 :
    b5bh_05_evBoxOk 40 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_7 :
    b5bh_05_evBoxOk 40 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_8 :
    b5bh_05_evBoxOk 40 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_05_m11 b5bh_05_m12 b5bh_05_m22
      b5bh_05_m11Col b5bh_05_m12Col b5bh_05_m22Col
      b5bh_05_hsI b5bh_05_hσI b5bh_05_heI
      40 48 1 41 1 b5bh_05_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev40_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_05_ev42_0 :
    b5bh_05_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev42_1 :
    b5bh_05_evBoxOk 42 ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev42_2 :
    b5bh_05_evBoxOk 42 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev42_3 :
    b5bh_05_evBoxOk 42 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev42_4 :
    b5bh_05_evBoxOk 42 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev42_5 :
    b5bh_05_evBoxOk 42 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_05_m11 b5bh_05_m12 b5bh_05_m22
      b5bh_05_m11Col b5bh_05_m12Col b5bh_05_m22Col
      b5bh_05_hsI b5bh_05_hσI b5bh_05_heI
      42 48 1 43 1 b5bh_05_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_05_ev44_0 :
    b5bh_05_evBoxOk 44 ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev44_1 :
    b5bh_05_evBoxOk 44 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev44_2 :
    b5bh_05_evBoxOk 44 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev44_3 :
    b5bh_05_evBoxOk 44 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_05_m11 b5bh_05_m12 b5bh_05_m22
      b5bh_05_m11Col b5bh_05_m12Col b5bh_05_m22Col
      b5bh_05_hsI b5bh_05_hσI b5bh_05_heI
      44 48 1 45 1 b5bh_05_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev44_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev44_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b5bh_05_ev46_0 :
    b5bh_05_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bh_05_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_05_m11 b5bh_05_m12 b5bh_05_m22
      b5bh_05_m11Col b5bh_05_m12Col b5bh_05_m22Col
      b5bh_05_hsI b5bh_05_hσI b5bh_05_heI
      46 48 1 47 1 b5bh_05_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bh_05_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b5bh_05_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b5bh_05_m11 b5bh_05_m12 b5bh_05_m22
      b5bh_05_m11Col b5bh_05_m12Col b5bh_05_m22Col
      41416 41472 111125 111190 80000
      48 1 b5bh_05_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b5bh_05_ev0_ok
  | 1 => exact b5bh_05_ev2_ok
  | 2 => exact b5bh_05_ev4_ok
  | 3 => exact b5bh_05_ev6_ok
  | 4 => exact b5bh_05_ev8_ok
  | 5 => exact b5bh_05_ev10_ok
  | 6 => exact b5bh_05_ev12_ok
  | 7 => exact b5bh_05_ev14_ok
  | 8 => exact b5bh_05_ev16_ok
  | 9 => exact b5bh_05_ev18_ok
  | 10 => exact b5bh_05_ev20_ok
  | 11 => exact b5bh_05_ev22_ok
  | 12 => exact b5bh_05_ev24_ok
  | 13 => exact b5bh_05_ev26_ok
  | 14 => exact b5bh_05_ev28_ok
  | 15 => exact b5bh_05_ev30_ok
  | 16 => exact b5bh_05_ev32_ok
  | 17 => exact b5bh_05_ev34_ok
  | 18 => exact b5bh_05_ev36_ok
  | 19 => exact b5bh_05_ev38_ok
  | 20 => exact b5bh_05_ev40_ok
  | 21 => exact b5bh_05_ev42_ok
  | 22 => exact b5bh_05_ev44_ok
  | 23 => exact b5bh_05_ev46_ok
  | _ + 24 => simp [b5bh_05_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
