/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbaEven10

/-!
# Mixed Even (Final) for `[0.5177,0.5184]x[1.3185,1.31925]` (`P46-C2b-7`)

Even spins `ℓ ∈ [38..46]` for `b3b_09bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbba_ev38_0 :
    b3b_09bbba_evBoxOk 38 ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_1 :
    b3b_09bbba_evBoxOk 38 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_2 :
    b3b_09bbba_evBoxOk 38 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_3 :
    b3b_09bbba_evBoxOk 38 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_4 :
    b3b_09bbba_evBoxOk 38 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_5 :
    b3b_09bbba_evBoxOk 38 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_6 :
    b3b_09bbba_evBoxOk 38 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_7 :
    b3b_09bbba_evBoxOk 38 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_8 :
    b3b_09bbba_evBoxOk 38 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_m11 b3b_09bbba_m12 b3b_09bbba_m22
      b3b_09bbba_m11Col b3b_09bbba_m12Col b3b_09bbba_m22Col
      b3b_09bbba_hsI b3b_09bbba_hσI b3b_09bbba_heI
      38 48 1 39 1 b3b_09bbba_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev38_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3b_09bbba_ev40_0 :
    b3b_09bbba_evBoxOk 40 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev40_1 :
    b3b_09bbba_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev40_2 :
    b3b_09bbba_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev40_3 :
    b3b_09bbba_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev40_4 :
    b3b_09bbba_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev40_5 :
    b3b_09bbba_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev40_6 :
    b3b_09bbba_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_m11 b3b_09bbba_m12 b3b_09bbba_m22
      b3b_09bbba_m11Col b3b_09bbba_m12Col b3b_09bbba_m22Col
      b3b_09bbba_hsI b3b_09bbba_hσI b3b_09bbba_heI
      40 48 1 41 1 b3b_09bbba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3b_09bbba_ev42_0 :
    b3b_09bbba_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev42_1 :
    b3b_09bbba_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev42_2 :
    b3b_09bbba_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev42_3 :
    b3b_09bbba_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev42_4 :
    b3b_09bbba_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_m11 b3b_09bbba_m12 b3b_09bbba_m22
      b3b_09bbba_m11Col b3b_09bbba_m12Col b3b_09bbba_m22Col
      b3b_09bbba_hsI b3b_09bbba_hσI b3b_09bbba_heI
      42 48 1 43 1 b3b_09bbba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3b_09bbba_ev44_0 :
    b3b_09bbba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev44_1 :
    b3b_09bbba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev44_2 :
    b3b_09bbba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_m11 b3b_09bbba_m12 b3b_09bbba_m22
      b3b_09bbba_m11Col b3b_09bbba_m12Col b3b_09bbba_m22Col
      b3b_09bbba_hsI b3b_09bbba_hσI b3b_09bbba_heI
      44 48 1 45 1 b3b_09bbba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b3b_09bbba_ev46_0 :
    b3b_09bbba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_09bbba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_m11 b3b_09bbba_m12 b3b_09bbba_m22
      b3b_09bbba_m11Col b3b_09bbba_m12Col b3b_09bbba_m22Col
      b3b_09bbba_hsI b3b_09bbba_hσI b3b_09bbba_heI
      46 48 1 47 1 b3b_09bbba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_09bbba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b3b_09bbba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b3b_09bbba_m11 b3b_09bbba_m12 b3b_09bbba_m22
      b3b_09bbba_m11Col b3b_09bbba_m12Col b3b_09bbba_m22Col
      10354 10368 26370 26385 20000
      48 1 b3b_09bbba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b3b_09bbba_ev0_ok
  | 1 => exact b3b_09bbba_ev2_ok
  | 2 => exact b3b_09bbba_ev4_ok
  | 3 => exact b3b_09bbba_ev6_ok
  | 4 => exact b3b_09bbba_ev8_ok
  | 5 => exact b3b_09bbba_ev10_ok
  | 6 => exact b3b_09bbba_ev12_ok
  | 7 => exact b3b_09bbba_ev14_ok
  | 8 => exact b3b_09bbba_ev16_ok
  | 9 => exact b3b_09bbba_ev18_ok
  | 10 => exact b3b_09bbba_ev20_ok
  | 11 => exact b3b_09bbba_ev22_ok
  | 12 => exact b3b_09bbba_ev24_ok
  | 13 => exact b3b_09bbba_ev26_ok
  | 14 => exact b3b_09bbba_ev28_ok
  | 15 => exact b3b_09bbba_ev30_ok
  | 16 => exact b3b_09bbba_ev32_ok
  | 17 => exact b3b_09bbba_ev34_ok
  | 18 => exact b3b_09bbba_ev36_ok
  | 19 => exact b3b_09bbba_ev38_ok
  | 20 => exact b3b_09bbba_ev40_ok
  | 21 => exact b3b_09bbba_ev42_ok
  | 22 => exact b3b_09bbba_ev44_ok
  | 23 => exact b3b_09bbba_ev46_ok
  | _ + 24 => simp [b3b_09bbba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
