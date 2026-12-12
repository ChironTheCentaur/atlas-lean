/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baEven10

/-!
# Mixed Even (Final) for `[0.51805,0.518225]x[1.3955,1.396]` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..46]` for `b6s2t7_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00ba_ev40_0 :
    b6s2t7_00ba_evBoxOk 40 ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev40_1 :
    b6s2t7_00ba_evBoxOk 40 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev40_2 :
    b6s2t7_00ba_evBoxOk 40 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev40_3 :
    b6s2t7_00ba_evBoxOk 40 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev40_4 :
    b6s2t7_00ba_evBoxOk 40 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev40_5 :
    b6s2t7_00ba_evBoxOk 40 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev40_6 :
    b6s2t7_00ba_evBoxOk 40 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      40 48 1 41 1 b6s2t7_00ba_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev40_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00ba_ev42_0 :
    b6s2t7_00ba_evBoxOk 42 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev42_1 :
    b6s2t7_00ba_evBoxOk 42 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev42_2 :
    b6s2t7_00ba_evBoxOk 42 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev42_3 :
    b6s2t7_00ba_evBoxOk 42 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev42_4 :
    b6s2t7_00ba_evBoxOk 42 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      42 48 1 43 1 b6s2t7_00ba_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev42_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00ba_ev44_0 :
    b6s2t7_00ba_evBoxOk 44 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev44_1 :
    b6s2t7_00ba_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev44_2 :
    b6s2t7_00ba_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      44 48 1 45 1 b6s2t7_00ba_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00ba_ev46_0 :
    b6s2t7_00ba_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      46 48 1 47 1 b6s2t7_00ba_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem b6s2t7_00ba_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      20722 20729 55820 55840 40000
      48 1 b6s2t7_00ba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact b6s2t7_00ba_ev0_ok
  | 1 => exact b6s2t7_00ba_ev2_ok
  | 2 => exact b6s2t7_00ba_ev4_ok
  | 3 => exact b6s2t7_00ba_ev6_ok
  | 4 => exact b6s2t7_00ba_ev8_ok
  | 5 => exact b6s2t7_00ba_ev10_ok
  | 6 => exact b6s2t7_00ba_ev12_ok
  | 7 => exact b6s2t7_00ba_ev14_ok
  | 8 => exact b6s2t7_00ba_ev16_ok
  | 9 => exact b6s2t7_00ba_ev18_ok
  | 10 => exact b6s2t7_00ba_ev20_ok
  | 11 => exact b6s2t7_00ba_ev22_ok
  | 12 => exact b6s2t7_00ba_ev24_ok
  | 13 => exact b6s2t7_00ba_ev26_ok
  | 14 => exact b6s2t7_00ba_ev28_ok
  | 15 => exact b6s2t7_00ba_ev30_ok
  | 16 => exact b6s2t7_00ba_ev32_ok
  | 17 => exact b6s2t7_00ba_ev34_ok
  | 18 => exact b6s2t7_00ba_ev36_ok
  | 19 => exact b6s2t7_00ba_ev38_ok
  | 20 => exact b6s2t7_00ba_ev40_ok
  | 21 => exact b6s2t7_00ba_ev42_ok
  | 22 => exact b6s2t7_00ba_ev44_ok
  | 23 => exact b6s2t7_00ba_ev46_ok
  | _ + 24 => simp [b6s2t7_00ba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
