/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Even15

/-!
# Mixed Even (Final) for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..46]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev40_0 :
    sms3_00_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_1 :
    sms3_00_evBoxOk 40 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_2 :
    sms3_00_evBoxOk 40 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_3 :
    sms3_00_evBoxOk 40 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_4 :
    sms3_00_evBoxOk 40 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_5 :
    sms3_00_evBoxOk 40 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_6 :
    sms3_00_evBoxOk 40 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_7 :
    sms3_00_evBoxOk 40 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      40 48 1 41 1 sms3_00_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms3_00_ev42_0 :
    sms3_00_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev42_1 :
    sms3_00_evBoxOk 42 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev42_2 :
    sms3_00_evBoxOk 42 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev42_3 :
    sms3_00_evBoxOk 42 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev42_4 :
    sms3_00_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev42_5 :
    sms3_00_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      42 48 1 43 1 sms3_00_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms3_00_ev44_0 :
    sms3_00_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev44_1 :
    sms3_00_evBoxOk 44 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev44_2 :
    sms3_00_evBoxOk 44 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      44 48 1 45 1 sms3_00_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms3_00_ev46_0 :
    sms3_00_evBoxOk 46 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      46 48 1 47 1 sms3_00_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem sms3_00_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      8240 8248 21835 21860 16000
      48 1 sms3_00_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact sms3_00_ev0_ok
  | 1 => exact sms3_00_ev2_ok
  | 2 => exact sms3_00_ev4_ok
  | 3 => exact sms3_00_ev6_ok
  | 4 => exact sms3_00_ev8_ok
  | 5 => exact sms3_00_ev10_ok
  | 6 => exact sms3_00_ev12_ok
  | 7 => exact sms3_00_ev14_ok
  | 8 => exact sms3_00_ev16_ok
  | 9 => exact sms3_00_ev18_ok
  | 10 => exact sms3_00_ev20_ok
  | 11 => exact sms3_00_ev22_ok
  | 12 => exact sms3_00_ev24_ok
  | 13 => exact sms3_00_ev26_ok
  | 14 => exact sms3_00_ev28_ok
  | 15 => exact sms3_00_ev30_ok
  | 16 => exact sms3_00_ev32_ok
  | 17 => exact sms3_00_ev34_ok
  | 18 => exact sms3_00_ev36_ok
  | 19 => exact sms3_00_ev38_ok
  | 20 => exact sms3_00_ev40_ok
  | 21 => exact sms3_00_ev42_ok
  | 22 => exact sms3_00_ev44_ok
  | 23 => exact sms3_00_ev46_ok
  | _ + 24 => simp [sms3_00_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
