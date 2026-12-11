/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even14

/-!
# Mixed Even (Final) for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..46]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_ev32_0 :
    sms2_00_evBoxOk 32 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_1 :
    sms2_00_evBoxOk 32 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_2 :
    sms2_00_evBoxOk 32 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_3 :
    sms2_00_evBoxOk 32 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_4 :
    sms2_00_evBoxOk 32 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_5 :
    sms2_00_evBoxOk 32 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_6 :
    sms2_00_evBoxOk 32 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_7 :
    sms2_00_evBoxOk 32 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_8 :
    sms2_00_evBoxOk 32 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_9 :
    sms2_00_evBoxOk 32 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_10 :
    sms2_00_evBoxOk 32 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_11 :
    sms2_00_evBoxOk 32 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_12 :
    sms2_00_evBoxOk 32 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_13 :
    sms2_00_evBoxOk 32 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_14 :
    sms2_00_evBoxOk 32 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_15 :
    sms2_00_evBoxOk 32 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_16 :
    sms2_00_evBoxOk 32 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_17 :
    sms2_00_evBoxOk 32 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_18 :
    sms2_00_evBoxOk 32 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_19 :
    sms2_00_evBoxOk 32 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_20 :
    sms2_00_evBoxOk 32 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_21 :
    sms2_00_evBoxOk 32 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_22 :
    sms2_00_evBoxOk 32 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_23 :
    sms2_00_evBoxOk 32 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_24 :
    sms2_00_evBoxOk 32 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_25 :
    sms2_00_evBoxOk 32 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_26 :
    sms2_00_evBoxOk 32 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_27 :
    sms2_00_evBoxOk 32 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_28 :
    sms2_00_evBoxOk 32 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_29 :
    sms2_00_evBoxOk 32 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      32 48 1 33 1 sms2_00_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev32_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms2_00_ev34_0 :
    sms2_00_evBoxOk 34 ⟨70, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_1 :
    sms2_00_evBoxOk 34 ⟨71, 72, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_2 :
    sms2_00_evBoxOk 34 ⟨72, 73, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_3 :
    sms2_00_evBoxOk 34 ⟨73, 74, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_4 :
    sms2_00_evBoxOk 34 ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_5 :
    sms2_00_evBoxOk 34 ⟨75, 76, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_6 :
    sms2_00_evBoxOk 34 ⟨76, 77, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_7 :
    sms2_00_evBoxOk 34 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_8 :
    sms2_00_evBoxOk 34 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_9 :
    sms2_00_evBoxOk 34 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_10 :
    sms2_00_evBoxOk 34 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_11 :
    sms2_00_evBoxOk 34 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_12 :
    sms2_00_evBoxOk 34 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_13 :
    sms2_00_evBoxOk 34 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_14 :
    sms2_00_evBoxOk 34 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_15 :
    sms2_00_evBoxOk 34 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_16 :
    sms2_00_evBoxOk 34 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_17 :
    sms2_00_evBoxOk 34 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_18 :
    sms2_00_evBoxOk 34 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_19 :
    sms2_00_evBoxOk 34 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_20 :
    sms2_00_evBoxOk 34 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_21 :
    sms2_00_evBoxOk 34 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_22 :
    sms2_00_evBoxOk 34 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_23 :
    sms2_00_evBoxOk 34 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_24 :
    sms2_00_evBoxOk 34 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_25 :
    sms2_00_evBoxOk 34 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      34 48 1 35 1 sms2_00_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev34_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms2_00_ev36_0 :
    sms2_00_evBoxOk 36 ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_1 :
    sms2_00_evBoxOk 36 ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_2 :
    sms2_00_evBoxOk 36 ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_3 :
    sms2_00_evBoxOk 36 ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_4 :
    sms2_00_evBoxOk 36 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_5 :
    sms2_00_evBoxOk 36 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_6 :
    sms2_00_evBoxOk 36 ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_7 :
    sms2_00_evBoxOk 36 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_8 :
    sms2_00_evBoxOk 36 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_9 :
    sms2_00_evBoxOk 36 ⟨83, 84, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_10 :
    sms2_00_evBoxOk 36 ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_11 :
    sms2_00_evBoxOk 36 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_12 :
    sms2_00_evBoxOk 36 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_13 :
    sms2_00_evBoxOk 36 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_14 :
    sms2_00_evBoxOk 36 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_15 :
    sms2_00_evBoxOk 36 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_16 :
    sms2_00_evBoxOk 36 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_17 :
    sms2_00_evBoxOk 36 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_18 :
    sms2_00_evBoxOk 36 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_19 :
    sms2_00_evBoxOk 36 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_20 :
    sms2_00_evBoxOk 36 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_21 :
    sms2_00_evBoxOk 36 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      36 48 1 37 1 sms2_00_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev36_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms2_00_ev38_0 :
    sms2_00_evBoxOk 38 ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_1 :
    sms2_00_evBoxOk 38 ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_2 :
    sms2_00_evBoxOk 38 ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_3 :
    sms2_00_evBoxOk 38 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_4 :
    sms2_00_evBoxOk 38 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_5 :
    sms2_00_evBoxOk 38 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_6 :
    sms2_00_evBoxOk 38 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_7 :
    sms2_00_evBoxOk 38 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_8 :
    sms2_00_evBoxOk 38 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_9 :
    sms2_00_evBoxOk 38 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      38 48 1 39 1 sms2_00_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev38_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms2_00_ev40_0 :
    sms2_00_evBoxOk 40 ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_1 :
    sms2_00_evBoxOk 40 ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_2 :
    sms2_00_evBoxOk 40 ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_3 :
    sms2_00_evBoxOk 40 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_4 :
    sms2_00_evBoxOk 40 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_5 :
    sms2_00_evBoxOk 40 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_6 :
    sms2_00_evBoxOk 40 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_7 :
    sms2_00_evBoxOk 40 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev40_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      40 48 1 41 1 sms2_00_ev40_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev40_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms2_00_ev42_0 :
    sms2_00_evBoxOk 42 ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev42_1 :
    sms2_00_evBoxOk 42 ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev42_2 :
    sms2_00_evBoxOk 42 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev42_3 :
    sms2_00_evBoxOk 42 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev42_4 :
    sms2_00_evBoxOk 42 ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev42_5 :
    sms2_00_evBoxOk 42 ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev42_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      42 48 1 43 1 sms2_00_ev42_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev42_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev42_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev42_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev42_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev42_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev42_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms2_00_ev44_0 :
    sms2_00_evBoxOk 44 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev44_1 :
    sms2_00_evBoxOk 44 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev44_2 :
    sms2_00_evBoxOk 44 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      44 48 1 45 1 sms2_00_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev44_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms2_00_ev46_0 :
    sms2_00_evBoxOk 46 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      46 48 1 47 1 sms2_00_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev46_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem sms2_00_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      2058 2060 5478 5483 4000
      48 1 sms2_00_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact sms2_00_ev0_ok
  | 1 => exact sms2_00_ev2_ok
  | 2 => exact sms2_00_ev4_ok
  | 3 => exact sms2_00_ev6_ok
  | 4 => exact sms2_00_ev8_ok
  | 5 => exact sms2_00_ev10_ok
  | 6 => exact sms2_00_ev12_ok
  | 7 => exact sms2_00_ev14_ok
  | 8 => exact sms2_00_ev16_ok
  | 9 => exact sms2_00_ev18_ok
  | 10 => exact sms2_00_ev20_ok
  | 11 => exact sms2_00_ev22_ok
  | 12 => exact sms2_00_ev24_ok
  | 13 => exact sms2_00_ev26_ok
  | 14 => exact sms2_00_ev28_ok
  | 15 => exact sms2_00_ev30_ok
  | 16 => exact sms2_00_ev32_ok
  | 17 => exact sms2_00_ev34_ok
  | 18 => exact sms2_00_ev36_ok
  | 19 => exact sms2_00_ev38_ok
  | 20 => exact sms2_00_ev40_ok
  | 21 => exact sms2_00_ev42_ok
  | 22 => exact sms2_00_ev44_ok
  | 23 => exact sms2_00_ev46_ok
  | _ + 24 => simp [sms2_00_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
