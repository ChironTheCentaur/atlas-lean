/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Even Chunk 15 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..38]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_ev32_0 :
    m7bbsl_00a_evBoxOk 32 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_1 :
    m7bbsl_00a_evBoxOk 32 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_2 :
    m7bbsl_00a_evBoxOk 32 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_3 :
    m7bbsl_00a_evBoxOk 32 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_4 :
    m7bbsl_00a_evBoxOk 32 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_5 :
    m7bbsl_00a_evBoxOk 32 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_6 :
    m7bbsl_00a_evBoxOk 32 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_7 :
    m7bbsl_00a_evBoxOk 32 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_8 :
    m7bbsl_00a_evBoxOk 32 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_9 :
    m7bbsl_00a_evBoxOk 32 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_10 :
    m7bbsl_00a_evBoxOk 32 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_11 :
    m7bbsl_00a_evBoxOk 32 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_12 :
    m7bbsl_00a_evBoxOk 32 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_13 :
    m7bbsl_00a_evBoxOk 32 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_14 :
    m7bbsl_00a_evBoxOk 32 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_15 :
    m7bbsl_00a_evBoxOk 32 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_16 :
    m7bbsl_00a_evBoxOk 32 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_17 :
    m7bbsl_00a_evBoxOk 32 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_18 :
    m7bbsl_00a_evBoxOk 32 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_19 :
    m7bbsl_00a_evBoxOk 32 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_20 :
    m7bbsl_00a_evBoxOk 32 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_21 :
    m7bbsl_00a_evBoxOk 32 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_22 :
    m7bbsl_00a_evBoxOk 32 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_23 :
    m7bbsl_00a_evBoxOk 32 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_24 :
    m7bbsl_00a_evBoxOk 32 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_25 :
    m7bbsl_00a_evBoxOk 32 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_26 :
    m7bbsl_00a_evBoxOk 32 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_27 :
    m7bbsl_00a_evBoxOk 32 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_28 :
    m7bbsl_00a_evBoxOk 32 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev32_29 :
    m7bbsl_00a_evBoxOk 32 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_ev32_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      32 48 1 33 1 m7bbsl_00a_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev32_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_ev34_0 :
    m7bbsl_00a_evBoxOk 34 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_1 :
    m7bbsl_00a_evBoxOk 34 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_2 :
    m7bbsl_00a_evBoxOk 34 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_3 :
    m7bbsl_00a_evBoxOk 34 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_4 :
    m7bbsl_00a_evBoxOk 34 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_5 :
    m7bbsl_00a_evBoxOk 34 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_6 :
    m7bbsl_00a_evBoxOk 34 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_7 :
    m7bbsl_00a_evBoxOk 34 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_8 :
    m7bbsl_00a_evBoxOk 34 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_9 :
    m7bbsl_00a_evBoxOk 34 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_10 :
    m7bbsl_00a_evBoxOk 34 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_11 :
    m7bbsl_00a_evBoxOk 34 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_12 :
    m7bbsl_00a_evBoxOk 34 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_13 :
    m7bbsl_00a_evBoxOk 34 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_14 :
    m7bbsl_00a_evBoxOk 34 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_15 :
    m7bbsl_00a_evBoxOk 34 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_16 :
    m7bbsl_00a_evBoxOk 34 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_17 :
    m7bbsl_00a_evBoxOk 34 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_18 :
    m7bbsl_00a_evBoxOk 34 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_19 :
    m7bbsl_00a_evBoxOk 34 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_20 :
    m7bbsl_00a_evBoxOk 34 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_21 :
    m7bbsl_00a_evBoxOk 34 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_22 :
    m7bbsl_00a_evBoxOk 34 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_23 :
    m7bbsl_00a_evBoxOk 34 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_24 :
    m7bbsl_00a_evBoxOk 34 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev34_25 :
    m7bbsl_00a_evBoxOk 34 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_ev34_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      34 48 1 35 1 m7bbsl_00a_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev34_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_ev36_0 :
    m7bbsl_00a_evBoxOk 36 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_1 :
    m7bbsl_00a_evBoxOk 36 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_2 :
    m7bbsl_00a_evBoxOk 36 ⟨76, 77, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_3 :
    m7bbsl_00a_evBoxOk 36 ⟨77, 78, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_4 :
    m7bbsl_00a_evBoxOk 36 ⟨78, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_5 :
    m7bbsl_00a_evBoxOk 36 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_6 :
    m7bbsl_00a_evBoxOk 36 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_7 :
    m7bbsl_00a_evBoxOk 36 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_8 :
    m7bbsl_00a_evBoxOk 36 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_9 :
    m7bbsl_00a_evBoxOk 36 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_10 :
    m7bbsl_00a_evBoxOk 36 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_11 :
    m7bbsl_00a_evBoxOk 36 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_12 :
    m7bbsl_00a_evBoxOk 36 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_13 :
    m7bbsl_00a_evBoxOk 36 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_14 :
    m7bbsl_00a_evBoxOk 36 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_15 :
    m7bbsl_00a_evBoxOk 36 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_16 :
    m7bbsl_00a_evBoxOk 36 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_17 :
    m7bbsl_00a_evBoxOk 36 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_18 :
    m7bbsl_00a_evBoxOk 36 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_19 :
    m7bbsl_00a_evBoxOk 36 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_20 :
    m7bbsl_00a_evBoxOk 36 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev36_21 :
    m7bbsl_00a_evBoxOk 36 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_ev36_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      36 48 1 37 1 m7bbsl_00a_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev36_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_ev38_0 :
    m7bbsl_00a_evBoxOk 38 ⟨78, 79, 2, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_1 :
    m7bbsl_00a_evBoxOk 38 ⟨79, 80, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_2 :
    m7bbsl_00a_evBoxOk 38 ⟨80, 81, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_3 :
    m7bbsl_00a_evBoxOk 38 ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_4 :
    m7bbsl_00a_evBoxOk 38 ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_5 :
    m7bbsl_00a_evBoxOk 38 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_6 :
    m7bbsl_00a_evBoxOk 38 ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_7 :
    m7bbsl_00a_evBoxOk 38 ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_8 :
    m7bbsl_00a_evBoxOk 38 ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_9 :
    m7bbsl_00a_evBoxOk 38 ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev38_10 :
    m7bbsl_00a_evBoxOk 38 ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_ev38_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      38 48 1 39 1 m7bbsl_00a_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev38_10 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
