/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 14 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..30]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev28_0 :
    sms3_00_evBoxOk 28 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_1 :
    sms3_00_evBoxOk 28 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_2 :
    sms3_00_evBoxOk 28 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_3 :
    sms3_00_evBoxOk 28 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_4 :
    sms3_00_evBoxOk 28 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_5 :
    sms3_00_evBoxOk 28 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_6 :
    sms3_00_evBoxOk 28 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_7 :
    sms3_00_evBoxOk 28 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_8 :
    sms3_00_evBoxOk 28 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_9 :
    sms3_00_evBoxOk 28 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_10 :
    sms3_00_evBoxOk 28 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_11 :
    sms3_00_evBoxOk 28 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_12 :
    sms3_00_evBoxOk 28 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_13 :
    sms3_00_evBoxOk 28 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_14 :
    sms3_00_evBoxOk 28 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_15 :
    sms3_00_evBoxOk 28 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_16 :
    sms3_00_evBoxOk 28 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_17 :
    sms3_00_evBoxOk 28 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_18 :
    sms3_00_evBoxOk 28 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_19 :
    sms3_00_evBoxOk 28 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_20 :
    sms3_00_evBoxOk 28 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_21 :
    sms3_00_evBoxOk 28 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_22 :
    sms3_00_evBoxOk 28 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_23 :
    sms3_00_evBoxOk 28 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_24 :
    sms3_00_evBoxOk 28 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_25 :
    sms3_00_evBoxOk 28 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_26 :
    sms3_00_evBoxOk 28 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_27 :
    sms3_00_evBoxOk 28 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_28 :
    sms3_00_evBoxOk 28 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_29 :
    sms3_00_evBoxOk 28 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_30 :
    sms3_00_evBoxOk 28 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_31 :
    sms3_00_evBoxOk 28 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_32 :
    sms3_00_evBoxOk 28 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_33 :
    sms3_00_evBoxOk 28 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_34 :
    sms3_00_evBoxOk 28 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_35 :
    sms3_00_evBoxOk 28 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_36 :
    sms3_00_evBoxOk 28 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev28_37 :
    sms3_00_evBoxOk 28 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem sms3_00_ev28_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      28 48 1 29 1 sms3_00_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev28_37 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem sms3_00_ev30_0 :
    sms3_00_evBoxOk 30 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_1 :
    sms3_00_evBoxOk 30 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_2 :
    sms3_00_evBoxOk 30 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_3 :
    sms3_00_evBoxOk 30 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_4 :
    sms3_00_evBoxOk 30 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_5 :
    sms3_00_evBoxOk 30 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_6 :
    sms3_00_evBoxOk 30 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_7 :
    sms3_00_evBoxOk 30 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_8 :
    sms3_00_evBoxOk 30 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_9 :
    sms3_00_evBoxOk 30 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_10 :
    sms3_00_evBoxOk 30 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_11 :
    sms3_00_evBoxOk 30 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_12 :
    sms3_00_evBoxOk 30 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_13 :
    sms3_00_evBoxOk 30 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_14 :
    sms3_00_evBoxOk 30 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_15 :
    sms3_00_evBoxOk 30 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_16 :
    sms3_00_evBoxOk 30 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_17 :
    sms3_00_evBoxOk 30 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_18 :
    sms3_00_evBoxOk 30 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_19 :
    sms3_00_evBoxOk 30 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_20 :
    sms3_00_evBoxOk 30 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_21 :
    sms3_00_evBoxOk 30 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_22 :
    sms3_00_evBoxOk 30 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_23 :
    sms3_00_evBoxOk 30 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_24 :
    sms3_00_evBoxOk 30 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_25 :
    sms3_00_evBoxOk 30 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_26 :
    sms3_00_evBoxOk 30 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_27 :
    sms3_00_evBoxOk 30 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_28 :
    sms3_00_evBoxOk 30 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_29 :
    sms3_00_evBoxOk 30 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_30 :
    sms3_00_evBoxOk 30 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_31 :
    sms3_00_evBoxOk 30 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_32 :
    sms3_00_evBoxOk 30 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev30_33 :
    sms3_00_evBoxOk 30 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem sms3_00_ev30_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      30 48 1 31 1 sms3_00_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev30_33 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
