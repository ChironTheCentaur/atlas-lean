/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Even Chunk 13 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..26]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_ev26_0 :
    sms1_00_evBoxOk 26 ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_1 :
    sms1_00_evBoxOk 26 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_2 :
    sms1_00_evBoxOk 26 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_3 :
    sms1_00_evBoxOk 26 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_4 :
    sms1_00_evBoxOk 26 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_5 :
    sms1_00_evBoxOk 26 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_6 :
    sms1_00_evBoxOk 26 ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_7 :
    sms1_00_evBoxOk 26 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_8 :
    sms1_00_evBoxOk 26 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_9 :
    sms1_00_evBoxOk 26 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_10 :
    sms1_00_evBoxOk 26 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_11 :
    sms1_00_evBoxOk 26 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_12 :
    sms1_00_evBoxOk 26 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_13 :
    sms1_00_evBoxOk 26 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_14 :
    sms1_00_evBoxOk 26 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_15 :
    sms1_00_evBoxOk 26 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_16 :
    sms1_00_evBoxOk 26 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_17 :
    sms1_00_evBoxOk 26 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_18 :
    sms1_00_evBoxOk 26 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_19 :
    sms1_00_evBoxOk 26 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_20 :
    sms1_00_evBoxOk 26 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_21 :
    sms1_00_evBoxOk 26 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_22 :
    sms1_00_evBoxOk 26 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_23 :
    sms1_00_evBoxOk 26 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_24 :
    sms1_00_evBoxOk 26 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_25 :
    sms1_00_evBoxOk 26 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_26 :
    sms1_00_evBoxOk 26 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_27 :
    sms1_00_evBoxOk 26 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_28 :
    sms1_00_evBoxOk 26 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_29 :
    sms1_00_evBoxOk 26 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_30 :
    sms1_00_evBoxOk 26 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_31 :
    sms1_00_evBoxOk 26 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_32 :
    sms1_00_evBoxOk 26 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_33 :
    sms1_00_evBoxOk 26 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_34 :
    sms1_00_evBoxOk 26 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_35 :
    sms1_00_evBoxOk 26 ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_36 :
    sms1_00_evBoxOk 26 ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_37 :
    sms1_00_evBoxOk 26 ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_38 :
    sms1_00_evBoxOk 26 ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_39 :
    sms1_00_evBoxOk 26 ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_40 :
    sms1_00_evBoxOk 26 ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev26_41 :
    sms1_00_evBoxOk 26 ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem sms1_00_ev26_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      26 48 1 27 1 sms1_00_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev26_41 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
