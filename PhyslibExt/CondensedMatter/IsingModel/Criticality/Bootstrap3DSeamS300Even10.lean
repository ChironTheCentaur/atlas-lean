/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 10 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..20]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev20_0 :
    sms3_00_evBoxOk 20 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_1 :
    sms3_00_evBoxOk 20 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_2 :
    sms3_00_evBoxOk 20 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_3 :
    sms3_00_evBoxOk 20 ⟨87, 88, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_4 :
    sms3_00_evBoxOk 20 ⟨88, 89, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_5 :
    sms3_00_evBoxOk 20 ⟨89, 90, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_6 :
    sms3_00_evBoxOk 20 ⟨90, 91, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_7 :
    sms3_00_evBoxOk 20 ⟨91, 92, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_8 :
    sms3_00_evBoxOk 20 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_9 :
    sms3_00_evBoxOk 20 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_10 :
    sms3_00_evBoxOk 20 ⟨94, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_11 :
    sms3_00_evBoxOk 20 ⟨95, 96, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_12 :
    sms3_00_evBoxOk 20 ⟨96, 97, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_13 :
    sms3_00_evBoxOk 20 ⟨97, 98, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_14 :
    sms3_00_evBoxOk 20 ⟨98, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_15 :
    sms3_00_evBoxOk 20 ⟨99, 100, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_16 :
    sms3_00_evBoxOk 20 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_17 :
    sms3_00_evBoxOk 20 ⟨101, 102, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_18 :
    sms3_00_evBoxOk 20 ⟨102, 103, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_19 :
    sms3_00_evBoxOk 20 ⟨103, 104, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_20 :
    sms3_00_evBoxOk 20 ⟨104, 105, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_21 :
    sms3_00_evBoxOk 20 ⟨105, 106, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_22 :
    sms3_00_evBoxOk 20 ⟨106, 107, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_23 :
    sms3_00_evBoxOk 20 ⟨107, 108, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_24 :
    sms3_00_evBoxOk 20 ⟨108, 109, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_25 :
    sms3_00_evBoxOk 20 ⟨109, 110, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_26 :
    sms3_00_evBoxOk 20 ⟨110, 111, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_27 :
    sms3_00_evBoxOk 20 ⟨111, 112, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_28 :
    sms3_00_evBoxOk 20 ⟨112, 113, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_29 :
    sms3_00_evBoxOk 20 ⟨113, 114, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_30 :
    sms3_00_evBoxOk 20 ⟨114, 115, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_31 :
    sms3_00_evBoxOk 20 ⟨115, 116, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_32 :
    sms3_00_evBoxOk 20 ⟨116, 117, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_33 :
    sms3_00_evBoxOk 20 ⟨117, 118, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_34 :
    sms3_00_evBoxOk 20 ⟨118, 119, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_35 :
    sms3_00_evBoxOk 20 ⟨119, 120, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_36 :
    sms3_00_evBoxOk 20 ⟨120, 121, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_37 :
    sms3_00_evBoxOk 20 ⟨121, 122, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_38 :
    sms3_00_evBoxOk 20 ⟨61, 62, 2, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_39 :
    sms3_00_evBoxOk 20 ⟨62, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_40 :
    sms3_00_evBoxOk 20 ⟨63, 64, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_41 :
    sms3_00_evBoxOk 20 ⟨64, 65, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_42 :
    sms3_00_evBoxOk 20 ⟨65, 66, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_43 :
    sms3_00_evBoxOk 20 ⟨66, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_44 :
    sms3_00_evBoxOk 20 ⟨67, 68, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_45 :
    sms3_00_evBoxOk 20 ⟨68, 69, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_46 :
    sms3_00_evBoxOk 20 ⟨69, 70, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_47 :
    sms3_00_evBoxOk 20 ⟨70, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_48 :
    sms3_00_evBoxOk 20 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_49 :
    sms3_00_evBoxOk 20 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_50 :
    sms3_00_evBoxOk 20 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_51 :
    sms3_00_evBoxOk 20 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_52 :
    sms3_00_evBoxOk 20 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_53 :
    sms3_00_evBoxOk 20 ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_54 :
    sms3_00_evBoxOk 20 ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_55 :
    sms3_00_evBoxOk 20 ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_56 :
    sms3_00_evBoxOk 20 ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_57 :
    sms3_00_evBoxOk 20 ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_58 :
    sms3_00_evBoxOk 20 ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_59 :
    sms3_00_evBoxOk 20 ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_60 :
    sms3_00_evBoxOk 20 ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_61 :
    sms3_00_evBoxOk 20 ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_62 :
    sms3_00_evBoxOk 20 ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_63 :
    sms3_00_evBoxOk 20 ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_64 :
    sms3_00_evBoxOk 20 ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_65 :
    sms3_00_evBoxOk 20 ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_66 :
    sms3_00_evBoxOk 20 ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_67 :
    sms3_00_evBoxOk 20 ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_68 :
    sms3_00_evBoxOk 20 ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev20_69 :
    sms3_00_evBoxOk 20 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem sms3_00_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      20 48 1 21 1 sms3_00_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev20_69 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
