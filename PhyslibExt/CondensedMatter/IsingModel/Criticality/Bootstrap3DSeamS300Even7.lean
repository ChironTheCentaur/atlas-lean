/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 7 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev14_0 :
    sms3_00_evBoxOk 14 ⟨120, 121, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_1 :
    sms3_00_evBoxOk 14 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_2 :
    sms3_00_evBoxOk 14 ⟨122, 123, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_3 :
    sms3_00_evBoxOk 14 ⟨123, 124, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_4 :
    sms3_00_evBoxOk 14 ⟨124, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_5 :
    sms3_00_evBoxOk 14 ⟨125, 126, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_6 :
    sms3_00_evBoxOk 14 ⟨126, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_7 :
    sms3_00_evBoxOk 14 ⟨127, 128, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_8 :
    sms3_00_evBoxOk 14 ⟨128, 129, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_9 :
    sms3_00_evBoxOk 14 ⟨129, 130, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_10 :
    sms3_00_evBoxOk 14 ⟨65, 66, 4, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_11 :
    sms3_00_evBoxOk 14 ⟨66, 67, 4, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_12 :
    sms3_00_evBoxOk 14 ⟨67, 68, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_13 :
    sms3_00_evBoxOk 14 ⟨68, 69, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_14 :
    sms3_00_evBoxOk 14 ⟨69, 70, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_15 :
    sms3_00_evBoxOk 14 ⟨70, 71, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_16 :
    sms3_00_evBoxOk 14 ⟨71, 72, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_17 :
    sms3_00_evBoxOk 14 ⟨72, 73, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_18 :
    sms3_00_evBoxOk 14 ⟨73, 74, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_19 :
    sms3_00_evBoxOk 14 ⟨74, 75, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_20 :
    sms3_00_evBoxOk 14 ⟨75, 76, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_21 :
    sms3_00_evBoxOk 14 ⟨76, 77, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_22 :
    sms3_00_evBoxOk 14 ⟨77, 78, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_23 :
    sms3_00_evBoxOk 14 ⟨78, 79, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_24 :
    sms3_00_evBoxOk 14 ⟨79, 80, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_25 :
    sms3_00_evBoxOk 14 ⟨80, 81, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_26 :
    sms3_00_evBoxOk 14 ⟨81, 82, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_27 :
    sms3_00_evBoxOk 14 ⟨82, 83, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_28 :
    sms3_00_evBoxOk 14 ⟨83, 84, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_29 :
    sms3_00_evBoxOk 14 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_30 :
    sms3_00_evBoxOk 14 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_31 :
    sms3_00_evBoxOk 14 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_32 :
    sms3_00_evBoxOk 14 ⟨87, 88, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_33 :
    sms3_00_evBoxOk 14 ⟨88, 89, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_34 :
    sms3_00_evBoxOk 14 ⟨89, 90, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_35 :
    sms3_00_evBoxOk 14 ⟨90, 91, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_36 :
    sms3_00_evBoxOk 14 ⟨91, 92, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_37 :
    sms3_00_evBoxOk 14 ⟨92, 93, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_38 :
    sms3_00_evBoxOk 14 ⟨93, 94, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_39 :
    sms3_00_evBoxOk 14 ⟨94, 95, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_40 :
    sms3_00_evBoxOk 14 ⟨95, 96, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_41 :
    sms3_00_evBoxOk 14 ⟨96, 97, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_42 :
    sms3_00_evBoxOk 14 ⟨97, 98, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_43 :
    sms3_00_evBoxOk 14 ⟨98, 99, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_44 :
    sms3_00_evBoxOk 14 ⟨99, 100, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_45 :
    sms3_00_evBoxOk 14 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_46 :
    sms3_00_evBoxOk 14 ⟨101, 102, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_47 :
    sms3_00_evBoxOk 14 ⟨102, 103, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_48 :
    sms3_00_evBoxOk 14 ⟨103, 104, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_49 :
    sms3_00_evBoxOk 14 ⟨104, 105, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_50 :
    sms3_00_evBoxOk 14 ⟨105, 106, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_51 :
    sms3_00_evBoxOk 14 ⟨106, 107, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_52 :
    sms3_00_evBoxOk 14 ⟨107, 108, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_53 :
    sms3_00_evBoxOk 14 ⟨108, 109, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_54 :
    sms3_00_evBoxOk 14 ⟨109, 110, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_55 :
    sms3_00_evBoxOk 14 ⟨110, 111, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_56 :
    sms3_00_evBoxOk 14 ⟨111, 112, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_57 :
    sms3_00_evBoxOk 14 ⟨112, 113, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_58 :
    sms3_00_evBoxOk 14 ⟨113, 114, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_59 :
    sms3_00_evBoxOk 14 ⟨57, 58, 2, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_60 :
    sms3_00_evBoxOk 14 ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_61 :
    sms3_00_evBoxOk 14 ⟨59, 60, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_62 :
    sms3_00_evBoxOk 14 ⟨60, 61, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_63 :
    sms3_00_evBoxOk 14 ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_64 :
    sms3_00_evBoxOk 14 ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_65 :
    sms3_00_evBoxOk 14 ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_66 :
    sms3_00_evBoxOk 14 ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_67 :
    sms3_00_evBoxOk 14 ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_68 :
    sms3_00_evBoxOk 14 ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_69 :
    sms3_00_evBoxOk 14 ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_70 :
    sms3_00_evBoxOk 14 ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_71 :
    sms3_00_evBoxOk 14 ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_72 :
    sms3_00_evBoxOk 14 ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_73 :
    sms3_00_evBoxOk 14 ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_74 :
    sms3_00_evBoxOk 14 ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_75 :
    sms3_00_evBoxOk 14 ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_76 :
    sms3_00_evBoxOk 14 ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_77 :
    sms3_00_evBoxOk 14 ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_78 :
    sms3_00_evBoxOk 14 ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_79 :
    sms3_00_evBoxOk 14 ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_80 :
    sms3_00_evBoxOk 14 ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_81 :
    sms3_00_evBoxOk 14 ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_82 :
    sms3_00_evBoxOk 14 ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_83 :
    sms3_00_evBoxOk 14 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_84 :
    sms3_00_evBoxOk 14 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_85 :
    sms3_00_evBoxOk 14 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_86 :
    sms3_00_evBoxOk 14 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_87 :
    sms3_00_evBoxOk 14 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev14_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      14 48 1
      58 2 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      14 48 1
      15 1 (sms3_00_ev14_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_59 <|
  hr
private theorem sms3_00_ev14_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      14 48 1
      58 2 sms3_00_ev14_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev14_87 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms3_00_ev14_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      14 48 1
      15 1 sms3_00_ev14_boxes = true :=
  sms3_00_ev14_ok_s0 <|
  sms3_00_ev14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
