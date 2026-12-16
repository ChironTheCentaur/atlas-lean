/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Even Chunk 6 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_ev12_0 :
    b6rsm_02abb_evBoxOk 12 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_1 :
    b6rsm_02abb_evBoxOk 12 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_2 :
    b6rsm_02abb_evBoxOk 12 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_3 :
    b6rsm_02abb_evBoxOk 12 ⟨211, 212, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_4 :
    b6rsm_02abb_evBoxOk 12 ⟨212, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_5 :
    b6rsm_02abb_evBoxOk 12 ⟨213, 214, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_6 :
    b6rsm_02abb_evBoxOk 12 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_7 :
    b6rsm_02abb_evBoxOk 12 ⟨108, 109, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_8 :
    b6rsm_02abb_evBoxOk 12 ⟨109, 110, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_9 :
    b6rsm_02abb_evBoxOk 12 ⟨110, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_10 :
    b6rsm_02abb_evBoxOk 12 ⟨111, 112, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_11 :
    b6rsm_02abb_evBoxOk 12 ⟨112, 113, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_12 :
    b6rsm_02abb_evBoxOk 12 ⟨113, 114, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_13 :
    b6rsm_02abb_evBoxOk 12 ⟨114, 115, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_14 :
    b6rsm_02abb_evBoxOk 12 ⟨115, 116, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_15 :
    b6rsm_02abb_evBoxOk 12 ⟨116, 117, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_16 :
    b6rsm_02abb_evBoxOk 12 ⟨117, 118, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_17 :
    b6rsm_02abb_evBoxOk 12 ⟨118, 119, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_18 :
    b6rsm_02abb_evBoxOk 12 ⟨119, 120, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_19 :
    b6rsm_02abb_evBoxOk 12 ⟨120, 121, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_20 :
    b6rsm_02abb_evBoxOk 12 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_21 :
    b6rsm_02abb_evBoxOk 12 ⟨61, 62, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_22 :
    b6rsm_02abb_evBoxOk 12 ⟨62, 63, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_23 :
    b6rsm_02abb_evBoxOk 12 ⟨63, 64, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_24 :
    b6rsm_02abb_evBoxOk 12 ⟨64, 65, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_25 :
    b6rsm_02abb_evBoxOk 12 ⟨65, 66, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_26 :
    b6rsm_02abb_evBoxOk 12 ⟨66, 67, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_27 :
    b6rsm_02abb_evBoxOk 12 ⟨67, 68, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_28 :
    b6rsm_02abb_evBoxOk 12 ⟨68, 69, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_29 :
    b6rsm_02abb_evBoxOk 12 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_30 :
    b6rsm_02abb_evBoxOk 12 ⟨70, 71, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_31 :
    b6rsm_02abb_evBoxOk 12 ⟨71, 72, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_32 :
    b6rsm_02abb_evBoxOk 12 ⟨72, 73, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_33 :
    b6rsm_02abb_evBoxOk 12 ⟨73, 74, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_34 :
    b6rsm_02abb_evBoxOk 12 ⟨74, 75, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_35 :
    b6rsm_02abb_evBoxOk 12 ⟨75, 76, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_36 :
    b6rsm_02abb_evBoxOk 12 ⟨76, 77, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_37 :
    b6rsm_02abb_evBoxOk 12 ⟨77, 78, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_38 :
    b6rsm_02abb_evBoxOk 12 ⟨78, 79, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_39 :
    b6rsm_02abb_evBoxOk 12 ⟨79, 80, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_40 :
    b6rsm_02abb_evBoxOk 12 ⟨80, 81, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_41 :
    b6rsm_02abb_evBoxOk 12 ⟨81, 82, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_42 :
    b6rsm_02abb_evBoxOk 12 ⟨82, 83, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_43 :
    b6rsm_02abb_evBoxOk 12 ⟨83, 84, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_44 :
    b6rsm_02abb_evBoxOk 12 ⟨84, 85, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_45 :
    b6rsm_02abb_evBoxOk 12 ⟨85, 86, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_46 :
    b6rsm_02abb_evBoxOk 12 ⟨86, 87, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_47 :
    b6rsm_02abb_evBoxOk 12 ⟨87, 88, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_48 :
    b6rsm_02abb_evBoxOk 12 ⟨88, 89, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_49 :
    b6rsm_02abb_evBoxOk 12 ⟨89, 90, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_50 :
    b6rsm_02abb_evBoxOk 12 ⟨90, 91, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_51 :
    b6rsm_02abb_evBoxOk 12 ⟨91, 92, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_52 :
    b6rsm_02abb_evBoxOk 12 ⟨92, 93, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_53 :
    b6rsm_02abb_evBoxOk 12 ⟨93, 94, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_54 :
    b6rsm_02abb_evBoxOk 12 ⟨94, 95, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_55 :
    b6rsm_02abb_evBoxOk 12 ⟨95, 96, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_56 :
    b6rsm_02abb_evBoxOk 12 ⟨96, 97, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_57 :
    b6rsm_02abb_evBoxOk 12 ⟨97, 98, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_58 :
    b6rsm_02abb_evBoxOk 12 ⟨49, 50, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_59 :
    b6rsm_02abb_evBoxOk 12 ⟨50, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_60 :
    b6rsm_02abb_evBoxOk 12 ⟨51, 52, 2, 12, 5, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_61 :
    b6rsm_02abb_evBoxOk 12 ⟨52, 53, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_62 :
    b6rsm_02abb_evBoxOk 12 ⟨53, 54, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_63 :
    b6rsm_02abb_evBoxOk 12 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_64 :
    b6rsm_02abb_evBoxOk 12 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_65 :
    b6rsm_02abb_evBoxOk 12 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_66 :
    b6rsm_02abb_evBoxOk 12 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_67 :
    b6rsm_02abb_evBoxOk 12 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_68 :
    b6rsm_02abb_evBoxOk 12 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_69 :
    b6rsm_02abb_evBoxOk 12 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_70 :
    b6rsm_02abb_evBoxOk 12 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_71 :
    b6rsm_02abb_evBoxOk 12 ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_72 :
    b6rsm_02abb_evBoxOk 12 ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_73 :
    b6rsm_02abb_evBoxOk 12 ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_74 :
    b6rsm_02abb_evBoxOk 12 ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_75 :
    b6rsm_02abb_evBoxOk 12 ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_76 :
    b6rsm_02abb_evBoxOk 12 ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_77 :
    b6rsm_02abb_evBoxOk 12 ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_78 :
    b6rsm_02abb_evBoxOk 12 ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_79 :
    b6rsm_02abb_evBoxOk 12 ⟨35, 36, 1, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_80 :
    b6rsm_02abb_evBoxOk 12 ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_81 :
    b6rsm_02abb_evBoxOk 12 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_82 :
    b6rsm_02abb_evBoxOk 12 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_83 :
    b6rsm_02abb_evBoxOk 12 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_84 :
    b6rsm_02abb_evBoxOk 12 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_85 :
    b6rsm_02abb_evBoxOk 12 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_86 :
    b6rsm_02abb_evBoxOk 12 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_87 :
    b6rsm_02abb_evBoxOk 12 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_88 :
    b6rsm_02abb_evBoxOk 12 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_89 :
    b6rsm_02abb_evBoxOk 12 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_90 :
    b6rsm_02abb_evBoxOk 12 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_91 :
    b6rsm_02abb_evBoxOk 12 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev12_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      12 48 1
      51 2 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      12 48 1
      13 1 (b6rsm_02abb_ev12_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_59 <|
  hr
private theorem b6rsm_02abb_ev12_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      12 48 1
      51 2 b6rsm_02abb_ev12_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev12_91 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6rsm_02abb_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      12 48 1
      13 1 b6rsm_02abb_ev12_boxes = true :=
  b6rsm_02abb_ev12_ok_s0 <|
  b6rsm_02abb_ev12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
