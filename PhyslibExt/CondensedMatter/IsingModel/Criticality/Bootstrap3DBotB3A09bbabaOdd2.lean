/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabaCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.51735]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3a_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbaba_od2_0 :
    b3a_09bbaba_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_1 :
    b3a_09bbaba_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_2 :
    b3a_09bbaba_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_3 :
    b3a_09bbaba_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_4 :
    b3a_09bbaba_odBoxOk 2
      ⟨103, 104, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_5 :
    b3a_09bbaba_odBoxOk 2
      ⟨208, 209, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_6 :
    b3a_09bbaba_odBoxOk 2
      ⟨209, 210, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_7 :
    b3a_09bbaba_odBoxOk 2
      ⟨210, 211, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_8 :
    b3a_09bbaba_odBoxOk 2
      ⟨211, 212, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_9 :
    b3a_09bbaba_odBoxOk 2
      ⟨106, 107, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_10 :
    b3a_09bbaba_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_11 :
    b3a_09bbaba_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_12 :
    b3a_09bbaba_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_13 :
    b3a_09bbaba_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_14 :
    b3a_09bbaba_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_15 :
    b3a_09bbaba_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_16 :
    b3a_09bbaba_odBoxOk 2
      ⟨114, 115, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_17 :
    b3a_09bbaba_odBoxOk 2
      ⟨115, 116, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_18 :
    b3a_09bbaba_odBoxOk 2
      ⟨58, 59, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_19 :
    b3a_09bbaba_odBoxOk 2
      ⟨59, 60, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_20 :
    b3a_09bbaba_odBoxOk 2
      ⟨60, 61, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_21 :
    b3a_09bbaba_odBoxOk 2
      ⟨61, 62, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_22 :
    b3a_09bbaba_odBoxOk 2
      ⟨62, 63, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_23 :
    b3a_09bbaba_odBoxOk 2
      ⟨63, 64, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_24 :
    b3a_09bbaba_odBoxOk 2
      ⟨64, 65, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_25 :
    b3a_09bbaba_odBoxOk 2
      ⟨65, 66, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_26 :
    b3a_09bbaba_odBoxOk 2
      ⟨66, 67, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_27 :
    b3a_09bbaba_odBoxOk 2
      ⟨67, 68, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_28 :
    b3a_09bbaba_odBoxOk 2
      ⟨68, 69, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_29 :
    b3a_09bbaba_odBoxOk 2
      ⟨69, 70, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_30 :
    b3a_09bbaba_odBoxOk 2
      ⟨70, 71, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_31 :
    b3a_09bbaba_odBoxOk 2
      ⟨71, 72, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_32 :
    b3a_09bbaba_odBoxOk 2
      ⟨72, 73, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_33 :
    b3a_09bbaba_odBoxOk 2
      ⟨73, 74, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_34 :
    b3a_09bbaba_odBoxOk 2
      ⟨74, 75, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_35 :
    b3a_09bbaba_odBoxOk 2
      ⟨75, 76, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_36 :
    b3a_09bbaba_odBoxOk 2
      ⟨76, 77, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_37 :
    b3a_09bbaba_odBoxOk 2
      ⟨77, 78, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_38 :
    b3a_09bbaba_odBoxOk 2
      ⟨78, 79, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_39 :
    b3a_09bbaba_odBoxOk 2
      ⟨79, 80, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_40 :
    b3a_09bbaba_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_41 :
    b3a_09bbaba_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_42 :
    b3a_09bbaba_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_43 :
    b3a_09bbaba_odBoxOk 2
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_44 :
    b3a_09bbaba_odBoxOk 2
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_45 :
    b3a_09bbaba_odBoxOk 2
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_46 :
    b3a_09bbaba_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_47 :
    b3a_09bbaba_odBoxOk 2
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_48 :
    b3a_09bbaba_odBoxOk 2
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_49 :
    b3a_09bbaba_odBoxOk 2
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_50 :
    b3a_09bbaba_odBoxOk 2
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_51 :
    b3a_09bbaba_odBoxOk 2
      ⟨171, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_52 :
    b3a_09bbaba_odBoxOk 2
      ⟨173, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_53 :
    b3a_09bbaba_odBoxOk 2
      ⟨175, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_54 :
    b3a_09bbaba_odBoxOk 2
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_55 :
    b3a_09bbaba_odBoxOk 2
      ⟨179, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_56 :
    b3a_09bbaba_odBoxOk 2
      ⟨181, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_57 :
    b3a_09bbaba_odBoxOk 2
      ⟨183, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_58 :
    b3a_09bbaba_odBoxOk 2
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_59 :
    b3a_09bbaba_odBoxOk 2
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_60 :
    b3a_09bbaba_odBoxOk 2
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_61 :
    b3a_09bbaba_odBoxOk 2
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_62 :
    b3a_09bbaba_odBoxOk 2
      ⟨203, 207, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_63 :
    b3a_09bbaba_odBoxOk 2
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_64 :
    b3a_09bbaba_odBoxOk 2
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_65 :
    b3a_09bbaba_odBoxOk 2
      ⟨215, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_66 :
    b3a_09bbaba_odBoxOk 2
      ⟨223, 231, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_67 :
    b3a_09bbaba_odBoxOk 2
      ⟨231, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_68 :
    b3a_09bbaba_odBoxOk 2
      ⟨239, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_69 :
    b3a_09bbaba_odBoxOk 2
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_70 :
    b3a_09bbaba_odBoxOk 2
      ⟨255, 263, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_71 :
    b3a_09bbaba_odBoxOk 2
      ⟨263, 271, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_72 :
    b3a_09bbaba_odBoxOk 2
      ⟨271, 279, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_73 :
    b3a_09bbaba_odBoxOk 2
      ⟨279, 287, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_74 :
    b3a_09bbaba_odBoxOk 2
      ⟨287, 295, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_75 :
    b3a_09bbaba_odBoxOk 2
      ⟨295, 303, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_76 :
    b3a_09bbaba_odBoxOk 2
      ⟨303, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_77 :
    b3a_09bbaba_odBoxOk 2
      ⟨319, 335, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_78 :
    b3a_09bbaba_odBoxOk 2
      ⟨335, 351, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_79 :
    b3a_09bbaba_odBoxOk 2
      ⟨351, 367, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_80 :
    b3a_09bbaba_odBoxOk 2
      ⟨367, 383, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_81 :
    b3a_09bbaba_odBoxOk 2
      ⟨383, 399, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_82 :
    b3a_09bbaba_odBoxOk 2
      ⟨399, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_83 :
    b3a_09bbaba_odBoxOk 2
      ⟨415, 431, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_84 :
    b3a_09bbaba_odBoxOk 2
      ⟨431, 447, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_85 :
    b3a_09bbaba_odBoxOk 2
      ⟨447, 463, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_86 :
    b3a_09bbaba_odBoxOk 2
      ⟨463, 479, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_87 :
    b3a_09bbaba_odBoxOk 2
      ⟨479, 511, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_88 :
    b3a_09bbaba_odBoxOk 2
      ⟨511, 543, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_89 :
    b3a_09bbaba_odBoxOk 2
      ⟨543, 575, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_90 :
    b3a_09bbaba_odBoxOk 2
      ⟨575, 607, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_91 :
    b3a_09bbaba_odBoxOk 2
      ⟨607, 639, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_92 :
    b3a_09bbaba_odBoxOk 2
      ⟨639, 671, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_93 :
    b3a_09bbaba_odBoxOk 2
      ⟨671, 703, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_94 :
    b3a_09bbaba_odBoxOk 2
      ⟨703, 735, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_95 :
    b3a_09bbaba_odBoxOk 2
      ⟨735, 767, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_96 :
    b3a_09bbaba_odBoxOk 2
      ⟨767, 831, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_97 :
    b3a_09bbaba_odBoxOk 2
      ⟨831, 895, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_98 :
    b3a_09bbaba_odBoxOk 2
      ⟨895, 959, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_99 :
    b3a_09bbaba_odBoxOk 2
      ⟨959, 1023, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_100 :
    b3a_09bbaba_odBoxOk 2
      ⟨1023, 1087, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_101 :
    b3a_09bbaba_odBoxOk 2
      ⟨1087, 1151, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_102 :
    b3a_09bbaba_odBoxOk 2
      ⟨1151, 1215, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_103 :
    b3a_09bbaba_odBoxOk 2
      ⟨1215, 1279, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_104 :
    b3a_09bbaba_odBoxOk 2
      ⟨1279, 1343, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_105 :
    b3a_09bbaba_odBoxOk 2
      ⟨1343, 1471, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_106 :
    b3a_09bbaba_odBoxOk 2
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbaba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaba_pPos b3a_09bbaba_pNeg b3a_09bbaba_pPosCol b3a_09bbaba_pNegCol
      10340 10347 25185 25200 20000 2
      48 1
      195 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaba_pPos b3a_09bbaba_pNeg b3a_09bbaba_pPosCol b3a_09bbaba_pNegCol
      10340 10347 25185 25200 20000 2
      48 1
      3 1 (b3a_09bbaba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_59 <|
  hr
private theorem b3a_09bbaba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaba_pPos b3a_09bbaba_pNeg b3a_09bbaba_pPosCol b3a_09bbaba_pNegCol
      10340 10347 25185 25200 20000 2
      48 1
      195 32 b3a_09bbaba_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbaba_od2_106 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_09bbaba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbaba_pPos b3a_09bbaba_pNeg b3a_09bbaba_pPosCol b3a_09bbaba_pNegCol
      10340 10347 25185 25200 20000 2
      48 1
      3 1 b3a_09bbaba_od2_boxes = true :=
  b3a_09bbaba_od2_ok_s0 <|
  b3a_09bbaba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
