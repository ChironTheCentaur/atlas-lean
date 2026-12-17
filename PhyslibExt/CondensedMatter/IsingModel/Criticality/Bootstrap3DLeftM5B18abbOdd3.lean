/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18abbCore

/-!
# Mixed Odd Chunk 3 for `[0.51125,0.512]x[1.24125,1.2425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_18abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18abb_od3_0 :
    m5b_18abb_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_1 :
    m5b_18abb_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_2 :
    m5b_18abb_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_3 :
    m5b_18abb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_4 :
    m5b_18abb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_5 :
    m5b_18abb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_6 :
    m5b_18abb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_7 :
    m5b_18abb_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_8 :
    m5b_18abb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_9 :
    m5b_18abb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_10 :
    m5b_18abb_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_11 :
    m5b_18abb_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_12 :
    m5b_18abb_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_13 :
    m5b_18abb_odBoxOk 3
      ⟨558, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_14 :
    m5b_18abb_odBoxOk 3
      ⟨559, 560, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_15 :
    m5b_18abb_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_16 :
    m5b_18abb_odBoxOk 3
      ⟨561, 562, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_17 :
    m5b_18abb_odBoxOk 3
      ⟨562, 563, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_18 :
    m5b_18abb_odBoxOk 3
      ⟨563, 564, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_19 :
    m5b_18abb_odBoxOk 3
      ⟨282, 283, 64, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_20 :
    m5b_18abb_odBoxOk 3
      ⟨283, 284, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_21 :
    m5b_18abb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_22 :
    m5b_18abb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_23 :
    m5b_18abb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_24 :
    m5b_18abb_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_25 :
    m5b_18abb_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_26 :
    m5b_18abb_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_27 :
    m5b_18abb_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_28 :
    m5b_18abb_odBoxOk 3
      ⟨291, 292, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_29 :
    m5b_18abb_odBoxOk 3
      ⟨146, 147, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_30 :
    m5b_18abb_odBoxOk 3
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_31 :
    m5b_18abb_odBoxOk 3
      ⟨148, 149, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_32 :
    m5b_18abb_odBoxOk 3
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_33 :
    m5b_18abb_odBoxOk 3
      ⟨150, 151, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_34 :
    m5b_18abb_odBoxOk 3
      ⟨151, 152, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_35 :
    m5b_18abb_odBoxOk 3
      ⟨152, 153, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_36 :
    m5b_18abb_odBoxOk 3
      ⟨153, 154, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_37 :
    m5b_18abb_odBoxOk 3
      ⟨77, 78, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_38 :
    m5b_18abb_odBoxOk 3
      ⟨78, 79, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_39 :
    m5b_18abb_odBoxOk 3
      ⟨79, 80, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_40 :
    m5b_18abb_odBoxOk 3
      ⟨80, 81, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_41 :
    m5b_18abb_odBoxOk 3
      ⟨81, 82, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_42 :
    m5b_18abb_odBoxOk 3
      ⟨82, 83, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_43 :
    m5b_18abb_odBoxOk 3
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_44 :
    m5b_18abb_odBoxOk 3
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_45 :
    m5b_18abb_odBoxOk 3
      ⟨85, 86, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_46 :
    m5b_18abb_odBoxOk 3
      ⟨86, 87, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_47 :
    m5b_18abb_odBoxOk 3
      ⟨87, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_48 :
    m5b_18abb_odBoxOk 3
      ⟨89, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_49 :
    m5b_18abb_odBoxOk 3
      ⟨91, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_50 :
    m5b_18abb_odBoxOk 3
      ⟨93, 95, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_51 :
    m5b_18abb_odBoxOk 3
      ⟨95, 97, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_52 :
    m5b_18abb_odBoxOk 3
      ⟨97, 99, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_53 :
    m5b_18abb_odBoxOk 3
      ⟨99, 101, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_54 :
    m5b_18abb_odBoxOk 3
      ⟨101, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_55 :
    m5b_18abb_odBoxOk 3
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_56 :
    m5b_18abb_odBoxOk 3
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_57 :
    m5b_18abb_odBoxOk 3
      ⟨107, 109, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_58 :
    m5b_18abb_odBoxOk 3
      ⟨109, 111, 16, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_59 :
    m5b_18abb_odBoxOk 3
      ⟨111, 115, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_60 :
    m5b_18abb_odBoxOk 3
      ⟨115, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_61 :
    m5b_18abb_odBoxOk 3
      ⟨119, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_62 :
    m5b_18abb_odBoxOk 3
      ⟨123, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_63 :
    m5b_18abb_odBoxOk 3
      ⟨127, 131, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_64 :
    m5b_18abb_odBoxOk 3
      ⟨131, 135, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_65 :
    m5b_18abb_odBoxOk 3
      ⟨135, 139, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_66 :
    m5b_18abb_odBoxOk 3
      ⟨139, 143, 16, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_67 :
    m5b_18abb_odBoxOk 3
      ⟨143, 147, 16, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_68 :
    m5b_18abb_odBoxOk 3
      ⟨147, 151, 16, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_69 :
    m5b_18abb_odBoxOk 3
      ⟨151, 155, 16, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_70 :
    m5b_18abb_odBoxOk 3
      ⟨155, 159, 16, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_71 :
    m5b_18abb_odBoxOk 3
      ⟨159, 167, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_72 :
    m5b_18abb_odBoxOk 3
      ⟨167, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_73 :
    m5b_18abb_odBoxOk 3
      ⟨175, 183, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_74 :
    m5b_18abb_odBoxOk 3
      ⟨183, 191, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_75 :
    m5b_18abb_odBoxOk 3
      ⟨191, 199, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_76 :
    m5b_18abb_odBoxOk 3
      ⟨199, 207, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_77 :
    m5b_18abb_odBoxOk 3
      ⟨207, 215, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_78 :
    m5b_18abb_odBoxOk 3
      ⟨215, 223, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_79 :
    m5b_18abb_odBoxOk 3
      ⟨223, 231, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_80 :
    m5b_18abb_odBoxOk 3
      ⟨231, 239, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_81 :
    m5b_18abb_odBoxOk 3
      ⟨239, 247, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_82 :
    m5b_18abb_odBoxOk 3
      ⟨247, 255, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_83 :
    m5b_18abb_odBoxOk 3
      ⟨255, 271, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_84 :
    m5b_18abb_odBoxOk 3
      ⟨271, 287, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_85 :
    m5b_18abb_odBoxOk 3
      ⟨287, 303, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_86 :
    m5b_18abb_odBoxOk 3
      ⟨303, 319, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_87 :
    m5b_18abb_odBoxOk 3
      ⟨319, 335, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_88 :
    m5b_18abb_odBoxOk 3
      ⟨335, 351, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_89 :
    m5b_18abb_odBoxOk 3
      ⟨351, 367, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_90 :
    m5b_18abb_odBoxOk 3
      ⟨367, 383, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_91 :
    m5b_18abb_odBoxOk 3
      ⟨383, 399, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_92 :
    m5b_18abb_odBoxOk 3
      ⟨399, 415, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_93 :
    m5b_18abb_odBoxOk 3
      ⟨415, 431, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_94 :
    m5b_18abb_odBoxOk 3
      ⟨431, 447, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_95 :
    m5b_18abb_odBoxOk 3
      ⟨447, 479, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_96 :
    m5b_18abb_odBoxOk 3
      ⟨479, 511, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_97 :
    m5b_18abb_odBoxOk 3
      ⟨511, 543, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_98 :
    m5b_18abb_odBoxOk 3
      ⟨543, 575, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_99 :
    m5b_18abb_odBoxOk 3
      ⟨575, 607, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_100 :
    m5b_18abb_odBoxOk 3
      ⟨607, 639, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_101 :
    m5b_18abb_odBoxOk 3
      ⟨639, 671, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_102 :
    m5b_18abb_odBoxOk 3
      ⟨671, 703, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_103 :
    m5b_18abb_odBoxOk 3
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_104 :
    m5b_18abb_odBoxOk 3
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 3
      48 1
      115 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 3
      48 1
      4 1 (m5b_18abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_59 <|
  hr
private theorem m5b_18abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 3
      48 1
      115 16 m5b_18abb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od3_104 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_18abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 3
      48 1
      4 1 m5b_18abb_od3_boxes = true :=
  m5b_18abb_od3_ok_s0 <|
  m5b_18abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
