/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51125,0.512]x[1.3275,1.32875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_35bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bba_od3_0 :
    m5b_35bba_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_1 :
    m5b_35bba_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_2 :
    m5b_35bba_odBoxOk 3
      ⟨66, 67, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_3 :
    m5b_35bba_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_4 :
    m5b_35bba_odBoxOk 3
      ⟨68, 69, 16, 44, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_5 :
    m5b_35bba_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_6 :
    m5b_35bba_odBoxOk 3
      ⟨139, 140, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_7 :
    m5b_35bba_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_8 :
    m5b_35bba_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_9 :
    m5b_35bba_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_10 :
    m5b_35bba_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_11 :
    m5b_35bba_odBoxOk 3
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_12 :
    m5b_35bba_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_13 :
    m5b_35bba_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_14 :
    m5b_35bba_odBoxOk 3
      ⟨291, 292, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_15 :
    m5b_35bba_odBoxOk 3
      ⟨292, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_16 :
    m5b_35bba_odBoxOk 3
      ⟨293, 294, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_17 :
    m5b_35bba_odBoxOk 3
      ⟨294, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_18 :
    m5b_35bba_odBoxOk 3
      ⟨295, 296, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_19 :
    m5b_35bba_odBoxOk 3
      ⟨296, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_20 :
    m5b_35bba_odBoxOk 3
      ⟨297, 298, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_21 :
    m5b_35bba_odBoxOk 3
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_22 :
    m5b_35bba_odBoxOk 3
      ⟨299, 300, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_23 :
    m5b_35bba_odBoxOk 3
      ⟨150, 151, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_24 :
    m5b_35bba_odBoxOk 3
      ⟨151, 152, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_25 :
    m5b_35bba_odBoxOk 3
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_26 :
    m5b_35bba_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_27 :
    m5b_35bba_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_28 :
    m5b_35bba_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_29 :
    m5b_35bba_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_30 :
    m5b_35bba_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_31 :
    m5b_35bba_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_32 :
    m5b_35bba_odBoxOk 3
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_33 :
    m5b_35bba_odBoxOk 3
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_34 :
    m5b_35bba_odBoxOk 3
      ⟨161, 163, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_35 :
    m5b_35bba_odBoxOk 3
      ⟨163, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_36 :
    m5b_35bba_odBoxOk 3
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_37 :
    m5b_35bba_odBoxOk 3
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_38 :
    m5b_35bba_odBoxOk 3
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_39 :
    m5b_35bba_odBoxOk 3
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_40 :
    m5b_35bba_odBoxOk 3
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_41 :
    m5b_35bba_odBoxOk 3
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_42 :
    m5b_35bba_odBoxOk 3
      ⟨177, 179, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_43 :
    m5b_35bba_odBoxOk 3
      ⟨179, 181, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_44 :
    m5b_35bba_odBoxOk 3
      ⟨181, 183, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_45 :
    m5b_35bba_odBoxOk 3
      ⟨183, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_46 :
    m5b_35bba_odBoxOk 3
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_47 :
    m5b_35bba_odBoxOk 3
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_48 :
    m5b_35bba_odBoxOk 3
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_49 :
    m5b_35bba_odBoxOk 3
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_50 :
    m5b_35bba_odBoxOk 3
      ⟨203, 207, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_51 :
    m5b_35bba_odBoxOk 3
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_52 :
    m5b_35bba_odBoxOk 3
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_53 :
    m5b_35bba_odBoxOk 3
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_54 :
    m5b_35bba_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_55 :
    m5b_35bba_odBoxOk 3
      ⟨223, 227, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_56 :
    m5b_35bba_odBoxOk 3
      ⟨227, 231, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_57 :
    m5b_35bba_odBoxOk 3
      ⟨231, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_58 :
    m5b_35bba_odBoxOk 3
      ⟨239, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_59 :
    m5b_35bba_odBoxOk 3
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_60 :
    m5b_35bba_odBoxOk 3
      ⟨255, 263, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_61 :
    m5b_35bba_odBoxOk 3
      ⟨263, 271, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_62 :
    m5b_35bba_odBoxOk 3
      ⟨271, 279, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_63 :
    m5b_35bba_odBoxOk 3
      ⟨279, 287, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_64 :
    m5b_35bba_odBoxOk 3
      ⟨287, 295, 32, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_65 :
    m5b_35bba_odBoxOk 3
      ⟨295, 303, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_66 :
    m5b_35bba_odBoxOk 3
      ⟨303, 311, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_67 :
    m5b_35bba_odBoxOk 3
      ⟨311, 319, 32, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_68 :
    m5b_35bba_odBoxOk 3
      ⟨319, 327, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_69 :
    m5b_35bba_odBoxOk 3
      ⟨327, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_70 :
    m5b_35bba_odBoxOk 3
      ⟨343, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_71 :
    m5b_35bba_odBoxOk 3
      ⟨359, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_72 :
    m5b_35bba_odBoxOk 3
      ⟨375, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_73 :
    m5b_35bba_odBoxOk 3
      ⟨391, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_74 :
    m5b_35bba_odBoxOk 3
      ⟨407, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_75 :
    m5b_35bba_odBoxOk 3
      ⟨423, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_76 :
    m5b_35bba_odBoxOk 3
      ⟨439, 455, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_77 :
    m5b_35bba_odBoxOk 3
      ⟨455, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_78 :
    m5b_35bba_odBoxOk 3
      ⟨471, 487, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_79 :
    m5b_35bba_odBoxOk 3
      ⟨487, 503, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_80 :
    m5b_35bba_odBoxOk 3
      ⟨503, 519, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_81 :
    m5b_35bba_odBoxOk 3
      ⟨519, 551, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_82 :
    m5b_35bba_odBoxOk 3
      ⟨551, 583, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_83 :
    m5b_35bba_odBoxOk 3
      ⟨583, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_84 :
    m5b_35bba_odBoxOk 3
      ⟨615, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_85 :
    m5b_35bba_odBoxOk 3
      ⟨647, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_86 :
    m5b_35bba_odBoxOk 3
      ⟨679, 711, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_87 :
    m5b_35bba_odBoxOk 3
      ⟨711, 743, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_88 :
    m5b_35bba_odBoxOk 3
      ⟨743, 775, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_89 :
    m5b_35bba_odBoxOk 3
      ⟨775, 807, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_90 :
    m5b_35bba_odBoxOk 3
      ⟨807, 839, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_91 :
    m5b_35bba_odBoxOk 3
      ⟨839, 871, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_92 :
    m5b_35bba_odBoxOk 3
      ⟨871, 903, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_93 :
    m5b_35bba_odBoxOk 3
      ⟨903, 967, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_94 :
    m5b_35bba_odBoxOk 3
      ⟨967, 1031, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_95 :
    m5b_35bba_odBoxOk 3
      ⟨1031, 1095, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_96 :
    m5b_35bba_odBoxOk 3
      ⟨1095, 1159, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_97 :
    m5b_35bba_odBoxOk 3
      ⟨1159, 1223, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_98 :
    m5b_35bba_odBoxOk 3
      ⟨1223, 1287, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_99 :
    m5b_35bba_odBoxOk 3
      ⟨1287, 1351, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_100 :
    m5b_35bba_odBoxOk 3
      ⟨1351, 1415, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_101 :
    m5b_35bba_odBoxOk 3
      ⟨2830, 2951, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_102 :
    m5b_35bba_odBoxOk 3
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bba_pPos m5b_35bba_pNeg m5b_35bba_pPosCol m5b_35bba_pNegCol
      2045 2048 5310 5315 4000 3
      48 1
      255 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bba_pPos m5b_35bba_pNeg m5b_35bba_pPosCol m5b_35bba_pNegCol
      2045 2048 5310 5315 4000 3
      48 1
      4 1 (m5b_35bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_59 <|
  hr
private theorem m5b_35bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bba_pPos m5b_35bba_pNeg m5b_35bba_pPosCol m5b_35bba_pNegCol
      2045 2048 5310 5315 4000 3
      48 1
      255 32 m5b_35bba_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bba_od3_102 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bba_pPos m5b_35bba_pNeg m5b_35bba_pPosCol m5b_35bba_pNegCol
      2045 2048 5310 5315 4000 3
      48 1
      4 1 m5b_35bba_od3_boxes = true :=
  m5b_35bba_od3_ok_s0 <|
  m5b_35bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
