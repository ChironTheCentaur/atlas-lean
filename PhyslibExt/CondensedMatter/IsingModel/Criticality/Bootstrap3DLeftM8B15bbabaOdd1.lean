/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabaCore

/-!
# Mixed Odd Chunk 1 for `[0.515,0.51525]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8b_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaba_od1_0 :
    m8b_15bbaba_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_1 :
    m8b_15bbaba_odBoxOk 1
      ⟨129, 131, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_2 :
    m8b_15bbaba_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_3 :
    m8b_15bbaba_odBoxOk 1
      ⟨135, 143, 64, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_4 :
    m8b_15bbaba_odBoxOk 1
      ⟨143, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_5 :
    m8b_15bbaba_odBoxOk 1
      ⟨151, 159, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_6 :
    m8b_15bbaba_odBoxOk 1
      ⟨159, 167, 64, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_7 :
    m8b_15bbaba_odBoxOk 1
      ⟨167, 175, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_8 :
    m8b_15bbaba_odBoxOk 1
      ⟨175, 183, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_9 :
    m8b_15bbaba_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_10 :
    m8b_15bbaba_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_11 :
    m8b_15bbaba_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_12 :
    m8b_15bbaba_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_13 :
    m8b_15bbaba_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_14 :
    m8b_15bbaba_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_15 :
    m8b_15bbaba_odBoxOk 1
      ⟨231, 239, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_16 :
    m8b_15bbaba_odBoxOk 1
      ⟨239, 247, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_17 :
    m8b_15bbaba_odBoxOk 1
      ⟨247, 255, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_18 :
    m8b_15bbaba_odBoxOk 1
      ⟨255, 263, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_19 :
    m8b_15bbaba_odBoxOk 1
      ⟨263, 271, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_20 :
    m8b_15bbaba_odBoxOk 1
      ⟨271, 279, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_21 :
    m8b_15bbaba_odBoxOk 1
      ⟨279, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_22 :
    m8b_15bbaba_odBoxOk 1
      ⟨283, 287, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_23 :
    m8b_15bbaba_odBoxOk 1
      ⟨287, 291, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_24 :
    m8b_15bbaba_odBoxOk 1
      ⟨291, 295, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_25 :
    m8b_15bbaba_odBoxOk 1
      ⟨295, 299, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_26 :
    m8b_15bbaba_odBoxOk 1
      ⟨299, 303, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_27 :
    m8b_15bbaba_odBoxOk 1
      ⟨303, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_28 :
    m8b_15bbaba_odBoxOk 1
      ⟨307, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_29 :
    m8b_15bbaba_odBoxOk 1
      ⟨311, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_30 :
    m8b_15bbaba_odBoxOk 1
      ⟨315, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_31 :
    m8b_15bbaba_odBoxOk 1
      ⟨319, 323, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_32 :
    m8b_15bbaba_odBoxOk 1
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_33 :
    m8b_15bbaba_odBoxOk 1
      ⟨327, 331, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_34 :
    m8b_15bbaba_odBoxOk 1
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_35 :
    m8b_15bbaba_odBoxOk 1
      ⟨335, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_36 :
    m8b_15bbaba_odBoxOk 1
      ⟨343, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_37 :
    m8b_15bbaba_odBoxOk 1
      ⟨351, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_38 :
    m8b_15bbaba_odBoxOk 1
      ⟨359, 367, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_39 :
    m8b_15bbaba_odBoxOk 1
      ⟨367, 375, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_40 :
    m8b_15bbaba_odBoxOk 1
      ⟨375, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_41 :
    m8b_15bbaba_odBoxOk 1
      ⟨383, 391, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_42 :
    m8b_15bbaba_odBoxOk 1
      ⟨391, 399, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_43 :
    m8b_15bbaba_odBoxOk 1
      ⟨399, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_44 :
    m8b_15bbaba_odBoxOk 1
      ⟨415, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_45 :
    m8b_15bbaba_odBoxOk 1
      ⟨431, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_46 :
    m8b_15bbaba_odBoxOk 1
      ⟨447, 463, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_47 :
    m8b_15bbaba_odBoxOk 1
      ⟨463, 479, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_48 :
    m8b_15bbaba_odBoxOk 1
      ⟨479, 495, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_49 :
    m8b_15bbaba_odBoxOk 1
      ⟨495, 511, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_50 :
    m8b_15bbaba_odBoxOk 1
      ⟨511, 527, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_51 :
    m8b_15bbaba_odBoxOk 1
      ⟨527, 543, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_52 :
    m8b_15bbaba_odBoxOk 1
      ⟨543, 559, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_53 :
    m8b_15bbaba_odBoxOk 1
      ⟨559, 575, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_54 :
    m8b_15bbaba_odBoxOk 1
      ⟨575, 591, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_55 :
    m8b_15bbaba_odBoxOk 1
      ⟨591, 607, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_56 :
    m8b_15bbaba_odBoxOk 1
      ⟨607, 623, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_57 :
    m8b_15bbaba_odBoxOk 1
      ⟨623, 639, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_58 :
    m8b_15bbaba_odBoxOk 1
      ⟨639, 655, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_59 :
    m8b_15bbaba_odBoxOk 1
      ⟨655, 671, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_60 :
    m8b_15bbaba_odBoxOk 1
      ⟨671, 687, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_61 :
    m8b_15bbaba_odBoxOk 1
      ⟨687, 703, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_62 :
    m8b_15bbaba_odBoxOk 1
      ⟨703, 719, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_63 :
    m8b_15bbaba_odBoxOk 1
      ⟨719, 735, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_64 :
    m8b_15bbaba_odBoxOk 1
      ⟨735, 751, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_65 :
    m8b_15bbaba_odBoxOk 1
      ⟨751, 767, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_66 :
    m8b_15bbaba_odBoxOk 1
      ⟨767, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_67 :
    m8b_15bbaba_odBoxOk 1
      ⟨783, 799, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_68 :
    m8b_15bbaba_odBoxOk 1
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_69 :
    m8b_15bbaba_odBoxOk 1
      ⟨815, 831, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_70 :
    m8b_15bbaba_odBoxOk 1
      ⟨831, 847, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_71 :
    m8b_15bbaba_odBoxOk 1
      ⟨847, 863, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_72 :
    m8b_15bbaba_odBoxOk 1
      ⟨863, 879, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_73 :
    m8b_15bbaba_odBoxOk 1
      ⟨879, 895, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_74 :
    m8b_15bbaba_odBoxOk 1
      ⟨895, 911, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_75 :
    m8b_15bbaba_odBoxOk 1
      ⟨911, 943, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_76 :
    m8b_15bbaba_odBoxOk 1
      ⟨943, 975, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_77 :
    m8b_15bbaba_odBoxOk 1
      ⟨975, 1007, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_78 :
    m8b_15bbaba_odBoxOk 1
      ⟨1007, 1039, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_79 :
    m8b_15bbaba_odBoxOk 1
      ⟨1039, 1071, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_80 :
    m8b_15bbaba_odBoxOk 1
      ⟨1071, 1103, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_81 :
    m8b_15bbaba_odBoxOk 1
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_82 :
    m8b_15bbaba_odBoxOk 1
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_83 :
    m8b_15bbaba_odBoxOk 1
      ⟨1167, 1199, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_84 :
    m8b_15bbaba_odBoxOk 1
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_85 :
    m8b_15bbaba_odBoxOk 1
      ⟨1231, 1263, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_86 :
    m8b_15bbaba_odBoxOk 1
      ⟨1263, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_87 :
    m8b_15bbaba_odBoxOk 1
      ⟨1295, 1359, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_88 :
    m8b_15bbaba_odBoxOk 1
      ⟨1359, 1423, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_89 :
    m8b_15bbaba_odBoxOk 1
      ⟨1423, 1487, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_90 :
    m8b_15bbaba_odBoxOk 1
      ⟨1487, 1551, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_91 :
    m8b_15bbaba_odBoxOk 1
      ⟨1551, 1615, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_92 :
    m8b_15bbaba_odBoxOk 1
      ⟨1615, 1679, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_93 :
    m8b_15bbaba_odBoxOk 1
      ⟨1679, 1743, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_94 :
    m8b_15bbaba_odBoxOk 1
      ⟨1743, 1807, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_95 :
    m8b_15bbaba_odBoxOk 1
      ⟨1807, 1871, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_96 :
    m8b_15bbaba_odBoxOk 1
      ⟨1871, 1935, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_97 :
    m8b_15bbaba_odBoxOk 1
      ⟨1935, 2063, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_98 :
    m8b_15bbaba_odBoxOk 1
      ⟨2063, 2191, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_99 :
    m8b_15bbaba_odBoxOk 1
      ⟨2191, 2319, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_100 :
    m8b_15bbaba_odBoxOk 1
      ⟨2319, 2447, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_101 :
    m8b_15bbaba_odBoxOk 1
      ⟨2447, 2575, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_102 :
    m8b_15bbaba_odBoxOk 1
      ⟨2575, 2703, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_103 :
    m8b_15bbaba_odBoxOk 1
      ⟨2703, 2831, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_104 :
    m8b_15bbaba_odBoxOk 1
      ⟨5662, 5903, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_105 :
    m8b_15bbaba_odBoxOk 1
      ⟨5903, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 1
      48 1
      671 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 1
      48 1
      2 1 (m8b_15bbaba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_59 <|
  hr
private theorem m8b_15bbaba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 1
      48 1
      671 64 m8b_15bbaba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od1_105 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_15bbaba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 1
      48 1
      2 1 m8b_15bbaba_od1_boxes = true :=
  m8b_15bbaba_od1_ok_s0 <|
  m8b_15bbaba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
