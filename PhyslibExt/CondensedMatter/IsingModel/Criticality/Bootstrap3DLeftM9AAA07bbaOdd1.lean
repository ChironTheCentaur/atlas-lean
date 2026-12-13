/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.5165,0.51675]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9aaa_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bba_od1_0 :
    m9aaa_07bba_odBoxOk 1
      ⟨256, 257, 128, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_1 :
    m9aaa_07bba_odBoxOk 1
      ⟨257, 259, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_2 :
    m9aaa_07bba_odBoxOk 1
      ⟨259, 263, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_3 :
    m9aaa_07bba_odBoxOk 1
      ⟨263, 271, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_4 :
    m9aaa_07bba_odBoxOk 1
      ⟨271, 287, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_5 :
    m9aaa_07bba_odBoxOk 1
      ⟨287, 303, 128, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_6 :
    m9aaa_07bba_odBoxOk 1
      ⟨303, 319, 128, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_7 :
    m9aaa_07bba_odBoxOk 1
      ⟨319, 335, 128, 46, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_8 :
    m9aaa_07bba_odBoxOk 1
      ⟨335, 351, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_9 :
    m9aaa_07bba_odBoxOk 1
      ⟨351, 367, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_10 :
    m9aaa_07bba_odBoxOk 1
      ⟨367, 383, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_11 :
    m9aaa_07bba_odBoxOk 1
      ⟨383, 399, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_12 :
    m9aaa_07bba_odBoxOk 1
      ⟨399, 415, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_13 :
    m9aaa_07bba_odBoxOk 1
      ⟨415, 431, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_14 :
    m9aaa_07bba_odBoxOk 1
      ⟨431, 447, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_15 :
    m9aaa_07bba_odBoxOk 1
      ⟨447, 463, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_16 :
    m9aaa_07bba_odBoxOk 1
      ⟨463, 479, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_17 :
    m9aaa_07bba_odBoxOk 1
      ⟨479, 495, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_18 :
    m9aaa_07bba_odBoxOk 1
      ⟨495, 511, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_19 :
    m9aaa_07bba_odBoxOk 1
      ⟨511, 527, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_20 :
    m9aaa_07bba_odBoxOk 1
      ⟨527, 543, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_21 :
    m9aaa_07bba_odBoxOk 1
      ⟨543, 559, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_22 :
    m9aaa_07bba_odBoxOk 1
      ⟨559, 575, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_23 :
    m9aaa_07bba_odBoxOk 1
      ⟨575, 591, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_24 :
    m9aaa_07bba_odBoxOk 1
      ⟨591, 607, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_25 :
    m9aaa_07bba_odBoxOk 1
      ⟨607, 623, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_26 :
    m9aaa_07bba_odBoxOk 1
      ⟨623, 639, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_27 :
    m9aaa_07bba_odBoxOk 1
      ⟨639, 655, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_28 :
    m9aaa_07bba_odBoxOk 1
      ⟨655, 671, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_29 :
    m9aaa_07bba_odBoxOk 1
      ⟨671, 687, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_30 :
    m9aaa_07bba_odBoxOk 1
      ⟨687, 703, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_31 :
    m9aaa_07bba_odBoxOk 1
      ⟨703, 719, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_32 :
    m9aaa_07bba_odBoxOk 1
      ⟨719, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_33 :
    m9aaa_07bba_odBoxOk 1
      ⟨751, 783, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_34 :
    m9aaa_07bba_odBoxOk 1
      ⟨783, 815, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_35 :
    m9aaa_07bba_odBoxOk 1
      ⟨815, 847, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_36 :
    m9aaa_07bba_odBoxOk 1
      ⟨847, 879, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_37 :
    m9aaa_07bba_odBoxOk 1
      ⟨879, 911, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_38 :
    m9aaa_07bba_odBoxOk 1
      ⟨911, 943, 128, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_39 :
    m9aaa_07bba_odBoxOk 1
      ⟨943, 975, 128, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_40 :
    m9aaa_07bba_odBoxOk 1
      ⟨975, 1007, 128, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_41 :
    m9aaa_07bba_odBoxOk 1
      ⟨1007, 1039, 128, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_42 :
    m9aaa_07bba_odBoxOk 1
      ⟨1039, 1071, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_43 :
    m9aaa_07bba_odBoxOk 1
      ⟨1071, 1103, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_44 :
    m9aaa_07bba_odBoxOk 1
      ⟨1103, 1135, 128, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_45 :
    m9aaa_07bba_odBoxOk 1
      ⟨1135, 1167, 128, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_46 :
    m9aaa_07bba_odBoxOk 1
      ⟨1167, 1199, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_47 :
    m9aaa_07bba_odBoxOk 1
      ⟨1199, 1231, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_48 :
    m9aaa_07bba_odBoxOk 1
      ⟨1231, 1263, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_49 :
    m9aaa_07bba_odBoxOk 1
      ⟨1263, 1295, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_50 :
    m9aaa_07bba_odBoxOk 1
      ⟨1295, 1327, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_51 :
    m9aaa_07bba_odBoxOk 1
      ⟨1327, 1359, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_52 :
    m9aaa_07bba_odBoxOk 1
      ⟨1359, 1391, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_53 :
    m9aaa_07bba_odBoxOk 1
      ⟨1391, 1423, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_54 :
    m9aaa_07bba_odBoxOk 1
      ⟨1423, 1455, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_55 :
    m9aaa_07bba_odBoxOk 1
      ⟨1455, 1487, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_56 :
    m9aaa_07bba_odBoxOk 1
      ⟨1487, 1519, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_57 :
    m9aaa_07bba_odBoxOk 1
      ⟨1519, 1551, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_58 :
    m9aaa_07bba_odBoxOk 1
      ⟨1551, 1583, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_59 :
    m9aaa_07bba_odBoxOk 1
      ⟨1583, 1615, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_60 :
    m9aaa_07bba_odBoxOk 1
      ⟨1615, 1647, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_61 :
    m9aaa_07bba_odBoxOk 1
      ⟨1647, 1679, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_62 :
    m9aaa_07bba_odBoxOk 1
      ⟨1679, 1743, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_63 :
    m9aaa_07bba_odBoxOk 1
      ⟨1743, 1807, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_64 :
    m9aaa_07bba_odBoxOk 1
      ⟨1807, 1871, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_65 :
    m9aaa_07bba_odBoxOk 1
      ⟨1871, 1935, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_66 :
    m9aaa_07bba_odBoxOk 1
      ⟨1935, 1999, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_67 :
    m9aaa_07bba_odBoxOk 1
      ⟨1999, 2063, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_68 :
    m9aaa_07bba_odBoxOk 1
      ⟨2063, 2127, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_69 :
    m9aaa_07bba_odBoxOk 1
      ⟨2127, 2191, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_70 :
    m9aaa_07bba_odBoxOk 1
      ⟨2191, 2255, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_71 :
    m9aaa_07bba_odBoxOk 1
      ⟨2255, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_72 :
    m9aaa_07bba_odBoxOk 1
      ⟨2319, 2447, 128, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_73 :
    m9aaa_07bba_odBoxOk 1
      ⟨2447, 2575, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_74 :
    m9aaa_07bba_odBoxOk 1
      ⟨2575, 2703, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_75 :
    m9aaa_07bba_odBoxOk 1
      ⟨2703, 2831, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_76 :
    m9aaa_07bba_odBoxOk 1
      ⟨2831, 2959, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_77 :
    m9aaa_07bba_odBoxOk 1
      ⟨2959, 3087, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_78 :
    m9aaa_07bba_odBoxOk 1
      ⟨3087, 3215, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_79 :
    m9aaa_07bba_odBoxOk 1
      ⟨3215, 3343, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_80 :
    m9aaa_07bba_odBoxOk 1
      ⟨3343, 3599, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_81 :
    m9aaa_07bba_odBoxOk 1
      ⟨3599, 3855, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_82 :
    m9aaa_07bba_odBoxOk 1
      ⟨3855, 4111, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_83 :
    m9aaa_07bba_odBoxOk 1
      ⟨4111, 4367, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_84 :
    m9aaa_07bba_odBoxOk 1
      ⟨4367, 4623, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_85 :
    m9aaa_07bba_odBoxOk 1
      ⟨4623, 4879, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_86 :
    m9aaa_07bba_odBoxOk 1
      ⟨4879, 5135, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_87 :
    m9aaa_07bba_odBoxOk 1
      ⟨5135, 5647, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_88 :
    m9aaa_07bba_odBoxOk 1
      ⟨5647, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 1
      48 1
      1615 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 1
      48 1
      2 1 (m9aaa_07bba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_59 <|
  hr
private theorem m9aaa_07bba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 1
      48 1
      1615 128 m9aaa_07bba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od1_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 1
      48 1
      2 1 m9aaa_07bba_od1_boxes = true :=
  m9aaa_07bba_od1_ok_s0 <|
  m9aaa_07bba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
