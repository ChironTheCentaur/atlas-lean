/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL07bCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.386313,1.38725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5bl_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_07b_od1_0 :
    b5bl_07b_odBoxOk 1
      ⟨256, 257, 128, 46, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_1 :
    b5bl_07b_odBoxOk 1
      ⟨257, 259, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_2 :
    b5bl_07b_odBoxOk 1
      ⟨259, 263, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_3 :
    b5bl_07b_odBoxOk 1
      ⟨263, 271, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_4 :
    b5bl_07b_odBoxOk 1
      ⟨271, 287, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_5 :
    b5bl_07b_odBoxOk 1
      ⟨287, 303, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_6 :
    b5bl_07b_odBoxOk 1
      ⟨303, 319, 128, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_7 :
    b5bl_07b_odBoxOk 1
      ⟨319, 335, 128, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_8 :
    b5bl_07b_odBoxOk 1
      ⟨335, 351, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_9 :
    b5bl_07b_odBoxOk 1
      ⟨351, 367, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_10 :
    b5bl_07b_odBoxOk 1
      ⟨367, 383, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_11 :
    b5bl_07b_odBoxOk 1
      ⟨383, 399, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_12 :
    b5bl_07b_odBoxOk 1
      ⟨399, 415, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_13 :
    b5bl_07b_odBoxOk 1
      ⟨415, 431, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_14 :
    b5bl_07b_odBoxOk 1
      ⟨431, 447, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_15 :
    b5bl_07b_odBoxOk 1
      ⟨447, 463, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_16 :
    b5bl_07b_odBoxOk 1
      ⟨463, 479, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_17 :
    b5bl_07b_odBoxOk 1
      ⟨479, 495, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_18 :
    b5bl_07b_odBoxOk 1
      ⟨495, 511, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_19 :
    b5bl_07b_odBoxOk 1
      ⟨511, 527, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_20 :
    b5bl_07b_odBoxOk 1
      ⟨527, 543, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_21 :
    b5bl_07b_odBoxOk 1
      ⟨543, 559, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_22 :
    b5bl_07b_odBoxOk 1
      ⟨559, 575, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_23 :
    b5bl_07b_odBoxOk 1
      ⟨575, 591, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_24 :
    b5bl_07b_odBoxOk 1
      ⟨591, 607, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_25 :
    b5bl_07b_odBoxOk 1
      ⟨607, 623, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_26 :
    b5bl_07b_odBoxOk 1
      ⟨623, 639, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_27 :
    b5bl_07b_odBoxOk 1
      ⟨639, 655, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_28 :
    b5bl_07b_odBoxOk 1
      ⟨655, 671, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_29 :
    b5bl_07b_odBoxOk 1
      ⟨671, 687, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_30 :
    b5bl_07b_odBoxOk 1
      ⟨687, 703, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_31 :
    b5bl_07b_odBoxOk 1
      ⟨703, 719, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_32 :
    b5bl_07b_odBoxOk 1
      ⟨719, 735, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_33 :
    b5bl_07b_odBoxOk 1
      ⟨735, 751, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_34 :
    b5bl_07b_odBoxOk 1
      ⟨751, 767, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_35 :
    b5bl_07b_odBoxOk 1
      ⟨767, 783, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_36 :
    b5bl_07b_odBoxOk 1
      ⟨783, 799, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_37 :
    b5bl_07b_odBoxOk 1
      ⟨799, 815, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_38 :
    b5bl_07b_odBoxOk 1
      ⟨815, 831, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_39 :
    b5bl_07b_odBoxOk 1
      ⟨831, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_40 :
    b5bl_07b_odBoxOk 1
      ⟨863, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_41 :
    b5bl_07b_odBoxOk 1
      ⟨895, 927, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_42 :
    b5bl_07b_odBoxOk 1
      ⟨927, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_43 :
    b5bl_07b_odBoxOk 1
      ⟨959, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_44 :
    b5bl_07b_odBoxOk 1
      ⟨991, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_45 :
    b5bl_07b_odBoxOk 1
      ⟨1023, 1055, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_46 :
    b5bl_07b_odBoxOk 1
      ⟨1055, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_47 :
    b5bl_07b_odBoxOk 1
      ⟨1087, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_48 :
    b5bl_07b_odBoxOk 1
      ⟨1119, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_49 :
    b5bl_07b_odBoxOk 1
      ⟨1151, 1183, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_50 :
    b5bl_07b_odBoxOk 1
      ⟨1183, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_51 :
    b5bl_07b_odBoxOk 1
      ⟨1215, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_52 :
    b5bl_07b_odBoxOk 1
      ⟨1247, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_53 :
    b5bl_07b_odBoxOk 1
      ⟨1279, 1311, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_54 :
    b5bl_07b_odBoxOk 1
      ⟨1311, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_55 :
    b5bl_07b_odBoxOk 1
      ⟨1343, 1375, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_56 :
    b5bl_07b_odBoxOk 1
      ⟨1375, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_57 :
    b5bl_07b_odBoxOk 1
      ⟨1407, 1439, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_58 :
    b5bl_07b_odBoxOk 1
      ⟨1439, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_59 :
    b5bl_07b_odBoxOk 1
      ⟨1471, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_60 :
    b5bl_07b_odBoxOk 1
      ⟨1503, 1535, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_61 :
    b5bl_07b_odBoxOk 1
      ⟨1535, 1567, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_62 :
    b5bl_07b_odBoxOk 1
      ⟨1567, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_63 :
    b5bl_07b_odBoxOk 1
      ⟨1599, 1631, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_64 :
    b5bl_07b_odBoxOk 1
      ⟨1631, 1663, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_65 :
    b5bl_07b_odBoxOk 1
      ⟨1663, 1695, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_66 :
    b5bl_07b_odBoxOk 1
      ⟨1695, 1727, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_67 :
    b5bl_07b_odBoxOk 1
      ⟨1727, 1759, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_68 :
    b5bl_07b_odBoxOk 1
      ⟨1759, 1791, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_69 :
    b5bl_07b_odBoxOk 1
      ⟨1791, 1823, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_70 :
    b5bl_07b_odBoxOk 1
      ⟨1823, 1855, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_71 :
    b5bl_07b_odBoxOk 1
      ⟨1855, 1887, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_72 :
    b5bl_07b_odBoxOk 1
      ⟨1887, 1919, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_73 :
    b5bl_07b_odBoxOk 1
      ⟨1919, 1951, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_74 :
    b5bl_07b_odBoxOk 1
      ⟨1951, 2015, 128, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_75 :
    b5bl_07b_odBoxOk 1
      ⟨2015, 2079, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_76 :
    b5bl_07b_odBoxOk 1
      ⟨2079, 2143, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_77 :
    b5bl_07b_odBoxOk 1
      ⟨2143, 2207, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_78 :
    b5bl_07b_odBoxOk 1
      ⟨2207, 2271, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_79 :
    b5bl_07b_odBoxOk 1
      ⟨2271, 2335, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_80 :
    b5bl_07b_odBoxOk 1
      ⟨2335, 2399, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_81 :
    b5bl_07b_odBoxOk 1
      ⟨2399, 2463, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_82 :
    b5bl_07b_odBoxOk 1
      ⟨2463, 2527, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_83 :
    b5bl_07b_odBoxOk 1
      ⟨2527, 2591, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_84 :
    b5bl_07b_odBoxOk 1
      ⟨2591, 2719, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_85 :
    b5bl_07b_odBoxOk 1
      ⟨2719, 2847, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_86 :
    b5bl_07b_odBoxOk 1
      ⟨2847, 2975, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_87 :
    b5bl_07b_odBoxOk 1
      ⟨2975, 3103, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_88 :
    b5bl_07b_odBoxOk 1
      ⟨3103, 3231, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_89 :
    b5bl_07b_odBoxOk 1
      ⟨3231, 3359, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_90 :
    b5bl_07b_odBoxOk 1
      ⟨3359, 3487, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_91 :
    b5bl_07b_odBoxOk 1
      ⟨3487, 3615, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_92 :
    b5bl_07b_odBoxOk 1
      ⟨3615, 3743, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_93 :
    b5bl_07b_odBoxOk 1
      ⟨3743, 3871, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_94 :
    b5bl_07b_odBoxOk 1
      ⟨3871, 4127, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_95 :
    b5bl_07b_odBoxOk 1
      ⟨4127, 4383, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_96 :
    b5bl_07b_odBoxOk 1
      ⟨4383, 4639, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_97 :
    b5bl_07b_odBoxOk 1
      ⟨4639, 4895, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_98 :
    b5bl_07b_odBoxOk 1
      ⟨4895, 5151, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_99 :
    b5bl_07b_odBoxOk 1
      ⟨5151, 5407, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_100 :
    b5bl_07b_odBoxOk 1
      ⟨5407, 5663, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_101 :
    b5bl_07b_odBoxOk 1
      ⟨11326, 11807, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_102 :
    b5bl_07b_odBoxOk 1
      ⟨11807, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 1
      48 1
      1503 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 1
      48 1
      2 1 (b5bl_07b_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_59 <|
  hr
private theorem b5bl_07b_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 1
      48 1
      1503 128 b5bl_07b_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od1_102 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_07b_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 1
      48 1
      2 1 b5bl_07b_od1_boxes = true :=
  b5bl_07b_od1_ok_s0 <|
  b5bl_07b_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
