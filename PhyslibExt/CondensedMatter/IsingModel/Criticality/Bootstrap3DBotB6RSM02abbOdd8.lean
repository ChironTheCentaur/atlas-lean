/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Odd Chunk 8 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_od8_0 :
    b6rsm_02abb_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_1 :
    b6rsm_02abb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_2 :
    b6rsm_02abb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_3 :
    b6rsm_02abb_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_4 :
    b6rsm_02abb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_5 :
    b6rsm_02abb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_6 :
    b6rsm_02abb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_7 :
    b6rsm_02abb_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_8 :
    b6rsm_02abb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_9 :
    b6rsm_02abb_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_10 :
    b6rsm_02abb_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_11 :
    b6rsm_02abb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_12 :
    b6rsm_02abb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_13 :
    b6rsm_02abb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_14 :
    b6rsm_02abb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_15 :
    b6rsm_02abb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_16 :
    b6rsm_02abb_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_17 :
    b6rsm_02abb_odBoxOk 8
      ⟨324, 325, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_18 :
    b6rsm_02abb_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_19 :
    b6rsm_02abb_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_20 :
    b6rsm_02abb_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_21 :
    b6rsm_02abb_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_22 :
    b6rsm_02abb_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_23 :
    b6rsm_02abb_odBoxOk 8
      ⟨655, 657, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_24 :
    b6rsm_02abb_odBoxOk 8
      ⟨657, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_25 :
    b6rsm_02abb_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_26 :
    b6rsm_02abb_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_27 :
    b6rsm_02abb_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_28 :
    b6rsm_02abb_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_29 :
    b6rsm_02abb_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_30 :
    b6rsm_02abb_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_31 :
    b6rsm_02abb_odBoxOk 8
      ⟨671, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_32 :
    b6rsm_02abb_odBoxOk 8
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_33 :
    b6rsm_02abb_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_34 :
    b6rsm_02abb_odBoxOk 8
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_35 :
    b6rsm_02abb_odBoxOk 8
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_36 :
    b6rsm_02abb_odBoxOk 8
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_37 :
    b6rsm_02abb_odBoxOk 8
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_38 :
    b6rsm_02abb_odBoxOk 8
      ⟨699, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_39 :
    b6rsm_02abb_odBoxOk 8
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_40 :
    b6rsm_02abb_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_41 :
    b6rsm_02abb_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_42 :
    b6rsm_02abb_odBoxOk 8
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_43 :
    b6rsm_02abb_odBoxOk 8
      ⟨719, 727, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_44 :
    b6rsm_02abb_odBoxOk 8
      ⟨727, 735, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_45 :
    b6rsm_02abb_odBoxOk 8
      ⟨735, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_46 :
    b6rsm_02abb_odBoxOk 8
      ⟨743, 751, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_47 :
    b6rsm_02abb_odBoxOk 8
      ⟨751, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_48 :
    b6rsm_02abb_odBoxOk 8
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_49 :
    b6rsm_02abb_odBoxOk 8
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_50 :
    b6rsm_02abb_odBoxOk 8
      ⟨775, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_51 :
    b6rsm_02abb_odBoxOk 8
      ⟨783, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_52 :
    b6rsm_02abb_odBoxOk 8
      ⟨791, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_53 :
    b6rsm_02abb_odBoxOk 8
      ⟨799, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_54 :
    b6rsm_02abb_odBoxOk 8
      ⟨807, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_55 :
    b6rsm_02abb_odBoxOk 8
      ⟨815, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_56 :
    b6rsm_02abb_odBoxOk 8
      ⟨823, 831, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_57 :
    b6rsm_02abb_odBoxOk 8
      ⟨831, 839, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_58 :
    b6rsm_02abb_odBoxOk 8
      ⟨839, 847, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_59 :
    b6rsm_02abb_odBoxOk 8
      ⟨847, 855, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_60 :
    b6rsm_02abb_odBoxOk 8
      ⟨855, 863, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_61 :
    b6rsm_02abb_odBoxOk 8
      ⟨863, 879, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_62 :
    b6rsm_02abb_odBoxOk 8
      ⟨879, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_63 :
    b6rsm_02abb_odBoxOk 8
      ⟨895, 911, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_64 :
    b6rsm_02abb_odBoxOk 8
      ⟨911, 927, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_65 :
    b6rsm_02abb_odBoxOk 8
      ⟨927, 943, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_66 :
    b6rsm_02abb_odBoxOk 8
      ⟨943, 959, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_67 :
    b6rsm_02abb_odBoxOk 8
      ⟨959, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_68 :
    b6rsm_02abb_odBoxOk 8
      ⟨975, 991, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_69 :
    b6rsm_02abb_odBoxOk 8
      ⟨991, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_70 :
    b6rsm_02abb_odBoxOk 8
      ⟨1007, 1023, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_71 :
    b6rsm_02abb_odBoxOk 8
      ⟨1023, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_72 :
    b6rsm_02abb_odBoxOk 8
      ⟨1039, 1055, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_73 :
    b6rsm_02abb_odBoxOk 8
      ⟨1055, 1087, 64, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_74 :
    b6rsm_02abb_odBoxOk 8
      ⟨1087, 1119, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_75 :
    b6rsm_02abb_odBoxOk 8
      ⟨1119, 1151, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_76 :
    b6rsm_02abb_odBoxOk 8
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_77 :
    b6rsm_02abb_odBoxOk 8
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_78 :
    b6rsm_02abb_odBoxOk 8
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_79 :
    b6rsm_02abb_odBoxOk 8
      ⟨1247, 1279, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_80 :
    b6rsm_02abb_odBoxOk 8
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_81 :
    b6rsm_02abb_odBoxOk 8
      ⟨1311, 1343, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_82 :
    b6rsm_02abb_odBoxOk 8
      ⟨1343, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_83 :
    b6rsm_02abb_odBoxOk 8
      ⟨1375, 1407, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_84 :
    b6rsm_02abb_odBoxOk 8
      ⟨1407, 1439, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_85 :
    b6rsm_02abb_odBoxOk 8
      ⟨1439, 1471, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_86 :
    b6rsm_02abb_odBoxOk 8
      ⟨1471, 1535, 64, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_87 :
    b6rsm_02abb_odBoxOk 8
      ⟨1535, 1599, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_88 :
    b6rsm_02abb_odBoxOk 8
      ⟨1599, 1663, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_89 :
    b6rsm_02abb_odBoxOk 8
      ⟨1663, 1727, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_90 :
    b6rsm_02abb_odBoxOk 8
      ⟨1727, 1791, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_91 :
    b6rsm_02abb_odBoxOk 8
      ⟨1791, 1855, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_92 :
    b6rsm_02abb_odBoxOk 8
      ⟨1855, 1919, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_93 :
    b6rsm_02abb_odBoxOk 8
      ⟨1919, 1983, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_94 :
    b6rsm_02abb_odBoxOk 8
      ⟨1983, 2047, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_95 :
    b6rsm_02abb_odBoxOk 8
      ⟨2047, 2111, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_96 :
    b6rsm_02abb_odBoxOk 8
      ⟨2111, 2175, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_97 :
    b6rsm_02abb_odBoxOk 8
      ⟨2175, 2239, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_98 :
    b6rsm_02abb_odBoxOk 8
      ⟨2239, 2303, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_99 :
    b6rsm_02abb_odBoxOk 8
      ⟨2303, 2367, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_100 :
    b6rsm_02abb_odBoxOk 8
      ⟨2367, 2495, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_101 :
    b6rsm_02abb_odBoxOk 8
      ⟨2495, 2623, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_102 :
    b6rsm_02abb_odBoxOk 8
      ⟨2623, 2751, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_103 :
    b6rsm_02abb_odBoxOk 8
      ⟨2751, 2879, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_104 :
    b6rsm_02abb_odBoxOk 8
      ⟨5758, 5951, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_105 :
    b6rsm_02abb_odBoxOk 8
      ⟨5951, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 8
      48 1
      855 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 8
      48 1
      9 1 (b6rsm_02abb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_59 <|
  hr
private theorem b6rsm_02abb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 8
      48 1
      855 64 b6rsm_02abb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od8_105 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_02abb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 8
      48 1
      9 1 b6rsm_02abb_od8_boxes = true :=
  b6rsm_02abb_od8_ok_s0 <|
  b6rsm_02abb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
