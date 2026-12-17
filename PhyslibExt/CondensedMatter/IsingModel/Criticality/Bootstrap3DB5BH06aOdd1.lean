/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06aCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.51805]x[1.389875,1.390688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5bh_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_06a_od1_0 :
    b5bh_06a_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_1 :
    b5bh_06a_odBoxOk 1
      ⟨257, 259, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_2 :
    b5bh_06a_odBoxOk 1
      ⟨259, 263, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_3 :
    b5bh_06a_odBoxOk 1
      ⟨263, 271, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_4 :
    b5bh_06a_odBoxOk 1
      ⟨271, 287, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_5 :
    b5bh_06a_odBoxOk 1
      ⟨287, 303, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_6 :
    b5bh_06a_odBoxOk 1
      ⟨303, 319, 128, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_7 :
    b5bh_06a_odBoxOk 1
      ⟨319, 335, 128, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_8 :
    b5bh_06a_odBoxOk 1
      ⟨335, 351, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_9 :
    b5bh_06a_odBoxOk 1
      ⟨351, 367, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_10 :
    b5bh_06a_odBoxOk 1
      ⟨367, 383, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_11 :
    b5bh_06a_odBoxOk 1
      ⟨383, 399, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_12 :
    b5bh_06a_odBoxOk 1
      ⟨399, 415, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_13 :
    b5bh_06a_odBoxOk 1
      ⟨415, 431, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_14 :
    b5bh_06a_odBoxOk 1
      ⟨431, 447, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_15 :
    b5bh_06a_odBoxOk 1
      ⟨447, 463, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_16 :
    b5bh_06a_odBoxOk 1
      ⟨463, 479, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_17 :
    b5bh_06a_odBoxOk 1
      ⟨479, 495, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_18 :
    b5bh_06a_odBoxOk 1
      ⟨495, 511, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_19 :
    b5bh_06a_odBoxOk 1
      ⟨511, 527, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_20 :
    b5bh_06a_odBoxOk 1
      ⟨527, 543, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_21 :
    b5bh_06a_odBoxOk 1
      ⟨543, 559, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_22 :
    b5bh_06a_odBoxOk 1
      ⟨559, 575, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_23 :
    b5bh_06a_odBoxOk 1
      ⟨575, 591, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_24 :
    b5bh_06a_odBoxOk 1
      ⟨591, 607, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_25 :
    b5bh_06a_odBoxOk 1
      ⟨607, 623, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_26 :
    b5bh_06a_odBoxOk 1
      ⟨623, 639, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_27 :
    b5bh_06a_odBoxOk 1
      ⟨639, 655, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_28 :
    b5bh_06a_odBoxOk 1
      ⟨655, 671, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_29 :
    b5bh_06a_odBoxOk 1
      ⟨671, 687, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_30 :
    b5bh_06a_odBoxOk 1
      ⟨687, 703, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_31 :
    b5bh_06a_odBoxOk 1
      ⟨703, 719, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_32 :
    b5bh_06a_odBoxOk 1
      ⟨719, 735, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_33 :
    b5bh_06a_odBoxOk 1
      ⟨735, 751, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_34 :
    b5bh_06a_odBoxOk 1
      ⟨751, 767, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_35 :
    b5bh_06a_odBoxOk 1
      ⟨767, 783, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_36 :
    b5bh_06a_odBoxOk 1
      ⟨783, 799, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_37 :
    b5bh_06a_odBoxOk 1
      ⟨799, 815, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_38 :
    b5bh_06a_odBoxOk 1
      ⟨815, 831, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_39 :
    b5bh_06a_odBoxOk 1
      ⟨831, 847, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_40 :
    b5bh_06a_odBoxOk 1
      ⟨847, 863, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_41 :
    b5bh_06a_odBoxOk 1
      ⟨863, 879, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_42 :
    b5bh_06a_odBoxOk 1
      ⟨879, 895, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_43 :
    b5bh_06a_odBoxOk 1
      ⟨895, 911, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_44 :
    b5bh_06a_odBoxOk 1
      ⟨911, 927, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_45 :
    b5bh_06a_odBoxOk 1
      ⟨927, 943, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_46 :
    b5bh_06a_odBoxOk 1
      ⟨943, 959, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_47 :
    b5bh_06a_odBoxOk 1
      ⟨959, 975, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_48 :
    b5bh_06a_odBoxOk 1
      ⟨975, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_49 :
    b5bh_06a_odBoxOk 1
      ⟨991, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_50 :
    b5bh_06a_odBoxOk 1
      ⟨1007, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_51 :
    b5bh_06a_odBoxOk 1
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_52 :
    b5bh_06a_odBoxOk 1
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_53 :
    b5bh_06a_odBoxOk 1
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_54 :
    b5bh_06a_odBoxOk 1
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_55 :
    b5bh_06a_odBoxOk 1
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_56 :
    b5bh_06a_odBoxOk 1
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_57 :
    b5bh_06a_odBoxOk 1
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_58 :
    b5bh_06a_odBoxOk 1
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_59 :
    b5bh_06a_odBoxOk 1
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_60 :
    b5bh_06a_odBoxOk 1
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_61 :
    b5bh_06a_odBoxOk 1
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_62 :
    b5bh_06a_odBoxOk 1
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_63 :
    b5bh_06a_odBoxOk 1
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_64 :
    b5bh_06a_odBoxOk 1
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_65 :
    b5bh_06a_odBoxOk 1
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_66 :
    b5bh_06a_odBoxOk 1
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_67 :
    b5bh_06a_odBoxOk 1
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_68 :
    b5bh_06a_odBoxOk 1
      ⟨1295, 1311, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_69 :
    b5bh_06a_odBoxOk 1
      ⟨1311, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_70 :
    b5bh_06a_odBoxOk 1
      ⟨1327, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_71 :
    b5bh_06a_odBoxOk 1
      ⟨1343, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_72 :
    b5bh_06a_odBoxOk 1
      ⟨1359, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_73 :
    b5bh_06a_odBoxOk 1
      ⟨1375, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_74 :
    b5bh_06a_odBoxOk 1
      ⟨1391, 1407, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_75 :
    b5bh_06a_odBoxOk 1
      ⟨1407, 1423, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_76 :
    b5bh_06a_odBoxOk 1
      ⟨1423, 1439, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_77 :
    b5bh_06a_odBoxOk 1
      ⟨1439, 1455, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_78 :
    b5bh_06a_odBoxOk 1
      ⟨1455, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_79 :
    b5bh_06a_odBoxOk 1
      ⟨1471, 1487, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_80 :
    b5bh_06a_odBoxOk 1
      ⟨1487, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_81 :
    b5bh_06a_odBoxOk 1
      ⟨1503, 1519, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_82 :
    b5bh_06a_odBoxOk 1
      ⟨1519, 1535, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_83 :
    b5bh_06a_odBoxOk 1
      ⟨1535, 1551, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_84 :
    b5bh_06a_odBoxOk 1
      ⟨1551, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_85 :
    b5bh_06a_odBoxOk 1
      ⟨1567, 1583, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_86 :
    b5bh_06a_odBoxOk 1
      ⟨1583, 1599, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_87 :
    b5bh_06a_odBoxOk 1
      ⟨1599, 1615, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_88 :
    b5bh_06a_odBoxOk 1
      ⟨1615, 1647, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_89 :
    b5bh_06a_odBoxOk 1
      ⟨1647, 1679, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_90 :
    b5bh_06a_odBoxOk 1
      ⟨1679, 1711, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_91 :
    b5bh_06a_odBoxOk 1
      ⟨1711, 1743, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_92 :
    b5bh_06a_odBoxOk 1
      ⟨1743, 1775, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_93 :
    b5bh_06a_odBoxOk 1
      ⟨1775, 1807, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_94 :
    b5bh_06a_odBoxOk 1
      ⟨1807, 1839, 128, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_95 :
    b5bh_06a_odBoxOk 1
      ⟨1839, 1871, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_96 :
    b5bh_06a_odBoxOk 1
      ⟨1871, 1903, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_97 :
    b5bh_06a_odBoxOk 1
      ⟨1903, 1935, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_98 :
    b5bh_06a_odBoxOk 1
      ⟨1935, 1999, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_99 :
    b5bh_06a_odBoxOk 1
      ⟨1999, 2063, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_100 :
    b5bh_06a_odBoxOk 1
      ⟨2063, 2127, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_101 :
    b5bh_06a_odBoxOk 1
      ⟨2127, 2191, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_102 :
    b5bh_06a_odBoxOk 1
      ⟨2191, 2255, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_103 :
    b5bh_06a_odBoxOk 1
      ⟨2255, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_104 :
    b5bh_06a_odBoxOk 1
      ⟨2319, 2383, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_105 :
    b5bh_06a_odBoxOk 1
      ⟨2383, 2447, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_106 :
    b5bh_06a_odBoxOk 1
      ⟨2447, 2511, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_107 :
    b5bh_06a_odBoxOk 1
      ⟨2511, 2575, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_108 :
    b5bh_06a_odBoxOk 1
      ⟨2575, 2703, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_109 :
    b5bh_06a_odBoxOk 1
      ⟨2703, 2831, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_110 :
    b5bh_06a_odBoxOk 1
      ⟨2831, 2959, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_111 :
    b5bh_06a_odBoxOk 1
      ⟨2959, 3087, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_112 :
    b5bh_06a_odBoxOk 1
      ⟨3087, 3215, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_113 :
    b5bh_06a_odBoxOk 1
      ⟨3215, 3343, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_114 :
    b5bh_06a_odBoxOk 1
      ⟨3343, 3471, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_115 :
    b5bh_06a_odBoxOk 1
      ⟨3471, 3599, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_116 :
    b5bh_06a_odBoxOk 1
      ⟨3599, 3727, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_117 :
    b5bh_06a_odBoxOk 1
      ⟨3727, 3983, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_118 :
    b5bh_06a_odBoxOk 1
      ⟨3983, 4239, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_119 :
    b5bh_06a_odBoxOk 1
      ⟨4239, 4495, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_120 :
    b5bh_06a_odBoxOk 1
      ⟨4495, 4751, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_121 :
    b5bh_06a_odBoxOk 1
      ⟨4751, 5007, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_122 :
    b5bh_06a_odBoxOk 1
      ⟨5007, 5263, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_123 :
    b5bh_06a_odBoxOk 1
      ⟨5263, 5519, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_124 :
    b5bh_06a_odBoxOk 1
      ⟨5519, 5775, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_125 :
    b5bh_06a_odBoxOk 1
      ⟨5775, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 1
      48 1
      1167 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 1
      48 1
      2 1 (b5bh_06a_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_59 <|
  hr
private theorem b5bh_06a_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 1
      48 1
      4495 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 1
      48 1
      1167 128 (b5bh_06a_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_119 <|
  hr
private theorem b5bh_06a_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 1
      48 1
      4495 128 b5bh_06a_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od1_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_06a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 1
      48 1
      2 1 b5bh_06a_od1_boxes = true :=
  b5bh_06a_od1_ok_s0 <|
  b5bh_06a_od1_ok_s1 <|
  b5bh_06a_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
