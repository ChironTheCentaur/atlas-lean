/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01bbCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.38775,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5bm_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01bb_od1_0 :
    b5bm_01bb_odBoxOk 1
      ⟨256, 257, 128, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_1 :
    b5bm_01bb_odBoxOk 1
      ⟨257, 259, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_2 :
    b5bm_01bb_odBoxOk 1
      ⟨259, 263, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_3 :
    b5bm_01bb_odBoxOk 1
      ⟨263, 271, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_4 :
    b5bm_01bb_odBoxOk 1
      ⟨271, 287, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_5 :
    b5bm_01bb_odBoxOk 1
      ⟨287, 303, 128, 46, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_6 :
    b5bm_01bb_odBoxOk 1
      ⟨303, 319, 128, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_7 :
    b5bm_01bb_odBoxOk 1
      ⟨319, 335, 128, 46, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_8 :
    b5bm_01bb_odBoxOk 1
      ⟨335, 351, 128, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_9 :
    b5bm_01bb_odBoxOk 1
      ⟨351, 367, 128, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_10 :
    b5bm_01bb_odBoxOk 1
      ⟨367, 383, 128, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_11 :
    b5bm_01bb_odBoxOk 1
      ⟨383, 399, 128, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_12 :
    b5bm_01bb_odBoxOk 1
      ⟨399, 415, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_13 :
    b5bm_01bb_odBoxOk 1
      ⟨415, 431, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_14 :
    b5bm_01bb_odBoxOk 1
      ⟨431, 447, 128, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_15 :
    b5bm_01bb_odBoxOk 1
      ⟨447, 463, 128, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_16 :
    b5bm_01bb_odBoxOk 1
      ⟨463, 479, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_17 :
    b5bm_01bb_odBoxOk 1
      ⟨479, 495, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_18 :
    b5bm_01bb_odBoxOk 1
      ⟨495, 511, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_19 :
    b5bm_01bb_odBoxOk 1
      ⟨511, 527, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_20 :
    b5bm_01bb_odBoxOk 1
      ⟨527, 543, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_21 :
    b5bm_01bb_odBoxOk 1
      ⟨543, 559, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_22 :
    b5bm_01bb_odBoxOk 1
      ⟨559, 575, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_23 :
    b5bm_01bb_odBoxOk 1
      ⟨575, 591, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_24 :
    b5bm_01bb_odBoxOk 1
      ⟨591, 607, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_25 :
    b5bm_01bb_odBoxOk 1
      ⟨607, 623, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_26 :
    b5bm_01bb_odBoxOk 1
      ⟨623, 639, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_27 :
    b5bm_01bb_odBoxOk 1
      ⟨639, 655, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_28 :
    b5bm_01bb_odBoxOk 1
      ⟨655, 671, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_29 :
    b5bm_01bb_odBoxOk 1
      ⟨671, 687, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_30 :
    b5bm_01bb_odBoxOk 1
      ⟨687, 703, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_31 :
    b5bm_01bb_odBoxOk 1
      ⟨703, 719, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_32 :
    b5bm_01bb_odBoxOk 1
      ⟨719, 735, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_33 :
    b5bm_01bb_odBoxOk 1
      ⟨735, 751, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_34 :
    b5bm_01bb_odBoxOk 1
      ⟨751, 767, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_35 :
    b5bm_01bb_odBoxOk 1
      ⟨767, 783, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_36 :
    b5bm_01bb_odBoxOk 1
      ⟨783, 799, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_37 :
    b5bm_01bb_odBoxOk 1
      ⟨799, 815, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_38 :
    b5bm_01bb_odBoxOk 1
      ⟨815, 831, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_39 :
    b5bm_01bb_odBoxOk 1
      ⟨831, 847, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_40 :
    b5bm_01bb_odBoxOk 1
      ⟨847, 863, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_41 :
    b5bm_01bb_odBoxOk 1
      ⟨863, 879, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_42 :
    b5bm_01bb_odBoxOk 1
      ⟨879, 895, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_43 :
    b5bm_01bb_odBoxOk 1
      ⟨895, 911, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_44 :
    b5bm_01bb_odBoxOk 1
      ⟨911, 927, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_45 :
    b5bm_01bb_odBoxOk 1
      ⟨927, 943, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_46 :
    b5bm_01bb_odBoxOk 1
      ⟨943, 959, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_47 :
    b5bm_01bb_odBoxOk 1
      ⟨959, 975, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_48 :
    b5bm_01bb_odBoxOk 1
      ⟨975, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_49 :
    b5bm_01bb_odBoxOk 1
      ⟨991, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_50 :
    b5bm_01bb_odBoxOk 1
      ⟨1007, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_51 :
    b5bm_01bb_odBoxOk 1
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_52 :
    b5bm_01bb_odBoxOk 1
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_53 :
    b5bm_01bb_odBoxOk 1
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_54 :
    b5bm_01bb_odBoxOk 1
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_55 :
    b5bm_01bb_odBoxOk 1
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_56 :
    b5bm_01bb_odBoxOk 1
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_57 :
    b5bm_01bb_odBoxOk 1
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_58 :
    b5bm_01bb_odBoxOk 1
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_59 :
    b5bm_01bb_odBoxOk 1
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_60 :
    b5bm_01bb_odBoxOk 1
      ⟨1167, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_61 :
    b5bm_01bb_odBoxOk 1
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_62 :
    b5bm_01bb_odBoxOk 1
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_63 :
    b5bm_01bb_odBoxOk 1
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_64 :
    b5bm_01bb_odBoxOk 1
      ⟨1231, 1247, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_65 :
    b5bm_01bb_odBoxOk 1
      ⟨1247, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_66 :
    b5bm_01bb_odBoxOk 1
      ⟨1255, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_67 :
    b5bm_01bb_odBoxOk 1
      ⟨1263, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_68 :
    b5bm_01bb_odBoxOk 1
      ⟨1271, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_69 :
    b5bm_01bb_odBoxOk 1
      ⟨1279, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_70 :
    b5bm_01bb_odBoxOk 1
      ⟨1287, 1295, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_71 :
    b5bm_01bb_odBoxOk 1
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_72 :
    b5bm_01bb_odBoxOk 1
      ⟨1303, 1311, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_73 :
    b5bm_01bb_odBoxOk 1
      ⟨1311, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_74 :
    b5bm_01bb_odBoxOk 1
      ⟨1319, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_75 :
    b5bm_01bb_odBoxOk 1
      ⟨1327, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_76 :
    b5bm_01bb_odBoxOk 1
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_77 :
    b5bm_01bb_odBoxOk 1
      ⟨1343, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_78 :
    b5bm_01bb_odBoxOk 1
      ⟨1351, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_79 :
    b5bm_01bb_odBoxOk 1
      ⟨1359, 1367, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_80 :
    b5bm_01bb_odBoxOk 1
      ⟨1367, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_81 :
    b5bm_01bb_odBoxOk 1
      ⟨1375, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_82 :
    b5bm_01bb_odBoxOk 1
      ⟨1383, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_83 :
    b5bm_01bb_odBoxOk 1
      ⟨1391, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_84 :
    b5bm_01bb_odBoxOk 1
      ⟨1399, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_85 :
    b5bm_01bb_odBoxOk 1
      ⟨1407, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_86 :
    b5bm_01bb_odBoxOk 1
      ⟨1415, 1431, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_87 :
    b5bm_01bb_odBoxOk 1
      ⟨1431, 1447, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_88 :
    b5bm_01bb_odBoxOk 1
      ⟨1447, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_89 :
    b5bm_01bb_odBoxOk 1
      ⟨1463, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_90 :
    b5bm_01bb_odBoxOk 1
      ⟨1479, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_91 :
    b5bm_01bb_odBoxOk 1
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_92 :
    b5bm_01bb_odBoxOk 1
      ⟨1511, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_93 :
    b5bm_01bb_odBoxOk 1
      ⟨1527, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_94 :
    b5bm_01bb_odBoxOk 1
      ⟨1543, 1559, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_95 :
    b5bm_01bb_odBoxOk 1
      ⟨1559, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_96 :
    b5bm_01bb_odBoxOk 1
      ⟨1575, 1591, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_97 :
    b5bm_01bb_odBoxOk 1
      ⟨1591, 1623, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_98 :
    b5bm_01bb_odBoxOk 1
      ⟨1623, 1655, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_99 :
    b5bm_01bb_odBoxOk 1
      ⟨1655, 1687, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_100 :
    b5bm_01bb_odBoxOk 1
      ⟨1687, 1719, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_101 :
    b5bm_01bb_odBoxOk 1
      ⟨1719, 1751, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_102 :
    b5bm_01bb_odBoxOk 1
      ⟨1751, 1783, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_103 :
    b5bm_01bb_odBoxOk 1
      ⟨1783, 1815, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_104 :
    b5bm_01bb_odBoxOk 1
      ⟨1815, 1847, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_105 :
    b5bm_01bb_odBoxOk 1
      ⟨1847, 1879, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_106 :
    b5bm_01bb_odBoxOk 1
      ⟨1879, 1911, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_107 :
    b5bm_01bb_odBoxOk 1
      ⟨1911, 1943, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_108 :
    b5bm_01bb_odBoxOk 1
      ⟨1943, 2007, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_109 :
    b5bm_01bb_odBoxOk 1
      ⟨2007, 2071, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_110 :
    b5bm_01bb_odBoxOk 1
      ⟨2071, 2135, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_111 :
    b5bm_01bb_odBoxOk 1
      ⟨2135, 2199, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_112 :
    b5bm_01bb_odBoxOk 1
      ⟨2199, 2263, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_113 :
    b5bm_01bb_odBoxOk 1
      ⟨2263, 2327, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_114 :
    b5bm_01bb_odBoxOk 1
      ⟨2327, 2391, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_115 :
    b5bm_01bb_odBoxOk 1
      ⟨2391, 2455, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_116 :
    b5bm_01bb_odBoxOk 1
      ⟨2455, 2519, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_117 :
    b5bm_01bb_odBoxOk 1
      ⟨2519, 2583, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_118 :
    b5bm_01bb_odBoxOk 1
      ⟨2583, 2711, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_119 :
    b5bm_01bb_odBoxOk 1
      ⟨2711, 2839, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_120 :
    b5bm_01bb_odBoxOk 1
      ⟨2839, 2967, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_121 :
    b5bm_01bb_odBoxOk 1
      ⟨2967, 3095, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_122 :
    b5bm_01bb_odBoxOk 1
      ⟨3095, 3223, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_123 :
    b5bm_01bb_odBoxOk 1
      ⟨3223, 3351, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_124 :
    b5bm_01bb_odBoxOk 1
      ⟨3351, 3479, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_125 :
    b5bm_01bb_odBoxOk 1
      ⟨3479, 3607, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_126 :
    b5bm_01bb_odBoxOk 1
      ⟨3607, 3735, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_127 :
    b5bm_01bb_odBoxOk 1
      ⟨3735, 3863, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_128 :
    b5bm_01bb_odBoxOk 1
      ⟨3863, 4119, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_129 :
    b5bm_01bb_odBoxOk 1
      ⟨4119, 4375, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_130 :
    b5bm_01bb_odBoxOk 1
      ⟨4375, 4631, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_131 :
    b5bm_01bb_odBoxOk 1
      ⟨4631, 4887, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_132 :
    b5bm_01bb_odBoxOk 1
      ⟨4887, 5143, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_133 :
    b5bm_01bb_odBoxOk 1
      ⟨5143, 5399, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_134 :
    b5bm_01bb_odBoxOk 1
      ⟨5399, 5655, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_135 :
    b5bm_01bb_odBoxOk 1
      ⟨11310, 11799, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_136 :
    b5bm_01bb_odBoxOk 1
      ⟨11799, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 1
      48 1
      1167 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 1
      48 1
      2 1 (b5bm_01bb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_59 <|
  hr
private theorem b5bm_01bb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 1
      48 1
      2839 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 1
      48 1
      1167 128 (b5bm_01bb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_119 <|
  hr
private theorem b5bm_01bb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 1
      48 1
      2839 128 b5bm_01bb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od1_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01bb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 1
      48 1
      2 1 b5bm_01bb_od1_boxes = true :=
  b5bm_01bb_od1_ok_s0 <|
  b5bm_01bb_od1_ok_s1 <|
  b5bm_01bb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
