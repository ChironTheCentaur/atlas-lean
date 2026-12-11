/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205aCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.51805]x[1.3945,1.395]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6s2_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_05a_od4_0 :
    b6s2_05a_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_1 :
    b6s2_05a_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_2 :
    b6s2_05a_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_3 :
    b6s2_05a_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_4 :
    b6s2_05a_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_5 :
    b6s2_05a_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_6 :
    b6s2_05a_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_7 :
    b6s2_05a_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_8 :
    b6s2_05a_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_9 :
    b6s2_05a_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_10 :
    b6s2_05a_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_11 :
    b6s2_05a_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_12 :
    b6s2_05a_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_13 :
    b6s2_05a_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_14 :
    b6s2_05a_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_15 :
    b6s2_05a_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_16 :
    b6s2_05a_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_17 :
    b6s2_05a_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_18 :
    b6s2_05a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_19 :
    b6s2_05a_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_20 :
    b6s2_05a_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_21 :
    b6s2_05a_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_22 :
    b6s2_05a_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_23 :
    b6s2_05a_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_24 :
    b6s2_05a_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_25 :
    b6s2_05a_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_26 :
    b6s2_05a_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_27 :
    b6s2_05a_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_28 :
    b6s2_05a_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_29 :
    b6s2_05a_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_30 :
    b6s2_05a_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_31 :
    b6s2_05a_odBoxOk 4
      ⟨795, 799, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_32 :
    b6s2_05a_odBoxOk 4
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_33 :
    b6s2_05a_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_34 :
    b6s2_05a_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_35 :
    b6s2_05a_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_36 :
    b6s2_05a_odBoxOk 4
      ⟨815, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_37 :
    b6s2_05a_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_38 :
    b6s2_05a_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_39 :
    b6s2_05a_odBoxOk 4
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_40 :
    b6s2_05a_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_41 :
    b6s2_05a_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_42 :
    b6s2_05a_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_43 :
    b6s2_05a_odBoxOk 4
      ⟨871, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_44 :
    b6s2_05a_odBoxOk 4
      ⟨879, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_45 :
    b6s2_05a_odBoxOk 4
      ⟨895, 911, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_46 :
    b6s2_05a_odBoxOk 4
      ⟨911, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_47 :
    b6s2_05a_odBoxOk 4
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_48 :
    b6s2_05a_odBoxOk 4
      ⟨943, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_49 :
    b6s2_05a_odBoxOk 4
      ⟨959, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_50 :
    b6s2_05a_odBoxOk 4
      ⟨975, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_51 :
    b6s2_05a_odBoxOk 4
      ⟨991, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_52 :
    b6s2_05a_odBoxOk 4
      ⟨1007, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_53 :
    b6s2_05a_odBoxOk 4
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_54 :
    b6s2_05a_odBoxOk 4
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_55 :
    b6s2_05a_odBoxOk 4
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_56 :
    b6s2_05a_odBoxOk 4
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_57 :
    b6s2_05a_odBoxOk 4
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_58 :
    b6s2_05a_odBoxOk 4
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_59 :
    b6s2_05a_odBoxOk 4
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_60 :
    b6s2_05a_odBoxOk 4
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_61 :
    b6s2_05a_odBoxOk 4
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_62 :
    b6s2_05a_odBoxOk 4
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_63 :
    b6s2_05a_odBoxOk 4
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_64 :
    b6s2_05a_odBoxOk 4
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_65 :
    b6s2_05a_odBoxOk 4
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_66 :
    b6s2_05a_odBoxOk 4
      ⟨1231, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_67 :
    b6s2_05a_odBoxOk 4
      ⟨1247, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_68 :
    b6s2_05a_odBoxOk 4
      ⟨1263, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_69 :
    b6s2_05a_odBoxOk 4
      ⟨1279, 1295, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_70 :
    b6s2_05a_odBoxOk 4
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_71 :
    b6s2_05a_odBoxOk 4
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_72 :
    b6s2_05a_odBoxOk 4
      ⟨1311, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_73 :
    b6s2_05a_odBoxOk 4
      ⟨1319, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_74 :
    b6s2_05a_odBoxOk 4
      ⟨1327, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_75 :
    b6s2_05a_odBoxOk 4
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_76 :
    b6s2_05a_odBoxOk 4
      ⟨1343, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_77 :
    b6s2_05a_odBoxOk 4
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_78 :
    b6s2_05a_odBoxOk 4
      ⟨1359, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_79 :
    b6s2_05a_odBoxOk 4
      ⟨1367, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_80 :
    b6s2_05a_odBoxOk 4
      ⟨1375, 1383, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_81 :
    b6s2_05a_odBoxOk 4
      ⟨1383, 1391, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_82 :
    b6s2_05a_odBoxOk 4
      ⟨1391, 1395, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_83 :
    b6s2_05a_odBoxOk 4
      ⟨1395, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_84 :
    b6s2_05a_odBoxOk 4
      ⟨1399, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_85 :
    b6s2_05a_odBoxOk 4
      ⟨1403, 1407, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_86 :
    b6s2_05a_odBoxOk 4
      ⟨1407, 1411, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_87 :
    b6s2_05a_odBoxOk 4
      ⟨1411, 1415, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_88 :
    b6s2_05a_odBoxOk 4
      ⟨1415, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_89 :
    b6s2_05a_odBoxOk 4
      ⟨1419, 1423, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_90 :
    b6s2_05a_odBoxOk 4
      ⟨1423, 1431, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_91 :
    b6s2_05a_odBoxOk 4
      ⟨1431, 1439, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_92 :
    b6s2_05a_odBoxOk 4
      ⟨1439, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_93 :
    b6s2_05a_odBoxOk 4
      ⟨1447, 1455, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_94 :
    b6s2_05a_odBoxOk 4
      ⟨1455, 1463, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_95 :
    b6s2_05a_odBoxOk 4
      ⟨1463, 1471, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_96 :
    b6s2_05a_odBoxOk 4
      ⟨1471, 1479, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_97 :
    b6s2_05a_odBoxOk 4
      ⟨1479, 1487, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_98 :
    b6s2_05a_odBoxOk 4
      ⟨1487, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_99 :
    b6s2_05a_odBoxOk 4
      ⟨1495, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_100 :
    b6s2_05a_odBoxOk 4
      ⟨1503, 1519, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_101 :
    b6s2_05a_odBoxOk 4
      ⟨1519, 1535, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_102 :
    b6s2_05a_odBoxOk 4
      ⟨1535, 1551, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_103 :
    b6s2_05a_odBoxOk 4
      ⟨1551, 1567, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_104 :
    b6s2_05a_odBoxOk 4
      ⟨1567, 1583, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_105 :
    b6s2_05a_odBoxOk 4
      ⟨1583, 1599, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_106 :
    b6s2_05a_odBoxOk 4
      ⟨1599, 1615, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_107 :
    b6s2_05a_odBoxOk 4
      ⟨1615, 1631, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_108 :
    b6s2_05a_odBoxOk 4
      ⟨1631, 1647, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_109 :
    b6s2_05a_odBoxOk 4
      ⟨1647, 1663, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_110 :
    b6s2_05a_odBoxOk 4
      ⟨1663, 1695, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_111 :
    b6s2_05a_odBoxOk 4
      ⟨1695, 1727, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_112 :
    b6s2_05a_odBoxOk 4
      ⟨1727, 1759, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_113 :
    b6s2_05a_odBoxOk 4
      ⟨1759, 1791, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_114 :
    b6s2_05a_odBoxOk 4
      ⟨1791, 1823, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_115 :
    b6s2_05a_odBoxOk 4
      ⟨1823, 1855, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_116 :
    b6s2_05a_odBoxOk 4
      ⟨1855, 1887, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_117 :
    b6s2_05a_odBoxOk 4
      ⟨1887, 1919, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_118 :
    b6s2_05a_odBoxOk 4
      ⟨1919, 1951, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_119 :
    b6s2_05a_odBoxOk 4
      ⟨1951, 1983, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_120 :
    b6s2_05a_odBoxOk 4
      ⟨1983, 2015, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_121 :
    b6s2_05a_odBoxOk 4
      ⟨2015, 2047, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_122 :
    b6s2_05a_odBoxOk 4
      ⟨2047, 2111, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_123 :
    b6s2_05a_odBoxOk 4
      ⟨2111, 2175, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_124 :
    b6s2_05a_odBoxOk 4
      ⟨2175, 2239, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_125 :
    b6s2_05a_odBoxOk 4
      ⟨2239, 2303, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_126 :
    b6s2_05a_odBoxOk 4
      ⟨2303, 2367, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_127 :
    b6s2_05a_odBoxOk 4
      ⟨2367, 2431, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_128 :
    b6s2_05a_odBoxOk 4
      ⟨2431, 2495, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_129 :
    b6s2_05a_odBoxOk 4
      ⟨2495, 2559, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_130 :
    b6s2_05a_odBoxOk 4
      ⟨2559, 2623, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_131 :
    b6s2_05a_odBoxOk 4
      ⟨2623, 2687, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_132 :
    b6s2_05a_odBoxOk 4
      ⟨2687, 2751, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_133 :
    b6s2_05a_odBoxOk 4
      ⟨2751, 2815, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_134 :
    b6s2_05a_odBoxOk 4
      ⟨2815, 2879, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_135 :
    b6s2_05a_odBoxOk 4
      ⟨2879, 2943, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_136 :
    b6s2_05a_odBoxOk 4
      ⟨2943, 3071, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_137 :
    b6s2_05a_odBoxOk 4
      ⟨3071, 3199, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_138 :
    b6s2_05a_odBoxOk 4
      ⟨3199, 3327, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_139 :
    b6s2_05a_odBoxOk 4
      ⟨3327, 3455, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_140 :
    b6s2_05a_odBoxOk 4
      ⟨3455, 3583, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_141 :
    b6s2_05a_odBoxOk 4
      ⟨3583, 3711, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_142 :
    b6s2_05a_odBoxOk 4
      ⟨3711, 3839, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_143 :
    b6s2_05a_odBoxOk 4
      ⟨3839, 3967, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_144 :
    b6s2_05a_odBoxOk 4
      ⟨3967, 4095, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_145 :
    b6s2_05a_odBoxOk 4
      ⟨4095, 4223, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_146 :
    b6s2_05a_odBoxOk 4
      ⟨4223, 4351, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_147 :
    b6s2_05a_odBoxOk 4
      ⟨4351, 4479, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_148 :
    b6s2_05a_odBoxOk 4
      ⟨4479, 4607, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_149 :
    b6s2_05a_odBoxOk 4
      ⟨4607, 4735, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_150 :
    b6s2_05a_odBoxOk 4
      ⟨4735, 4991, 128, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_151 :
    b6s2_05a_odBoxOk 4
      ⟨4991, 5247, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_152 :
    b6s2_05a_odBoxOk 4
      ⟨5247, 5503, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_153 :
    b6s2_05a_odBoxOk 4
      ⟨5503, 5759, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_154 :
    b6s2_05a_odBoxOk 4
      ⟨11518, 11903, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_155 :
    b6s2_05a_odBoxOk 4
      ⟨11903, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 4
      48 1
      1135 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 4
      48 1
      5 1 (b6s2_05a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_59 <|
  hr
private theorem b6s2_05a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 4
      48 1
      1983 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 4
      48 1
      1135 128 (b6s2_05a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_119 <|
  hr
private theorem b6s2_05a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 4
      48 1
      1983 128 b6s2_05a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_od4_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_05a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_pPos b6s2_05a_pNeg b6s2_05a_pPosCol b6s2_05a_pNegCol
      10354 10361 27890 27900 20000 4
      48 1
      5 1 b6s2_05a_od4_boxes = true :=
  b6s2_05a_od4_ok_s0 <|
  b6s2_05a_od4_ok_s1 <|
  b6s2_05a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
