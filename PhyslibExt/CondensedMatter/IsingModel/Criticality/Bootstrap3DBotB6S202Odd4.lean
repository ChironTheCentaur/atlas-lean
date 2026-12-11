/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S202Core

/-!
# Mixed Odd Chunk 4 for `[0.517,0.5177]x[1.395,1.3955]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6s2_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_02_od4_0 :
    b6s2_02_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_1 :
    b6s2_02_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_2 :
    b6s2_02_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_3 :
    b6s2_02_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_4 :
    b6s2_02_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_5 :
    b6s2_02_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_6 :
    b6s2_02_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_7 :
    b6s2_02_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_8 :
    b6s2_02_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_9 :
    b6s2_02_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_10 :
    b6s2_02_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_11 :
    b6s2_02_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_12 :
    b6s2_02_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_13 :
    b6s2_02_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_14 :
    b6s2_02_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_15 :
    b6s2_02_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_16 :
    b6s2_02_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_17 :
    b6s2_02_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_18 :
    b6s2_02_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_19 :
    b6s2_02_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_20 :
    b6s2_02_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_21 :
    b6s2_02_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_22 :
    b6s2_02_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_23 :
    b6s2_02_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_24 :
    b6s2_02_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_25 :
    b6s2_02_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_26 :
    b6s2_02_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_27 :
    b6s2_02_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_28 :
    b6s2_02_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_29 :
    b6s2_02_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_30 :
    b6s2_02_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_31 :
    b6s2_02_odBoxOk 4
      ⟨795, 799, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_32 :
    b6s2_02_odBoxOk 4
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_33 :
    b6s2_02_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_34 :
    b6s2_02_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_35 :
    b6s2_02_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_36 :
    b6s2_02_odBoxOk 4
      ⟨815, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_37 :
    b6s2_02_odBoxOk 4
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_38 :
    b6s2_02_odBoxOk 4
      ⟨831, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_39 :
    b6s2_02_odBoxOk 4
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_40 :
    b6s2_02_odBoxOk 4
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_41 :
    b6s2_02_odBoxOk 4
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_42 :
    b6s2_02_odBoxOk 4
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_43 :
    b6s2_02_odBoxOk 4
      ⟨871, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_44 :
    b6s2_02_odBoxOk 4
      ⟨879, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_45 :
    b6s2_02_odBoxOk 4
      ⟨895, 911, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_46 :
    b6s2_02_odBoxOk 4
      ⟨911, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_47 :
    b6s2_02_odBoxOk 4
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_48 :
    b6s2_02_odBoxOk 4
      ⟨943, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_49 :
    b6s2_02_odBoxOk 4
      ⟨959, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_50 :
    b6s2_02_odBoxOk 4
      ⟨975, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_51 :
    b6s2_02_odBoxOk 4
      ⟨991, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_52 :
    b6s2_02_odBoxOk 4
      ⟨1007, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_53 :
    b6s2_02_odBoxOk 4
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_54 :
    b6s2_02_odBoxOk 4
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_55 :
    b6s2_02_odBoxOk 4
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_56 :
    b6s2_02_odBoxOk 4
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_57 :
    b6s2_02_odBoxOk 4
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_58 :
    b6s2_02_odBoxOk 4
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_59 :
    b6s2_02_odBoxOk 4
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_60 :
    b6s2_02_odBoxOk 4
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_61 :
    b6s2_02_odBoxOk 4
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_62 :
    b6s2_02_odBoxOk 4
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_63 :
    b6s2_02_odBoxOk 4
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_64 :
    b6s2_02_odBoxOk 4
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_65 :
    b6s2_02_odBoxOk 4
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_66 :
    b6s2_02_odBoxOk 4
      ⟨1231, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_67 :
    b6s2_02_odBoxOk 4
      ⟨1247, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_68 :
    b6s2_02_odBoxOk 4
      ⟨1263, 1279, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_69 :
    b6s2_02_odBoxOk 4
      ⟨1279, 1295, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_70 :
    b6s2_02_odBoxOk 4
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_71 :
    b6s2_02_odBoxOk 4
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_72 :
    b6s2_02_odBoxOk 4
      ⟨1311, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_73 :
    b6s2_02_odBoxOk 4
      ⟨1319, 1327, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_74 :
    b6s2_02_odBoxOk 4
      ⟨1327, 1335, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_75 :
    b6s2_02_odBoxOk 4
      ⟨1335, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_76 :
    b6s2_02_odBoxOk 4
      ⟨1343, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_77 :
    b6s2_02_odBoxOk 4
      ⟨1351, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_78 :
    b6s2_02_odBoxOk 4
      ⟨1359, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_79 :
    b6s2_02_odBoxOk 4
      ⟨1367, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_80 :
    b6s2_02_odBoxOk 4
      ⟨1375, 1383, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_81 :
    b6s2_02_odBoxOk 4
      ⟨1383, 1391, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_82 :
    b6s2_02_odBoxOk 4
      ⟨1391, 1395, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_83 :
    b6s2_02_odBoxOk 4
      ⟨1395, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_84 :
    b6s2_02_odBoxOk 4
      ⟨1399, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_85 :
    b6s2_02_odBoxOk 4
      ⟨1403, 1407, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_86 :
    b6s2_02_odBoxOk 4
      ⟨1407, 1411, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_87 :
    b6s2_02_odBoxOk 4
      ⟨1411, 1415, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_88 :
    b6s2_02_odBoxOk 4
      ⟨1415, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_89 :
    b6s2_02_odBoxOk 4
      ⟨1419, 1427, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_90 :
    b6s2_02_odBoxOk 4
      ⟨1427, 1435, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_91 :
    b6s2_02_odBoxOk 4
      ⟨1435, 1443, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_92 :
    b6s2_02_odBoxOk 4
      ⟨1443, 1451, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_93 :
    b6s2_02_odBoxOk 4
      ⟨1451, 1459, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_94 :
    b6s2_02_odBoxOk 4
      ⟨1459, 1467, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_95 :
    b6s2_02_odBoxOk 4
      ⟨1467, 1475, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_96 :
    b6s2_02_odBoxOk 4
      ⟨1475, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_97 :
    b6s2_02_odBoxOk 4
      ⟨1483, 1491, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_98 :
    b6s2_02_odBoxOk 4
      ⟨1491, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_99 :
    b6s2_02_odBoxOk 4
      ⟨1499, 1515, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_100 :
    b6s2_02_odBoxOk 4
      ⟨1515, 1531, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_101 :
    b6s2_02_odBoxOk 4
      ⟨1531, 1547, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_102 :
    b6s2_02_odBoxOk 4
      ⟨1547, 1563, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_103 :
    b6s2_02_odBoxOk 4
      ⟨1563, 1579, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_104 :
    b6s2_02_odBoxOk 4
      ⟨1579, 1595, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_105 :
    b6s2_02_odBoxOk 4
      ⟨1595, 1611, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_106 :
    b6s2_02_odBoxOk 4
      ⟨1611, 1627, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_107 :
    b6s2_02_odBoxOk 4
      ⟨1627, 1643, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_108 :
    b6s2_02_odBoxOk 4
      ⟨1643, 1659, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_109 :
    b6s2_02_odBoxOk 4
      ⟨1659, 1691, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_110 :
    b6s2_02_odBoxOk 4
      ⟨1691, 1723, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_111 :
    b6s2_02_odBoxOk 4
      ⟨1723, 1755, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_112 :
    b6s2_02_odBoxOk 4
      ⟨1755, 1787, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_113 :
    b6s2_02_odBoxOk 4
      ⟨1787, 1819, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_114 :
    b6s2_02_odBoxOk 4
      ⟨1819, 1851, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_115 :
    b6s2_02_odBoxOk 4
      ⟨1851, 1883, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_116 :
    b6s2_02_odBoxOk 4
      ⟨1883, 1915, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_117 :
    b6s2_02_odBoxOk 4
      ⟨1915, 1947, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_118 :
    b6s2_02_odBoxOk 4
      ⟨1947, 1979, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_119 :
    b6s2_02_odBoxOk 4
      ⟨1979, 2011, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_120 :
    b6s2_02_odBoxOk 4
      ⟨2011, 2043, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_121 :
    b6s2_02_odBoxOk 4
      ⟨2043, 2107, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_122 :
    b6s2_02_odBoxOk 4
      ⟨2107, 2171, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_123 :
    b6s2_02_odBoxOk 4
      ⟨2171, 2235, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_124 :
    b6s2_02_odBoxOk 4
      ⟨2235, 2299, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_125 :
    b6s2_02_odBoxOk 4
      ⟨2299, 2363, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_126 :
    b6s2_02_odBoxOk 4
      ⟨2363, 2427, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_127 :
    b6s2_02_odBoxOk 4
      ⟨2427, 2491, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_128 :
    b6s2_02_odBoxOk 4
      ⟨2491, 2555, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_129 :
    b6s2_02_odBoxOk 4
      ⟨2555, 2619, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_130 :
    b6s2_02_odBoxOk 4
      ⟨2619, 2683, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_131 :
    b6s2_02_odBoxOk 4
      ⟨2683, 2747, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_132 :
    b6s2_02_odBoxOk 4
      ⟨2747, 2811, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_133 :
    b6s2_02_odBoxOk 4
      ⟨2811, 2875, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_134 :
    b6s2_02_odBoxOk 4
      ⟨2875, 2939, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_135 :
    b6s2_02_odBoxOk 4
      ⟨2939, 3067, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_136 :
    b6s2_02_odBoxOk 4
      ⟨3067, 3195, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_137 :
    b6s2_02_odBoxOk 4
      ⟨3195, 3323, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_138 :
    b6s2_02_odBoxOk 4
      ⟨3323, 3451, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_139 :
    b6s2_02_odBoxOk 4
      ⟨3451, 3579, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_140 :
    b6s2_02_odBoxOk 4
      ⟨3579, 3707, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_141 :
    b6s2_02_odBoxOk 4
      ⟨3707, 3835, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_142 :
    b6s2_02_odBoxOk 4
      ⟨3835, 3963, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_143 :
    b6s2_02_odBoxOk 4
      ⟨3963, 4091, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_144 :
    b6s2_02_odBoxOk 4
      ⟨4091, 4219, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_145 :
    b6s2_02_odBoxOk 4
      ⟨4219, 4347, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_146 :
    b6s2_02_odBoxOk 4
      ⟨4347, 4475, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_147 :
    b6s2_02_odBoxOk 4
      ⟨4475, 4603, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_148 :
    b6s2_02_odBoxOk 4
      ⟨4603, 4731, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_149 :
    b6s2_02_odBoxOk 4
      ⟨4731, 4859, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_150 :
    b6s2_02_odBoxOk 4
      ⟨4859, 5115, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_151 :
    b6s2_02_odBoxOk 4
      ⟨5115, 5371, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_152 :
    b6s2_02_odBoxOk 4
      ⟨5371, 5627, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_153 :
    b6s2_02_odBoxOk 4
      ⟨5627, 5883, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_154 :
    b6s2_02_odBoxOk 4
      ⟨5883, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 4
      48 1
      1135 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 4
      48 1
      5 1 (b6s2_02_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_59 <|
  hr
private theorem b6s2_02_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 4
      48 1
      2011 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 4
      48 1
      1135 128 (b6s2_02_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_119 <|
  hr
private theorem b6s2_02_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 4
      48 1
      2011 128 b6s2_02_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od4_154 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_02_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 4
      48 1
      5 1 b6s2_02_od4_boxes = true :=
  b6s2_02_od4_ok_s0 <|
  b6s2_02_od4_ok_s1 <|
  b6s2_02_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
