/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS28Core

/-!
# Single Spin Chunk 0 for `[0.505700, 0.505850] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS28` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS28_sp2_0 :
    ltS28_boxOk 2 ⟨768, 769, 256, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_1 :
    ltS28_boxOk 2 ⟨769, 771, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_2 :
    ltS28_boxOk 2 ⟨771, 775, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_3 :
    ltS28_boxOk 2 ⟨775, 779, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_4 :
    ltS28_boxOk 2 ⟨779, 787, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_5 :
    ltS28_boxOk 2 ⟨787, 795, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_6 :
    ltS28_boxOk 2 ⟨795, 803, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_7 :
    ltS28_boxOk 2 ⟨803, 811, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_8 :
    ltS28_boxOk 2 ⟨811, 819, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_9 :
    ltS28_boxOk 2 ⟨819, 827, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_10 :
    ltS28_boxOk 2 ⟨827, 835, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_11 :
    ltS28_boxOk 2 ⟨835, 843, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_12 :
    ltS28_boxOk 2 ⟨843, 851, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_13 :
    ltS28_boxOk 2 ⟨851, 859, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_14 :
    ltS28_boxOk 2 ⟨859, 875, 256, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_15 :
    ltS28_boxOk 2 ⟨875, 891, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_16 :
    ltS28_boxOk 2 ⟨891, 907, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_17 :
    ltS28_boxOk 2 ⟨907, 923, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_18 :
    ltS28_boxOk 2 ⟨923, 939, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_19 :
    ltS28_boxOk 2 ⟨939, 955, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_20 :
    ltS28_boxOk 2 ⟨955, 971, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_21 :
    ltS28_boxOk 2 ⟨971, 987, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_22 :
    ltS28_boxOk 2 ⟨987, 1003, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_23 :
    ltS28_boxOk 2 ⟨1003, 1019, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_24 :
    ltS28_boxOk 2 ⟨1019, 1035, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_25 :
    ltS28_boxOk 2 ⟨1035, 1051, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_26 :
    ltS28_boxOk 2 ⟨1051, 1067, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_27 :
    ltS28_boxOk 2 ⟨1067, 1083, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_28 :
    ltS28_boxOk 2 ⟨1083, 1099, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_29 :
    ltS28_boxOk 2 ⟨1099, 1115, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_30 :
    ltS28_boxOk 2 ⟨1115, 1131, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_31 :
    ltS28_boxOk 2 ⟨1131, 1147, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_32 :
    ltS28_boxOk 2 ⟨1147, 1155, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_33 :
    ltS28_boxOk 2 ⟨1155, 1163, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_34 :
    ltS28_boxOk 2 ⟨1163, 1171, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_35 :
    ltS28_boxOk 2 ⟨1171, 1179, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_36 :
    ltS28_boxOk 2 ⟨1179, 1187, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_37 :
    ltS28_boxOk 2 ⟨1187, 1195, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_38 :
    ltS28_boxOk 2 ⟨1195, 1203, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_39 :
    ltS28_boxOk 2 ⟨1203, 1211, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_40 :
    ltS28_boxOk 2 ⟨1211, 1219, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_41 :
    ltS28_boxOk 2 ⟨1219, 1227, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_42 :
    ltS28_boxOk 2 ⟨1227, 1235, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_43 :
    ltS28_boxOk 2 ⟨1235, 1243, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_44 :
    ltS28_boxOk 2 ⟨1243, 1251, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_45 :
    ltS28_boxOk 2 ⟨1251, 1259, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_46 :
    ltS28_boxOk 2 ⟨1259, 1267, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_47 :
    ltS28_boxOk 2 ⟨1267, 1275, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_48 :
    ltS28_boxOk 2 ⟨1275, 1283, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_49 :
    ltS28_boxOk 2 ⟨1283, 1291, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_50 :
    ltS28_boxOk 2 ⟨1291, 1299, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_51 :
    ltS28_boxOk 2 ⟨1299, 1307, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_52 :
    ltS28_boxOk 2 ⟨1307, 1315, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_53 :
    ltS28_boxOk 2 ⟨1315, 1323, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_54 :
    ltS28_boxOk 2 ⟨1323, 1331, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_55 :
    ltS28_boxOk 2 ⟨1331, 1339, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_56 :
    ltS28_boxOk 2 ⟨1339, 1347, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_57 :
    ltS28_boxOk 2 ⟨1347, 1355, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_58 :
    ltS28_boxOk 2 ⟨1355, 1363, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_59 :
    ltS28_boxOk 2 ⟨1363, 1367, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_60 :
    ltS28_boxOk 2 ⟨1367, 1371, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_61 :
    ltS28_boxOk 2 ⟨1371, 1375, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_62 :
    ltS28_boxOk 2 ⟨1375, 1379, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_63 :
    ltS28_boxOk 2 ⟨1379, 1383, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_64 :
    ltS28_boxOk 2 ⟨1383, 1387, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_65 :
    ltS28_boxOk 2 ⟨1387, 1391, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_66 :
    ltS28_boxOk 2 ⟨1391, 1395, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_67 :
    ltS28_boxOk 2 ⟨1395, 1399, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_68 :
    ltS28_boxOk 2 ⟨1399, 1403, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_69 :
    ltS28_boxOk 2 ⟨1403, 1407, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_70 :
    ltS28_boxOk 2 ⟨1407, 1411, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_71 :
    ltS28_boxOk 2 ⟨1411, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_72 :
    ltS28_boxOk 2 ⟨1415, 1419, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_73 :
    ltS28_boxOk 2 ⟨1419, 1423, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_74 :
    ltS28_boxOk 2 ⟨1423, 1427, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_75 :
    ltS28_boxOk 2 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_76 :
    ltS28_boxOk 2 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_77 :
    ltS28_boxOk 2 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_78 :
    ltS28_boxOk 2 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_79 :
    ltS28_boxOk 2 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_80 :
    ltS28_boxOk 2 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_81 :
    ltS28_boxOk 2 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_82 :
    ltS28_boxOk 2 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_83 :
    ltS28_boxOk 2 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_84 :
    ltS28_boxOk 2 ⟨1445, 1447, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_85 :
    ltS28_boxOk 2 ⟨1447, 1449, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_86 :
    ltS28_boxOk 2 ⟨1449, 1451, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_87 :
    ltS28_boxOk 2 ⟨1451, 1453, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_88 :
    ltS28_boxOk 2 ⟨1453, 1455, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_89 :
    ltS28_boxOk 2 ⟨1455, 1456, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_90 :
    ltS28_boxOk 2 ⟨1456, 1457, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_91 :
    ltS28_boxOk 2 ⟨1457, 1458, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_92 :
    ltS28_boxOk 2 ⟨1458, 1459, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_93 :
    ltS28_boxOk 2 ⟨1459, 1460, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_94 :
    ltS28_boxOk 2 ⟨1460, 1461, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_95 :
    ltS28_boxOk 2 ⟨1461, 1462, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_96 :
    ltS28_boxOk 2 ⟨1462, 1463, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_97 :
    ltS28_boxOk 2 ⟨1463, 1464, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_98 :
    ltS28_boxOk 2 ⟨1464, 1465, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_99 :
    ltS28_boxOk 2 ⟨1465, 1466, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_100 :
    ltS28_boxOk 2 ⟨1466, 1467, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_101 :
    ltS28_boxOk 2 ⟨1467, 1468, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_102 :
    ltS28_boxOk 2 ⟨1468, 1469, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_103 :
    ltS28_boxOk 2 ⟨1469, 1470, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_104 :
    ltS28_boxOk 2 ⟨1470, 1471, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_105 :
    ltS28_boxOk 2 ⟨1471, 1472, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_106 :
    ltS28_boxOk 2 ⟨1472, 1473, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_107 :
    ltS28_boxOk 2 ⟨1473, 1474, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_108 :
    ltS28_boxOk 2 ⟨1474, 1475, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_109 :
    ltS28_boxOk 2 ⟨1475, 1476, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_110 :
    ltS28_boxOk 2 ⟨1476, 1477, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_111 :
    ltS28_boxOk 2 ⟨1477, 1478, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_112 :
    ltS28_boxOk 2 ⟨739, 740, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_113 :
    ltS28_boxOk 2 ⟨740, 741, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_114 :
    ltS28_boxOk 2 ⟨741, 742, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_115 :
    ltS28_boxOk 2 ⟨742, 743, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_116 :
    ltS28_boxOk 2 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_117 :
    ltS28_boxOk 2 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_118 :
    ltS28_boxOk 2 ⟨745, 746, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_119 :
    ltS28_boxOk 2 ⟨746, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_120 :
    ltS28_boxOk 2 ⟨747, 748, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_121 :
    ltS28_boxOk 2 ⟨748, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_122 :
    ltS28_boxOk 2 ⟨749, 750, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_123 :
    ltS28_boxOk 2 ⟨750, 751, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_124 :
    ltS28_boxOk 2 ⟨751, 752, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_125 :
    ltS28_boxOk 2 ⟨752, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_126 :
    ltS28_boxOk 2 ⟨753, 755, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_127 :
    ltS28_boxOk 2 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_128 :
    ltS28_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_129 :
    ltS28_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_130 :
    ltS28_boxOk 2 ⟨761, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_131 :
    ltS28_boxOk 2 ⟨763, 765, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_132 :
    ltS28_boxOk 2 ⟨765, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_133 :
    ltS28_boxOk 2 ⟨767, 769, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_134 :
    ltS28_boxOk 2 ⟨769, 771, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_135 :
    ltS28_boxOk 2 ⟨771, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_136 :
    ltS28_boxOk 2 ⟨773, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_137 :
    ltS28_boxOk 2 ⟨775, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_138 :
    ltS28_boxOk 2 ⟨777, 779, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_139 :
    ltS28_boxOk 2 ⟨779, 781, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_140 :
    ltS28_boxOk 2 ⟨781, 783, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_141 :
    ltS28_boxOk 2 ⟨783, 785, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_142 :
    ltS28_boxOk 2 ⟨785, 787, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_143 :
    ltS28_boxOk 2 ⟨787, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_144 :
    ltS28_boxOk 2 ⟨789, 791, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_145 :
    ltS28_boxOk 2 ⟨791, 795, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_146 :
    ltS28_boxOk 2 ⟨795, 799, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_147 :
    ltS28_boxOk 2 ⟨799, 803, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_148 :
    ltS28_boxOk 2 ⟨803, 807, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_149 :
    ltS28_boxOk 2 ⟨807, 811, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_150 :
    ltS28_boxOk 2 ⟨811, 815, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_151 :
    ltS28_boxOk 2 ⟨815, 819, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_152 :
    ltS28_boxOk 2 ⟨819, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_153 :
    ltS28_boxOk 2 ⟨823, 827, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_154 :
    ltS28_boxOk 2 ⟨827, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_155 :
    ltS28_boxOk 2 ⟨831, 835, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_156 :
    ltS28_boxOk 2 ⟨835, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_157 :
    ltS28_boxOk 2 ⟨839, 843, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_158 :
    ltS28_boxOk 2 ⟨843, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_159 :
    ltS28_boxOk 2 ⟨847, 851, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_160 :
    ltS28_boxOk 2 ⟨851, 855, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_161 :
    ltS28_boxOk 2 ⟨855, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_162 :
    ltS28_boxOk 2 ⟨859, 863, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_163 :
    ltS28_boxOk 2 ⟨863, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_164 :
    ltS28_boxOk 2 ⟨867, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_165 :
    ltS28_boxOk 2 ⟨871, 875, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_166 :
    ltS28_boxOk 2 ⟨875, 879, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_167 :
    ltS28_boxOk 2 ⟨879, 883, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_168 :
    ltS28_boxOk 2 ⟨883, 887, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_169 :
    ltS28_boxOk 2 ⟨887, 891, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_170 :
    ltS28_boxOk 2 ⟨891, 895, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_171 :
    ltS28_boxOk 2 ⟨895, 899, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_172 :
    ltS28_boxOk 2 ⟨899, 903, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_173 :
    ltS28_boxOk 2 ⟨903, 907, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_174 :
    ltS28_boxOk 2 ⟨907, 911, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_175 :
    ltS28_boxOk 2 ⟨911, 915, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_176 :
    ltS28_boxOk 2 ⟨915, 919, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_177 :
    ltS28_boxOk 2 ⟨919, 923, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_178 :
    ltS28_boxOk 2 ⟨923, 927, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_179 :
    ltS28_boxOk 2 ⟨927, 931, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_180 :
    ltS28_boxOk 2 ⟨931, 935, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_181 :
    ltS28_boxOk 2 ⟨935, 939, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_182 :
    ltS28_boxOk 2 ⟨939, 943, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_183 :
    ltS28_boxOk 2 ⟨943, 951, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_184 :
    ltS28_boxOk 2 ⟨951, 959, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_185 :
    ltS28_boxOk 2 ⟨959, 967, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_186 :
    ltS28_boxOk 2 ⟨967, 975, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_187 :
    ltS28_boxOk 2 ⟨975, 983, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_188 :
    ltS28_boxOk 2 ⟨983, 991, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_189 :
    ltS28_boxOk 2 ⟨991, 999, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_190 :
    ltS28_boxOk 2 ⟨999, 1007, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_191 :
    ltS28_boxOk 2 ⟨1007, 1015, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_192 :
    ltS28_boxOk 2 ⟨1015, 1023, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_193 :
    ltS28_boxOk 2 ⟨1023, 1031, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_194 :
    ltS28_boxOk 2 ⟨1031, 1039, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_195 :
    ltS28_boxOk 2 ⟨1039, 1047, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_196 :
    ltS28_boxOk 2 ⟨1047, 1055, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_197 :
    ltS28_boxOk 2 ⟨1055, 1063, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_198 :
    ltS28_boxOk 2 ⟨1063, 1071, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_199 :
    ltS28_boxOk 2 ⟨1071, 1079, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_200 :
    ltS28_boxOk 2 ⟨1079, 1087, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_201 :
    ltS28_boxOk 2 ⟨1087, 1095, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_202 :
    ltS28_boxOk 2 ⟨1095, 1103, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_203 :
    ltS28_boxOk 2 ⟨1103, 1111, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_204 :
    ltS28_boxOk 2 ⟨1111, 1119, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_205 :
    ltS28_boxOk 2 ⟨1119, 1127, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_206 :
    ltS28_boxOk 2 ⟨1127, 1135, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_207 :
    ltS28_boxOk 2 ⟨1135, 1143, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_208 :
    ltS28_boxOk 2 ⟨1143, 1151, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_209 :
    ltS28_boxOk 2 ⟨1151, 1159, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_210 :
    ltS28_boxOk 2 ⟨1159, 1167, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_211 :
    ltS28_boxOk 2 ⟨1167, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_212 :
    ltS28_boxOk 2 ⟨1175, 1183, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_213 :
    ltS28_boxOk 2 ⟨1183, 1191, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_214 :
    ltS28_boxOk 2 ⟨1191, 1195, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_215 :
    ltS28_boxOk 2 ⟨1195, 1199, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_216 :
    ltS28_boxOk 2 ⟨1199, 1203, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_217 :
    ltS28_boxOk 2 ⟨1203, 1207, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_218 :
    ltS28_boxOk 2 ⟨1207, 1211, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_219 :
    ltS28_boxOk 2 ⟨1211, 1215, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_220 :
    ltS28_boxOk 2 ⟨1215, 1219, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_221 :
    ltS28_boxOk 2 ⟨1219, 1223, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_222 :
    ltS28_boxOk 2 ⟨1223, 1227, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_223 :
    ltS28_boxOk 2 ⟨1227, 1231, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_224 :
    ltS28_boxOk 2 ⟨1231, 1235, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_225 :
    ltS28_boxOk 2 ⟨1235, 1239, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_226 :
    ltS28_boxOk 2 ⟨1239, 1243, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_227 :
    ltS28_boxOk 2 ⟨1243, 1247, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_228 :
    ltS28_boxOk 2 ⟨1247, 1251, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_229 :
    ltS28_boxOk 2 ⟨1251, 1255, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_230 :
    ltS28_boxOk 2 ⟨1255, 1259, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_231 :
    ltS28_boxOk 2 ⟨1259, 1263, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_232 :
    ltS28_boxOk 2 ⟨1263, 1267, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_233 :
    ltS28_boxOk 2 ⟨1267, 1271, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_234 :
    ltS28_boxOk 2 ⟨1271, 1275, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_235 :
    ltS28_boxOk 2 ⟨1275, 1279, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_236 :
    ltS28_boxOk 2 ⟨1279, 1283, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_237 :
    ltS28_boxOk 2 ⟨1283, 1287, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_238 :
    ltS28_boxOk 2 ⟨1287, 1291, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_239 :
    ltS28_boxOk 2 ⟨1291, 1295, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_240 :
    ltS28_boxOk 2 ⟨1295, 1299, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_241 :
    ltS28_boxOk 2 ⟨1299, 1303, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_242 :
    ltS28_boxOk 2 ⟨1303, 1307, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_243 :
    ltS28_boxOk 2 ⟨1307, 1311, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_244 :
    ltS28_boxOk 2 ⟨1311, 1315, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_245 :
    ltS28_boxOk 2 ⟨1315, 1319, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_246 :
    ltS28_boxOk 2 ⟨1319, 1323, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_247 :
    ltS28_boxOk 2 ⟨1323, 1327, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_248 :
    ltS28_boxOk 2 ⟨1327, 1331, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_249 :
    ltS28_boxOk 2 ⟨1331, 1335, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_250 :
    ltS28_boxOk 2 ⟨1335, 1339, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_251 :
    ltS28_boxOk 2 ⟨1339, 1343, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_252 :
    ltS28_boxOk 2 ⟨1343, 1347, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_253 :
    ltS28_boxOk 2 ⟨1347, 1351, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_254 :
    ltS28_boxOk 2 ⟨1351, 1355, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_255 :
    ltS28_boxOk 2 ⟨1355, 1359, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_256 :
    ltS28_boxOk 2 ⟨1359, 1363, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_257 :
    ltS28_boxOk 2 ⟨1363, 1367, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_258 :
    ltS28_boxOk 2 ⟨1367, 1371, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_259 :
    ltS28_boxOk 2 ⟨1371, 1375, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_260 :
    ltS28_boxOk 2 ⟨1375, 1379, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_261 :
    ltS28_boxOk 2 ⟨1379, 1383, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_262 :
    ltS28_boxOk 2 ⟨1383, 1387, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_263 :
    ltS28_boxOk 2 ⟨1387, 1391, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_264 :
    ltS28_boxOk 2 ⟨1391, 1395, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_265 :
    ltS28_boxOk 2 ⟨1395, 1399, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_266 :
    ltS28_boxOk 2 ⟨1399, 1403, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_267 :
    ltS28_boxOk 2 ⟨1403, 1407, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_268 :
    ltS28_boxOk 2 ⟨1407, 1411, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_269 :
    ltS28_boxOk 2 ⟨1411, 1415, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_270 :
    ltS28_boxOk 2 ⟨1415, 1419, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_271 :
    ltS28_boxOk 2 ⟨1419, 1423, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_272 :
    ltS28_boxOk 2 ⟨1423, 1427, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_273 :
    ltS28_boxOk 2 ⟨1427, 1431, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_274 :
    ltS28_boxOk 2 ⟨1431, 1435, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_275 :
    ltS28_boxOk 2 ⟨1435, 1439, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_276 :
    ltS28_boxOk 2 ⟨1439, 1443, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_277 :
    ltS28_boxOk 2 ⟨1443, 1447, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_278 :
    ltS28_boxOk 2 ⟨1447, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_279 :
    ltS28_boxOk 2 ⟨1451, 1455, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_280 :
    ltS28_boxOk 2 ⟨1455, 1459, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_281 :
    ltS28_boxOk 2 ⟨1459, 1463, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_282 :
    ltS28_boxOk 2 ⟨1463, 1467, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_283 :
    ltS28_boxOk 2 ⟨1467, 1471, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_284 :
    ltS28_boxOk 2 ⟨1471, 1475, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_285 :
    ltS28_boxOk 2 ⟨1475, 1479, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_286 :
    ltS28_boxOk 2 ⟨1479, 1483, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_287 :
    ltS28_boxOk 2 ⟨1483, 1491, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_288 :
    ltS28_boxOk 2 ⟨1491, 1499, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_289 :
    ltS28_boxOk 2 ⟨1499, 1507, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_290 :
    ltS28_boxOk 2 ⟨1507, 1515, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_291 :
    ltS28_boxOk 2 ⟨1515, 1523, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_292 :
    ltS28_boxOk 2 ⟨1523, 1531, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_293 :
    ltS28_boxOk 2 ⟨1531, 1539, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_294 :
    ltS28_boxOk 2 ⟨1539, 1547, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_295 :
    ltS28_boxOk 2 ⟨1547, 1555, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_296 :
    ltS28_boxOk 2 ⟨1555, 1563, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_297 :
    ltS28_boxOk 2 ⟨1563, 1571, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_298 :
    ltS28_boxOk 2 ⟨1571, 1579, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_299 :
    ltS28_boxOk 2 ⟨1579, 1587, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_300 :
    ltS28_boxOk 2 ⟨1587, 1595, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_301 :
    ltS28_boxOk 2 ⟨1595, 1603, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_302 :
    ltS28_boxOk 2 ⟨1603, 1611, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_303 :
    ltS28_boxOk 2 ⟨1611, 1619, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_304 :
    ltS28_boxOk 2 ⟨1619, 1627, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_305 :
    ltS28_boxOk 2 ⟨1627, 1635, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_306 :
    ltS28_boxOk 2 ⟨1635, 1643, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_307 :
    ltS28_boxOk 2 ⟨1643, 1651, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_308 :
    ltS28_boxOk 2 ⟨1651, 1659, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_309 :
    ltS28_boxOk 2 ⟨1659, 1667, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_310 :
    ltS28_boxOk 2 ⟨1667, 1683, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_311 :
    ltS28_boxOk 2 ⟨1683, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_312 :
    ltS28_boxOk 2 ⟨1699, 1715, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_313 :
    ltS28_boxOk 2 ⟨1715, 1731, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_314 :
    ltS28_boxOk 2 ⟨1731, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_315 :
    ltS28_boxOk 2 ⟨1747, 1763, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_316 :
    ltS28_boxOk 2 ⟨1763, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_317 :
    ltS28_boxOk 2 ⟨1779, 1795, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_318 :
    ltS28_boxOk 2 ⟨1795, 1811, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_319 :
    ltS28_boxOk 2 ⟨1811, 1827, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_320 :
    ltS28_boxOk 2 ⟨1827, 1843, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_321 :
    ltS28_boxOk 2 ⟨1843, 1859, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_322 :
    ltS28_boxOk 2 ⟨1859, 1875, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_323 :
    ltS28_boxOk 2 ⟨1875, 1891, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_324 :
    ltS28_boxOk 2 ⟨1891, 1907, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_325 :
    ltS28_boxOk 2 ⟨1907, 1923, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_326 :
    ltS28_boxOk 2 ⟨1923, 1939, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_327 :
    ltS28_boxOk 2 ⟨1939, 1955, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_328 :
    ltS28_boxOk 2 ⟨1955, 1971, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_329 :
    ltS28_boxOk 2 ⟨1971, 1987, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_330 :
    ltS28_boxOk 2 ⟨1987, 2003, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_331 :
    ltS28_boxOk 2 ⟨2003, 2019, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_332 :
    ltS28_boxOk 2 ⟨2019, 2035, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_333 :
    ltS28_boxOk 2 ⟨2035, 2067, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_334 :
    ltS28_boxOk 2 ⟨2067, 2099, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_335 :
    ltS28_boxOk 2 ⟨2099, 2131, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_336 :
    ltS28_boxOk 2 ⟨2131, 2163, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_337 :
    ltS28_boxOk 2 ⟨2163, 2195, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_338 :
    ltS28_boxOk 2 ⟨2195, 2227, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_339 :
    ltS28_boxOk 2 ⟨2227, 2259, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_340 :
    ltS28_boxOk 2 ⟨2259, 2291, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_341 :
    ltS28_boxOk 2 ⟨2291, 2323, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_342 :
    ltS28_boxOk 2 ⟨2323, 2355, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_343 :
    ltS28_boxOk 2 ⟨2355, 2387, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_344 :
    ltS28_boxOk 2 ⟨2387, 2419, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_345 :
    ltS28_boxOk 2 ⟨2419, 2451, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_346 :
    ltS28_boxOk 2 ⟨2451, 2483, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_347 :
    ltS28_boxOk 2 ⟨2483, 2515, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_348 :
    ltS28_boxOk 2 ⟨2515, 2547, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_349 :
    ltS28_boxOk 2 ⟨2547, 2579, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_350 :
    ltS28_boxOk 2 ⟨2579, 2611, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_351 :
    ltS28_boxOk 2 ⟨2611, 2643, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_352 :
    ltS28_boxOk 2 ⟨2643, 2675, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_353 :
    ltS28_boxOk 2 ⟨2675, 2707, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_354 :
    ltS28_boxOk 2 ⟨2707, 2739, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_355 :
    ltS28_boxOk 2 ⟨2739, 2771, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_356 :
    ltS28_boxOk 2 ⟨2771, 2835, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_357 :
    ltS28_boxOk 2 ⟨2835, 2899, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_358 :
    ltS28_boxOk 2 ⟨2899, 2963, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_359 :
    ltS28_boxOk 2 ⟨2963, 3027, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_360 :
    ltS28_boxOk 2 ⟨3027, 3091, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_361 :
    ltS28_boxOk 2 ⟨3091, 3155, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_362 :
    ltS28_boxOk 2 ⟨3155, 3219, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_363 :
    ltS28_boxOk 2 ⟨3219, 3283, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_364 :
    ltS28_boxOk 2 ⟨3283, 3347, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_365 :
    ltS28_boxOk 2 ⟨3347, 3411, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_366 :
    ltS28_boxOk 2 ⟨3411, 3475, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_367 :
    ltS28_boxOk 2 ⟨3475, 3539, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_368 :
    ltS28_boxOk 2 ⟨3539, 3603, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_369 :
    ltS28_boxOk 2 ⟨3603, 3667, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_370 :
    ltS28_boxOk 2 ⟨3667, 3731, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_371 :
    ltS28_boxOk 2 ⟨3731, 3795, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_372 :
    ltS28_boxOk 2 ⟨3795, 3859, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_373 :
    ltS28_boxOk 2 ⟨3859, 3923, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_374 :
    ltS28_boxOk 2 ⟨3923, 3987, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_375 :
    ltS28_boxOk 2 ⟨3987, 4051, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_376 :
    ltS28_boxOk 2 ⟨4051, 4115, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_377 :
    ltS28_boxOk 2 ⟨4115, 4179, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_378 :
    ltS28_boxOk 2 ⟨4179, 4307, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_379 :
    ltS28_boxOk 2 ⟨4307, 4435, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_380 :
    ltS28_boxOk 2 ⟨4435, 4563, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_381 :
    ltS28_boxOk 2 ⟨4563, 4691, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_382 :
    ltS28_boxOk 2 ⟨4691, 4819, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_383 :
    ltS28_boxOk 2 ⟨4819, 4947, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_384 :
    ltS28_boxOk 2 ⟨4947, 5075, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_385 :
    ltS28_boxOk 2 ⟨5075, 5203, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_386 :
    ltS28_boxOk 2 ⟨5203, 5331, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_387 :
    ltS28_boxOk 2 ⟨5331, 5459, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_388 :
    ltS28_boxOk 2 ⟨5459, 5587, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_389 :
    ltS28_boxOk 2 ⟨5587, 5715, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_390 :
    ltS28_boxOk 2 ⟨5715, 5843, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_391 :
    ltS28_boxOk 2 ⟨5843, 5971, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_392 :
    ltS28_boxOk 2 ⟨5971, 6099, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_393 :
    ltS28_boxOk 2 ⟨6099, 6227, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_394 :
    ltS28_boxOk 2 ⟨6227, 6355, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_395 :
    ltS28_boxOk 2 ⟨6355, 6483, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_396 :
    ltS28_boxOk 2 ⟨6483, 6611, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_397 :
    ltS28_boxOk 2 ⟨6611, 6739, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_398 :
    ltS28_boxOk 2 ⟨6739, 6867, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_399 :
    ltS28_boxOk 2 ⟨6867, 7123, 128, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_400 :
    ltS28_boxOk 2 ⟨7123, 7379, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_401 :
    ltS28_boxOk 2 ⟨14758, 15059, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_402 :
    ltS28_boxOk 2 ⟨15059, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      1367 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      3 1 (ltS28_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_59 <|
  hr
private theorem ltS28_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      747 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      1367 256 (ltS28_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_119 <|
  hr
private theorem ltS28_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      931 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      747 128 (ltS28_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_179 <|
  hr
private theorem ltS28_sp2_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      1295 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      931 128 (ltS28_sp2_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_239 <|
  hr
private theorem ltS28_sp2_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      1587 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      1295 128 (ltS28_sp2_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_299 <|
  hr
private theorem ltS28_sp2_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      3027 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      1587 128 (ltS28_sp2_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_359 <|
  hr
private theorem ltS28_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      3027 128 ltS28_sp2_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp2_402 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS28_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      2 60 1
      3 1 ltS28_sp2_boxes = true :=
  ltS28_sp2_ok_s0 <|
  ltS28_sp2_ok_s1 <|
  ltS28_sp2_ok_s2 <|
  ltS28_sp2_ok_s3 <|
  ltS28_sp2_ok_s4 <|
  ltS28_sp2_ok_s5 <|
  ltS28_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
