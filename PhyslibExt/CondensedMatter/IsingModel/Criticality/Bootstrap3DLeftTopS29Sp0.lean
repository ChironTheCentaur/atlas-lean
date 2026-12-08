/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS29Core

/-!
# Single Spin Chunk 0 for `[0.505850, 0.505940] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS29` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS29_sp2_0 :
    ltS29_boxOk 2 ⟨768, 769, 256, 29, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_1 :
    ltS29_boxOk 2 ⟨769, 771, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_2 :
    ltS29_boxOk 2 ⟨771, 775, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_3 :
    ltS29_boxOk 2 ⟨775, 779, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_4 :
    ltS29_boxOk 2 ⟨779, 787, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_5 :
    ltS29_boxOk 2 ⟨787, 795, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_6 :
    ltS29_boxOk 2 ⟨795, 803, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_7 :
    ltS29_boxOk 2 ⟨803, 811, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_8 :
    ltS29_boxOk 2 ⟨811, 819, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_9 :
    ltS29_boxOk 2 ⟨819, 827, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_10 :
    ltS29_boxOk 2 ⟨827, 835, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_11 :
    ltS29_boxOk 2 ⟨835, 843, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_12 :
    ltS29_boxOk 2 ⟨843, 851, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_13 :
    ltS29_boxOk 2 ⟨851, 859, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_14 :
    ltS29_boxOk 2 ⟨859, 875, 256, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_15 :
    ltS29_boxOk 2 ⟨875, 891, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_16 :
    ltS29_boxOk 2 ⟨891, 907, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_17 :
    ltS29_boxOk 2 ⟨907, 923, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_18 :
    ltS29_boxOk 2 ⟨923, 939, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_19 :
    ltS29_boxOk 2 ⟨939, 955, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_20 :
    ltS29_boxOk 2 ⟨955, 971, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_21 :
    ltS29_boxOk 2 ⟨971, 987, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_22 :
    ltS29_boxOk 2 ⟨987, 1003, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_23 :
    ltS29_boxOk 2 ⟨1003, 1019, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_24 :
    ltS29_boxOk 2 ⟨1019, 1035, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_25 :
    ltS29_boxOk 2 ⟨1035, 1051, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_26 :
    ltS29_boxOk 2 ⟨1051, 1067, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_27 :
    ltS29_boxOk 2 ⟨1067, 1083, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_28 :
    ltS29_boxOk 2 ⟨1083, 1099, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_29 :
    ltS29_boxOk 2 ⟨1099, 1115, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_30 :
    ltS29_boxOk 2 ⟨1115, 1131, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_31 :
    ltS29_boxOk 2 ⟨1131, 1147, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_32 :
    ltS29_boxOk 2 ⟨1147, 1155, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_33 :
    ltS29_boxOk 2 ⟨1155, 1163, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_34 :
    ltS29_boxOk 2 ⟨1163, 1171, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_35 :
    ltS29_boxOk 2 ⟨1171, 1179, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_36 :
    ltS29_boxOk 2 ⟨1179, 1187, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_37 :
    ltS29_boxOk 2 ⟨1187, 1195, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_38 :
    ltS29_boxOk 2 ⟨1195, 1203, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_39 :
    ltS29_boxOk 2 ⟨1203, 1211, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_40 :
    ltS29_boxOk 2 ⟨1211, 1219, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_41 :
    ltS29_boxOk 2 ⟨1219, 1227, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_42 :
    ltS29_boxOk 2 ⟨1227, 1235, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_43 :
    ltS29_boxOk 2 ⟨1235, 1243, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_44 :
    ltS29_boxOk 2 ⟨1243, 1251, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_45 :
    ltS29_boxOk 2 ⟨1251, 1259, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_46 :
    ltS29_boxOk 2 ⟨1259, 1267, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_47 :
    ltS29_boxOk 2 ⟨1267, 1275, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_48 :
    ltS29_boxOk 2 ⟨1275, 1283, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_49 :
    ltS29_boxOk 2 ⟨1283, 1291, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_50 :
    ltS29_boxOk 2 ⟨1291, 1299, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_51 :
    ltS29_boxOk 2 ⟨1299, 1307, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_52 :
    ltS29_boxOk 2 ⟨1307, 1315, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_53 :
    ltS29_boxOk 2 ⟨1315, 1323, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_54 :
    ltS29_boxOk 2 ⟨1323, 1331, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_55 :
    ltS29_boxOk 2 ⟨1331, 1339, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_56 :
    ltS29_boxOk 2 ⟨1339, 1347, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_57 :
    ltS29_boxOk 2 ⟨1347, 1355, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_58 :
    ltS29_boxOk 2 ⟨1355, 1363, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_59 :
    ltS29_boxOk 2 ⟨1363, 1367, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_60 :
    ltS29_boxOk 2 ⟨1367, 1371, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_61 :
    ltS29_boxOk 2 ⟨1371, 1375, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_62 :
    ltS29_boxOk 2 ⟨1375, 1379, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_63 :
    ltS29_boxOk 2 ⟨1379, 1383, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_64 :
    ltS29_boxOk 2 ⟨1383, 1387, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_65 :
    ltS29_boxOk 2 ⟨1387, 1391, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_66 :
    ltS29_boxOk 2 ⟨1391, 1395, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_67 :
    ltS29_boxOk 2 ⟨1395, 1399, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_68 :
    ltS29_boxOk 2 ⟨1399, 1403, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_69 :
    ltS29_boxOk 2 ⟨1403, 1407, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_70 :
    ltS29_boxOk 2 ⟨1407, 1411, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_71 :
    ltS29_boxOk 2 ⟨1411, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_72 :
    ltS29_boxOk 2 ⟨1415, 1419, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_73 :
    ltS29_boxOk 2 ⟨1419, 1423, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_74 :
    ltS29_boxOk 2 ⟨1423, 1427, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_75 :
    ltS29_boxOk 2 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_76 :
    ltS29_boxOk 2 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_77 :
    ltS29_boxOk 2 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_78 :
    ltS29_boxOk 2 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_79 :
    ltS29_boxOk 2 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_80 :
    ltS29_boxOk 2 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_81 :
    ltS29_boxOk 2 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_82 :
    ltS29_boxOk 2 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_83 :
    ltS29_boxOk 2 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_84 :
    ltS29_boxOk 2 ⟨1445, 1447, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_85 :
    ltS29_boxOk 2 ⟨1447, 1449, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_86 :
    ltS29_boxOk 2 ⟨1449, 1451, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_87 :
    ltS29_boxOk 2 ⟨1451, 1453, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_88 :
    ltS29_boxOk 2 ⟨1453, 1454, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_89 :
    ltS29_boxOk 2 ⟨1454, 1455, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_90 :
    ltS29_boxOk 2 ⟨1455, 1456, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_91 :
    ltS29_boxOk 2 ⟨1456, 1457, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_92 :
    ltS29_boxOk 2 ⟨1457, 1458, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_93 :
    ltS29_boxOk 2 ⟨1458, 1459, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_94 :
    ltS29_boxOk 2 ⟨1459, 1460, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_95 :
    ltS29_boxOk 2 ⟨1460, 1461, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_96 :
    ltS29_boxOk 2 ⟨1461, 1462, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_97 :
    ltS29_boxOk 2 ⟨1462, 1463, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_98 :
    ltS29_boxOk 2 ⟨1463, 1464, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_99 :
    ltS29_boxOk 2 ⟨1464, 1465, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_100 :
    ltS29_boxOk 2 ⟨1465, 1466, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_101 :
    ltS29_boxOk 2 ⟨1466, 1467, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_102 :
    ltS29_boxOk 2 ⟨1467, 1468, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_103 :
    ltS29_boxOk 2 ⟨1468, 1469, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_104 :
    ltS29_boxOk 2 ⟨1469, 1470, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_105 :
    ltS29_boxOk 2 ⟨1470, 1471, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_106 :
    ltS29_boxOk 2 ⟨1471, 1472, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_107 :
    ltS29_boxOk 2 ⟨1472, 1473, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_108 :
    ltS29_boxOk 2 ⟨1473, 1474, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_109 :
    ltS29_boxOk 2 ⟨1474, 1475, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_110 :
    ltS29_boxOk 2 ⟨1475, 1476, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_111 :
    ltS29_boxOk 2 ⟨1476, 1477, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_112 :
    ltS29_boxOk 2 ⟨1477, 1478, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_113 :
    ltS29_boxOk 2 ⟨1478, 1479, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_114 :
    ltS29_boxOk 2 ⟨1479, 1481, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_115 :
    ltS29_boxOk 2 ⟨1481, 1483, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_116 :
    ltS29_boxOk 2 ⟨1483, 1485, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_117 :
    ltS29_boxOk 2 ⟨1485, 1487, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_118 :
    ltS29_boxOk 2 ⟨1487, 1489, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_119 :
    ltS29_boxOk 2 ⟨1489, 1491, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_120 :
    ltS29_boxOk 2 ⟨1491, 1493, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_121 :
    ltS29_boxOk 2 ⟨1493, 1495, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_122 :
    ltS29_boxOk 2 ⟨1495, 1497, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_123 :
    ltS29_boxOk 2 ⟨1497, 1499, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_124 :
    ltS29_boxOk 2 ⟨1499, 1501, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_125 :
    ltS29_boxOk 2 ⟨1501, 1503, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_126 :
    ltS29_boxOk 2 ⟨1503, 1505, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_127 :
    ltS29_boxOk 2 ⟨1505, 1509, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_128 :
    ltS29_boxOk 2 ⟨1509, 1513, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_129 :
    ltS29_boxOk 2 ⟨1513, 1517, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_130 :
    ltS29_boxOk 2 ⟨1517, 1521, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_131 :
    ltS29_boxOk 2 ⟨1521, 1525, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_132 :
    ltS29_boxOk 2 ⟨1525, 1529, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_133 :
    ltS29_boxOk 2 ⟨1529, 1533, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_134 :
    ltS29_boxOk 2 ⟨1533, 1537, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_135 :
    ltS29_boxOk 2 ⟨1537, 1541, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_136 :
    ltS29_boxOk 2 ⟨1541, 1545, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_137 :
    ltS29_boxOk 2 ⟨1545, 1549, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_138 :
    ltS29_boxOk 2 ⟨1549, 1553, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_139 :
    ltS29_boxOk 2 ⟨1553, 1557, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_140 :
    ltS29_boxOk 2 ⟨1557, 1561, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_141 :
    ltS29_boxOk 2 ⟨1561, 1565, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_142 :
    ltS29_boxOk 2 ⟨1565, 1569, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_143 :
    ltS29_boxOk 2 ⟨1569, 1573, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_144 :
    ltS29_boxOk 2 ⟨1573, 1577, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_145 :
    ltS29_boxOk 2 ⟨1577, 1581, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_146 :
    ltS29_boxOk 2 ⟨1581, 1589, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_147 :
    ltS29_boxOk 2 ⟨1589, 1597, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_148 :
    ltS29_boxOk 2 ⟨1597, 1605, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_149 :
    ltS29_boxOk 2 ⟨1605, 1613, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_150 :
    ltS29_boxOk 2 ⟨1613, 1621, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_151 :
    ltS29_boxOk 2 ⟨1621, 1629, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_152 :
    ltS29_boxOk 2 ⟨1629, 1637, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_153 :
    ltS29_boxOk 2 ⟨1637, 1645, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_154 :
    ltS29_boxOk 2 ⟨1645, 1653, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_155 :
    ltS29_boxOk 2 ⟨1653, 1661, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_156 :
    ltS29_boxOk 2 ⟨1661, 1669, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_157 :
    ltS29_boxOk 2 ⟨1669, 1677, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_158 :
    ltS29_boxOk 2 ⟨1677, 1685, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_159 :
    ltS29_boxOk 2 ⟨1685, 1693, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_160 :
    ltS29_boxOk 2 ⟨1693, 1701, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_161 :
    ltS29_boxOk 2 ⟨1701, 1709, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_162 :
    ltS29_boxOk 2 ⟨1709, 1717, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_163 :
    ltS29_boxOk 2 ⟨1717, 1725, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_164 :
    ltS29_boxOk 2 ⟨1725, 1733, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_165 :
    ltS29_boxOk 2 ⟨1733, 1741, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_166 :
    ltS29_boxOk 2 ⟨1741, 1749, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_167 :
    ltS29_boxOk 2 ⟨1749, 1757, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_168 :
    ltS29_boxOk 2 ⟨1757, 1765, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_169 :
    ltS29_boxOk 2 ⟨1765, 1773, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_170 :
    ltS29_boxOk 2 ⟨1773, 1781, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_171 :
    ltS29_boxOk 2 ⟨1781, 1789, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_172 :
    ltS29_boxOk 2 ⟨1789, 1797, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_173 :
    ltS29_boxOk 2 ⟨1797, 1805, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_174 :
    ltS29_boxOk 2 ⟨1805, 1813, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_175 :
    ltS29_boxOk 2 ⟨1813, 1821, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_176 :
    ltS29_boxOk 2 ⟨1821, 1829, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_177 :
    ltS29_boxOk 2 ⟨1829, 1837, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_178 :
    ltS29_boxOk 2 ⟨1837, 1845, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_179 :
    ltS29_boxOk 2 ⟨1845, 1853, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_180 :
    ltS29_boxOk 2 ⟨1853, 1861, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_181 :
    ltS29_boxOk 2 ⟨1861, 1869, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_182 :
    ltS29_boxOk 2 ⟨1869, 1877, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_183 :
    ltS29_boxOk 2 ⟨1877, 1885, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_184 :
    ltS29_boxOk 2 ⟨1885, 1893, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_185 :
    ltS29_boxOk 2 ⟨1893, 1909, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_186 :
    ltS29_boxOk 2 ⟨1909, 1925, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_187 :
    ltS29_boxOk 2 ⟨1925, 1941, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_188 :
    ltS29_boxOk 2 ⟨1941, 1957, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_189 :
    ltS29_boxOk 2 ⟨1957, 1973, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_190 :
    ltS29_boxOk 2 ⟨1973, 1989, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_191 :
    ltS29_boxOk 2 ⟨1989, 2005, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_192 :
    ltS29_boxOk 2 ⟨2005, 2021, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_193 :
    ltS29_boxOk 2 ⟨2021, 2037, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_194 :
    ltS29_boxOk 2 ⟨2037, 2053, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_195 :
    ltS29_boxOk 2 ⟨2053, 2069, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_196 :
    ltS29_boxOk 2 ⟨2069, 2085, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_197 :
    ltS29_boxOk 2 ⟨2085, 2101, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_198 :
    ltS29_boxOk 2 ⟨2101, 2117, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_199 :
    ltS29_boxOk 2 ⟨2117, 2133, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_200 :
    ltS29_boxOk 2 ⟨2133, 2149, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_201 :
    ltS29_boxOk 2 ⟨2149, 2165, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_202 :
    ltS29_boxOk 2 ⟨2165, 2181, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_203 :
    ltS29_boxOk 2 ⟨2181, 2197, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_204 :
    ltS29_boxOk 2 ⟨2197, 2213, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_205 :
    ltS29_boxOk 2 ⟨2213, 2229, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_206 :
    ltS29_boxOk 2 ⟨2229, 2245, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_207 :
    ltS29_boxOk 2 ⟨2245, 2261, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_208 :
    ltS29_boxOk 2 ⟨2261, 2277, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_209 :
    ltS29_boxOk 2 ⟨2277, 2293, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_210 :
    ltS29_boxOk 2 ⟨2293, 2309, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_211 :
    ltS29_boxOk 2 ⟨2309, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_212 :
    ltS29_boxOk 2 ⟨2325, 2341, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_213 :
    ltS29_boxOk 2 ⟨2341, 2357, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_214 :
    ltS29_boxOk 2 ⟨2357, 2373, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_215 :
    ltS29_boxOk 2 ⟨2373, 2389, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_216 :
    ltS29_boxOk 2 ⟨2389, 2397, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_217 :
    ltS29_boxOk 2 ⟨2397, 2405, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_218 :
    ltS29_boxOk 2 ⟨2405, 2413, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_219 :
    ltS29_boxOk 2 ⟨2413, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_220 :
    ltS29_boxOk 2 ⟨2421, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_221 :
    ltS29_boxOk 2 ⟨2429, 2437, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_222 :
    ltS29_boxOk 2 ⟨2437, 2445, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_223 :
    ltS29_boxOk 2 ⟨2445, 2453, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_224 :
    ltS29_boxOk 2 ⟨2453, 2461, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_225 :
    ltS29_boxOk 2 ⟨2461, 2469, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_226 :
    ltS29_boxOk 2 ⟨2469, 2477, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_227 :
    ltS29_boxOk 2 ⟨2477, 2485, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_228 :
    ltS29_boxOk 2 ⟨2485, 2493, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_229 :
    ltS29_boxOk 2 ⟨2493, 2501, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_230 :
    ltS29_boxOk 2 ⟨2501, 2509, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_231 :
    ltS29_boxOk 2 ⟨2509, 2517, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_232 :
    ltS29_boxOk 2 ⟨2517, 2525, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_233 :
    ltS29_boxOk 2 ⟨2525, 2533, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_234 :
    ltS29_boxOk 2 ⟨2533, 2541, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_235 :
    ltS29_boxOk 2 ⟨2541, 2549, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_236 :
    ltS29_boxOk 2 ⟨2549, 2557, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_237 :
    ltS29_boxOk 2 ⟨2557, 2565, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_238 :
    ltS29_boxOk 2 ⟨2565, 2573, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_239 :
    ltS29_boxOk 2 ⟨2573, 2581, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_240 :
    ltS29_boxOk 2 ⟨2581, 2589, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_241 :
    ltS29_boxOk 2 ⟨2589, 2597, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_242 :
    ltS29_boxOk 2 ⟨2597, 2605, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_243 :
    ltS29_boxOk 2 ⟨2605, 2613, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_244 :
    ltS29_boxOk 2 ⟨2613, 2621, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_245 :
    ltS29_boxOk 2 ⟨2621, 2629, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_246 :
    ltS29_boxOk 2 ⟨2629, 2637, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_247 :
    ltS29_boxOk 2 ⟨2637, 2645, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_248 :
    ltS29_boxOk 2 ⟨2645, 2653, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_249 :
    ltS29_boxOk 2 ⟨2653, 2661, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_250 :
    ltS29_boxOk 2 ⟨2661, 2669, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_251 :
    ltS29_boxOk 2 ⟨2669, 2677, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_252 :
    ltS29_boxOk 2 ⟨2677, 2685, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_253 :
    ltS29_boxOk 2 ⟨2685, 2693, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_254 :
    ltS29_boxOk 2 ⟨2693, 2701, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_255 :
    ltS29_boxOk 2 ⟨2701, 2709, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_256 :
    ltS29_boxOk 2 ⟨2709, 2717, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_257 :
    ltS29_boxOk 2 ⟨2717, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_258 :
    ltS29_boxOk 2 ⟨2725, 2733, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_259 :
    ltS29_boxOk 2 ⟨2733, 2741, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_260 :
    ltS29_boxOk 2 ⟨2741, 2749, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_261 :
    ltS29_boxOk 2 ⟨2749, 2757, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_262 :
    ltS29_boxOk 2 ⟨2757, 2765, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_263 :
    ltS29_boxOk 2 ⟨2765, 2773, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_264 :
    ltS29_boxOk 2 ⟨2773, 2781, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_265 :
    ltS29_boxOk 2 ⟨2781, 2789, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_266 :
    ltS29_boxOk 2 ⟨2789, 2797, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_267 :
    ltS29_boxOk 2 ⟨2797, 2805, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_268 :
    ltS29_boxOk 2 ⟨2805, 2813, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_269 :
    ltS29_boxOk 2 ⟨2813, 2821, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_270 :
    ltS29_boxOk 2 ⟨2821, 2829, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_271 :
    ltS29_boxOk 2 ⟨2829, 2837, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_272 :
    ltS29_boxOk 2 ⟨2837, 2845, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_273 :
    ltS29_boxOk 2 ⟨2845, 2853, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_274 :
    ltS29_boxOk 2 ⟨2853, 2861, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_275 :
    ltS29_boxOk 2 ⟨2861, 2869, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_276 :
    ltS29_boxOk 2 ⟨2869, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_277 :
    ltS29_boxOk 2 ⟨2877, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_278 :
    ltS29_boxOk 2 ⟨2885, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_279 :
    ltS29_boxOk 2 ⟨2893, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_280 :
    ltS29_boxOk 2 ⟨2901, 2909, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_281 :
    ltS29_boxOk 2 ⟨2909, 2917, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_282 :
    ltS29_boxOk 2 ⟨2917, 2925, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_283 :
    ltS29_boxOk 2 ⟨2925, 2933, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_284 :
    ltS29_boxOk 2 ⟨2933, 2941, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_285 :
    ltS29_boxOk 2 ⟨2941, 2949, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_286 :
    ltS29_boxOk 2 ⟨2949, 2957, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_287 :
    ltS29_boxOk 2 ⟨2957, 2965, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_288 :
    ltS29_boxOk 2 ⟨2965, 2981, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_289 :
    ltS29_boxOk 2 ⟨2981, 2997, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_290 :
    ltS29_boxOk 2 ⟨2997, 3013, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_291 :
    ltS29_boxOk 2 ⟨3013, 3029, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_292 :
    ltS29_boxOk 2 ⟨3029, 3045, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_293 :
    ltS29_boxOk 2 ⟨3045, 3061, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_294 :
    ltS29_boxOk 2 ⟨3061, 3077, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_295 :
    ltS29_boxOk 2 ⟨3077, 3093, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_296 :
    ltS29_boxOk 2 ⟨3093, 3109, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_297 :
    ltS29_boxOk 2 ⟨3109, 3125, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_298 :
    ltS29_boxOk 2 ⟨3125, 3141, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_299 :
    ltS29_boxOk 2 ⟨3141, 3157, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_300 :
    ltS29_boxOk 2 ⟨3157, 3173, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_301 :
    ltS29_boxOk 2 ⟨3173, 3189, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_302 :
    ltS29_boxOk 2 ⟨3189, 3205, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_303 :
    ltS29_boxOk 2 ⟨3205, 3221, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_304 :
    ltS29_boxOk 2 ⟨3221, 3237, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_305 :
    ltS29_boxOk 2 ⟨3237, 3253, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_306 :
    ltS29_boxOk 2 ⟨3253, 3269, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_307 :
    ltS29_boxOk 2 ⟨3269, 3285, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_308 :
    ltS29_boxOk 2 ⟨3285, 3301, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_309 :
    ltS29_boxOk 2 ⟨3301, 3317, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_310 :
    ltS29_boxOk 2 ⟨3317, 3333, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_311 :
    ltS29_boxOk 2 ⟨3333, 3365, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_312 :
    ltS29_boxOk 2 ⟨3365, 3397, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_313 :
    ltS29_boxOk 2 ⟨3397, 3429, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_314 :
    ltS29_boxOk 2 ⟨3429, 3461, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_315 :
    ltS29_boxOk 2 ⟨3461, 3493, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_316 :
    ltS29_boxOk 2 ⟨3493, 3525, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_317 :
    ltS29_boxOk 2 ⟨3525, 3557, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_318 :
    ltS29_boxOk 2 ⟨3557, 3589, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_319 :
    ltS29_boxOk 2 ⟨3589, 3621, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_320 :
    ltS29_boxOk 2 ⟨3621, 3653, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_321 :
    ltS29_boxOk 2 ⟨3653, 3685, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_322 :
    ltS29_boxOk 2 ⟨3685, 3717, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_323 :
    ltS29_boxOk 2 ⟨3717, 3749, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_324 :
    ltS29_boxOk 2 ⟨3749, 3781, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_325 :
    ltS29_boxOk 2 ⟨3781, 3813, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_326 :
    ltS29_boxOk 2 ⟨3813, 3845, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_327 :
    ltS29_boxOk 2 ⟨3845, 3877, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_328 :
    ltS29_boxOk 2 ⟨3877, 3909, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_329 :
    ltS29_boxOk 2 ⟨3909, 3941, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_330 :
    ltS29_boxOk 2 ⟨3941, 3973, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_331 :
    ltS29_boxOk 2 ⟨3973, 4005, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_332 :
    ltS29_boxOk 2 ⟨4005, 4037, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_333 :
    ltS29_boxOk 2 ⟨4037, 4069, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_334 :
    ltS29_boxOk 2 ⟨4069, 4133, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_335 :
    ltS29_boxOk 2 ⟨4133, 4197, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_336 :
    ltS29_boxOk 2 ⟨4197, 4261, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_337 :
    ltS29_boxOk 2 ⟨4261, 4325, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_338 :
    ltS29_boxOk 2 ⟨4325, 4389, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_339 :
    ltS29_boxOk 2 ⟨4389, 4453, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_340 :
    ltS29_boxOk 2 ⟨4453, 4517, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_341 :
    ltS29_boxOk 2 ⟨4517, 4581, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_342 :
    ltS29_boxOk 2 ⟨4581, 4645, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_343 :
    ltS29_boxOk 2 ⟨4645, 4709, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_344 :
    ltS29_boxOk 2 ⟨4709, 4773, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_345 :
    ltS29_boxOk 2 ⟨4773, 4837, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_346 :
    ltS29_boxOk 2 ⟨4837, 4901, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_347 :
    ltS29_boxOk 2 ⟨4901, 4965, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_348 :
    ltS29_boxOk 2 ⟨4965, 5029, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_349 :
    ltS29_boxOk 2 ⟨5029, 5093, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_350 :
    ltS29_boxOk 2 ⟨5093, 5157, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_351 :
    ltS29_boxOk 2 ⟨5157, 5221, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_352 :
    ltS29_boxOk 2 ⟨5221, 5285, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_353 :
    ltS29_boxOk 2 ⟨5285, 5349, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_354 :
    ltS29_boxOk 2 ⟨5349, 5413, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_355 :
    ltS29_boxOk 2 ⟨5413, 5477, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_356 :
    ltS29_boxOk 2 ⟨5477, 5541, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_357 :
    ltS29_boxOk 2 ⟨5541, 5669, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_358 :
    ltS29_boxOk 2 ⟨5669, 5797, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_359 :
    ltS29_boxOk 2 ⟨5797, 5925, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_360 :
    ltS29_boxOk 2 ⟨5925, 6053, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_361 :
    ltS29_boxOk 2 ⟨6053, 6181, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_362 :
    ltS29_boxOk 2 ⟨6181, 6309, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_363 :
    ltS29_boxOk 2 ⟨6309, 6437, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_364 :
    ltS29_boxOk 2 ⟨6437, 6565, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_365 :
    ltS29_boxOk 2 ⟨6565, 6693, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_366 :
    ltS29_boxOk 2 ⟨6693, 6821, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_367 :
    ltS29_boxOk 2 ⟨6821, 6949, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_368 :
    ltS29_boxOk 2 ⟨6949, 7077, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_369 :
    ltS29_boxOk 2 ⟨7077, 7205, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_370 :
    ltS29_boxOk 2 ⟨7205, 7333, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_371 :
    ltS29_boxOk 2 ⟨7333, 7461, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_372 :
    ltS29_boxOk 2 ⟨7461, 7589, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_373 :
    ltS29_boxOk 2 ⟨7589, 7717, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_374 :
    ltS29_boxOk 2 ⟨7717, 7845, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_375 :
    ltS29_boxOk 2 ⟨7845, 7973, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_376 :
    ltS29_boxOk 2 ⟨7973, 8101, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_377 :
    ltS29_boxOk 2 ⟨8101, 8229, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_378 :
    ltS29_boxOk 2 ⟨8229, 8357, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_379 :
    ltS29_boxOk 2 ⟨8357, 8613, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_380 :
    ltS29_boxOk 2 ⟨8613, 8869, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_381 :
    ltS29_boxOk 2 ⟨8869, 9125, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_382 :
    ltS29_boxOk 2 ⟨9125, 9381, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_383 :
    ltS29_boxOk 2 ⟨9381, 9637, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_384 :
    ltS29_boxOk 2 ⟨9637, 9893, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_385 :
    ltS29_boxOk 2 ⟨9893, 10149, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_386 :
    ltS29_boxOk 2 ⟨10149, 10405, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_387 :
    ltS29_boxOk 2 ⟨10405, 10661, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_388 :
    ltS29_boxOk 2 ⟨10661, 10917, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_389 :
    ltS29_boxOk 2 ⟨10917, 11173, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_390 :
    ltS29_boxOk 2 ⟨11173, 11429, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_391 :
    ltS29_boxOk 2 ⟨11429, 11685, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_392 :
    ltS29_boxOk 2 ⟨11685, 11941, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_393 :
    ltS29_boxOk 2 ⟨11941, 12197, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_394 :
    ltS29_boxOk 2 ⟨12197, 12453, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_395 :
    ltS29_boxOk 2 ⟨12453, 12709, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_396 :
    ltS29_boxOk 2 ⟨12709, 12965, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_397 :
    ltS29_boxOk 2 ⟨12965, 13221, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_398 :
    ltS29_boxOk 2 ⟨13221, 13477, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_399 :
    ltS29_boxOk 2 ⟨13477, 13733, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_400 :
    ltS29_boxOk 2 ⟨13733, 14245, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_401 :
    ltS29_boxOk 2 ⟨14245, 14757, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_402 :
    ltS29_boxOk 2 ⟨29514, 30117, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_403 :
    ltS29_boxOk 2 ⟨30117, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      1367 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      3 1 (ltS29_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_59 <|
  hr
private theorem ltS29_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      1491 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      1367 256 (ltS29_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_119 <|
  hr
private theorem ltS29_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      1853 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      1491 256 (ltS29_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_179 <|
  hr
private theorem ltS29_sp2_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      2581 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      1853 256 (ltS29_sp2_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_239 <|
  hr
private theorem ltS29_sp2_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      3157 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      2581 256 (ltS29_sp2_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_299 <|
  hr
private theorem ltS29_sp2_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      5925 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      3157 256 (ltS29_sp2_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_359 <|
  hr
private theorem ltS29_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      5925 256 ltS29_sp2_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp2_403 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS29_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      2 60 1
      3 1 ltS29_sp2_boxes = true :=
  ltS29_sp2_ok_s0 <|
  ltS29_sp2_ok_s1 <|
  ltS29_sp2_ok_s2 <|
  ltS29_sp2_ok_s3 <|
  ltS29_sp2_ok_s4 <|
  ltS29_sp2_ok_s5 <|
  ltS29_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
