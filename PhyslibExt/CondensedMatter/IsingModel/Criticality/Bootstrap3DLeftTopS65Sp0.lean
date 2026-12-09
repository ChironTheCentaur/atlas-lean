/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 0 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp2_0 :
    ltS65_boxOk 2 ⟨768, 769, 256, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_1 :
    ltS65_boxOk 2 ⟨769, 771, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_2 :
    ltS65_boxOk 2 ⟨771, 775, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_3 :
    ltS65_boxOk 2 ⟨775, 783, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_4 :
    ltS65_boxOk 2 ⟨783, 799, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_5 :
    ltS65_boxOk 2 ⟨799, 815, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_6 :
    ltS65_boxOk 2 ⟨815, 831, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_7 :
    ltS65_boxOk 2 ⟨831, 847, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_8 :
    ltS65_boxOk 2 ⟨847, 863, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_9 :
    ltS65_boxOk 2 ⟨863, 879, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_10 :
    ltS65_boxOk 2 ⟨879, 895, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_11 :
    ltS65_boxOk 2 ⟨895, 911, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_12 :
    ltS65_boxOk 2 ⟨911, 927, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_13 :
    ltS65_boxOk 2 ⟨927, 943, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_14 :
    ltS65_boxOk 2 ⟨943, 959, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_15 :
    ltS65_boxOk 2 ⟨959, 975, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_16 :
    ltS65_boxOk 2 ⟨975, 991, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_17 :
    ltS65_boxOk 2 ⟨991, 1007, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_18 :
    ltS65_boxOk 2 ⟨1007, 1023, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_19 :
    ltS65_boxOk 2 ⟨1023, 1039, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_20 :
    ltS65_boxOk 2 ⟨1039, 1055, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_21 :
    ltS65_boxOk 2 ⟨1055, 1071, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_22 :
    ltS65_boxOk 2 ⟨1071, 1087, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_23 :
    ltS65_boxOk 2 ⟨1087, 1103, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_24 :
    ltS65_boxOk 2 ⟨1103, 1119, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_25 :
    ltS65_boxOk 2 ⟨1119, 1135, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_26 :
    ltS65_boxOk 2 ⟨1135, 1151, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_27 :
    ltS65_boxOk 2 ⟨1151, 1167, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_28 :
    ltS65_boxOk 2 ⟨1167, 1183, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_29 :
    ltS65_boxOk 2 ⟨1183, 1199, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_30 :
    ltS65_boxOk 2 ⟨1199, 1215, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_31 :
    ltS65_boxOk 2 ⟨1215, 1223, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_32 :
    ltS65_boxOk 2 ⟨1223, 1231, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_33 :
    ltS65_boxOk 2 ⟨1231, 1239, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_34 :
    ltS65_boxOk 2 ⟨1239, 1247, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_35 :
    ltS65_boxOk 2 ⟨1247, 1255, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_36 :
    ltS65_boxOk 2 ⟨1255, 1263, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_37 :
    ltS65_boxOk 2 ⟨1263, 1271, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_38 :
    ltS65_boxOk 2 ⟨1271, 1279, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_39 :
    ltS65_boxOk 2 ⟨1279, 1287, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_40 :
    ltS65_boxOk 2 ⟨1287, 1295, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_41 :
    ltS65_boxOk 2 ⟨1295, 1303, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_42 :
    ltS65_boxOk 2 ⟨1303, 1311, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_43 :
    ltS65_boxOk 2 ⟨1311, 1319, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_44 :
    ltS65_boxOk 2 ⟨1319, 1327, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_45 :
    ltS65_boxOk 2 ⟨1327, 1331, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_46 :
    ltS65_boxOk 2 ⟨1331, 1335, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_47 :
    ltS65_boxOk 2 ⟨1335, 1339, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_48 :
    ltS65_boxOk 2 ⟨1339, 1343, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_49 :
    ltS65_boxOk 2 ⟨1343, 1347, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_50 :
    ltS65_boxOk 2 ⟨1347, 1351, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_51 :
    ltS65_boxOk 2 ⟨1351, 1355, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_52 :
    ltS65_boxOk 2 ⟨1355, 1359, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_53 :
    ltS65_boxOk 2 ⟨1359, 1363, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_54 :
    ltS65_boxOk 2 ⟨1363, 1367, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_55 :
    ltS65_boxOk 2 ⟨1367, 1371, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_56 :
    ltS65_boxOk 2 ⟨1371, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_57 :
    ltS65_boxOk 2 ⟨1375, 1379, 256, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_58 :
    ltS65_boxOk 2 ⟨1379, 1381, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_59 :
    ltS65_boxOk 2 ⟨1381, 1383, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_60 :
    ltS65_boxOk 2 ⟨1383, 1385, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_61 :
    ltS65_boxOk 2 ⟨1385, 1387, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_62 :
    ltS65_boxOk 2 ⟨1387, 1389, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_63 :
    ltS65_boxOk 2 ⟨1389, 1391, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_64 :
    ltS65_boxOk 2 ⟨1391, 1393, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_65 :
    ltS65_boxOk 2 ⟨1393, 1395, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_66 :
    ltS65_boxOk 2 ⟨1395, 1397, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_67 :
    ltS65_boxOk 2 ⟨1397, 1399, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_68 :
    ltS65_boxOk 2 ⟨1399, 1401, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_69 :
    ltS65_boxOk 2 ⟨1401, 1403, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_70 :
    ltS65_boxOk 2 ⟨1403, 1405, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_71 :
    ltS65_boxOk 2 ⟨1405, 1407, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_72 :
    ltS65_boxOk 2 ⟨1407, 1409, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_73 :
    ltS65_boxOk 2 ⟨1409, 1411, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_74 :
    ltS65_boxOk 2 ⟨1411, 1413, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_75 :
    ltS65_boxOk 2 ⟨1413, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_76 :
    ltS65_boxOk 2 ⟨1415, 1417, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_77 :
    ltS65_boxOk 2 ⟨1417, 1421, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_78 :
    ltS65_boxOk 2 ⟨1421, 1425, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_79 :
    ltS65_boxOk 2 ⟨1425, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_80 :
    ltS65_boxOk 2 ⟨1429, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_81 :
    ltS65_boxOk 2 ⟨1433, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_82 :
    ltS65_boxOk 2 ⟨1437, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_83 :
    ltS65_boxOk 2 ⟨1441, 1445, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_84 :
    ltS65_boxOk 2 ⟨1445, 1449, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_85 :
    ltS65_boxOk 2 ⟨1449, 1453, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_86 :
    ltS65_boxOk 2 ⟨1453, 1457, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_87 :
    ltS65_boxOk 2 ⟨1457, 1461, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_88 :
    ltS65_boxOk 2 ⟨1461, 1465, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_89 :
    ltS65_boxOk 2 ⟨1465, 1469, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_90 :
    ltS65_boxOk 2 ⟨1469, 1477, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_91 :
    ltS65_boxOk 2 ⟨1477, 1485, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_92 :
    ltS65_boxOk 2 ⟨1485, 1493, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_93 :
    ltS65_boxOk 2 ⟨1493, 1501, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_94 :
    ltS65_boxOk 2 ⟨1501, 1509, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_95 :
    ltS65_boxOk 2 ⟨1509, 1517, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_96 :
    ltS65_boxOk 2 ⟨1517, 1525, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_97 :
    ltS65_boxOk 2 ⟨1525, 1533, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_98 :
    ltS65_boxOk 2 ⟨1533, 1541, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_99 :
    ltS65_boxOk 2 ⟨1541, 1549, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_100 :
    ltS65_boxOk 2 ⟨1549, 1557, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_101 :
    ltS65_boxOk 2 ⟨1557, 1565, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_102 :
    ltS65_boxOk 2 ⟨1565, 1573, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_103 :
    ltS65_boxOk 2 ⟨1573, 1581, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_104 :
    ltS65_boxOk 2 ⟨1581, 1589, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_105 :
    ltS65_boxOk 2 ⟨1589, 1597, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_106 :
    ltS65_boxOk 2 ⟨1597, 1605, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_107 :
    ltS65_boxOk 2 ⟨1605, 1613, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_108 :
    ltS65_boxOk 2 ⟨1613, 1621, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_109 :
    ltS65_boxOk 2 ⟨1621, 1637, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_110 :
    ltS65_boxOk 2 ⟨1637, 1653, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_111 :
    ltS65_boxOk 2 ⟨1653, 1669, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_112 :
    ltS65_boxOk 2 ⟨1669, 1685, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_113 :
    ltS65_boxOk 2 ⟨1685, 1701, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_114 :
    ltS65_boxOk 2 ⟨1701, 1717, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_115 :
    ltS65_boxOk 2 ⟨1717, 1733, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_116 :
    ltS65_boxOk 2 ⟨1733, 1749, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_117 :
    ltS65_boxOk 2 ⟨1749, 1765, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_118 :
    ltS65_boxOk 2 ⟨1765, 1781, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_119 :
    ltS65_boxOk 2 ⟨1781, 1797, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_120 :
    ltS65_boxOk 2 ⟨1797, 1813, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_121 :
    ltS65_boxOk 2 ⟨1813, 1829, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_122 :
    ltS65_boxOk 2 ⟨1829, 1845, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_123 :
    ltS65_boxOk 2 ⟨1845, 1861, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_124 :
    ltS65_boxOk 2 ⟨1861, 1877, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_125 :
    ltS65_boxOk 2 ⟨1877, 1893, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_126 :
    ltS65_boxOk 2 ⟨1893, 1909, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_127 :
    ltS65_boxOk 2 ⟨1909, 1925, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_128 :
    ltS65_boxOk 2 ⟨1925, 1941, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_129 :
    ltS65_boxOk 2 ⟨1941, 1957, 256, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_130 :
    ltS65_boxOk 2 ⟨1957, 1973, 256, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_131 :
    ltS65_boxOk 2 ⟨1973, 1989, 256, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_132 :
    ltS65_boxOk 2 ⟨1989, 2005, 256, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_133 :
    ltS65_boxOk 2 ⟨2005, 2021, 256, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_134 :
    ltS65_boxOk 2 ⟨2021, 2037, 256, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_135 :
    ltS65_boxOk 2 ⟨2037, 2053, 256, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_136 :
    ltS65_boxOk 2 ⟨2053, 2069, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_137 :
    ltS65_boxOk 2 ⟨2069, 2085, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_138 :
    ltS65_boxOk 2 ⟨2085, 2101, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_139 :
    ltS65_boxOk 2 ⟨2101, 2117, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_140 :
    ltS65_boxOk 2 ⟨2117, 2133, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_141 :
    ltS65_boxOk 2 ⟨2133, 2149, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_142 :
    ltS65_boxOk 2 ⟨2149, 2165, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_143 :
    ltS65_boxOk 2 ⟨2165, 2181, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_144 :
    ltS65_boxOk 2 ⟨2181, 2197, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_145 :
    ltS65_boxOk 2 ⟨2197, 2213, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_146 :
    ltS65_boxOk 2 ⟨2213, 2229, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_147 :
    ltS65_boxOk 2 ⟨2229, 2245, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_148 :
    ltS65_boxOk 2 ⟨2245, 2277, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_149 :
    ltS65_boxOk 2 ⟨2277, 2309, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_150 :
    ltS65_boxOk 2 ⟨2309, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_151 :
    ltS65_boxOk 2 ⟨2341, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_152 :
    ltS65_boxOk 2 ⟨2373, 2405, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_153 :
    ltS65_boxOk 2 ⟨2405, 2437, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_154 :
    ltS65_boxOk 2 ⟨2437, 2469, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_155 :
    ltS65_boxOk 2 ⟨2469, 2501, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_156 :
    ltS65_boxOk 2 ⟨2501, 2533, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_157 :
    ltS65_boxOk 2 ⟨2533, 2565, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_158 :
    ltS65_boxOk 2 ⟨2565, 2597, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_159 :
    ltS65_boxOk 2 ⟨2597, 2629, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_160 :
    ltS65_boxOk 2 ⟨2629, 2661, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_161 :
    ltS65_boxOk 2 ⟨2661, 2693, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_162 :
    ltS65_boxOk 2 ⟨2693, 2725, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_163 :
    ltS65_boxOk 2 ⟨2725, 2757, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_164 :
    ltS65_boxOk 2 ⟨2757, 2789, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_165 :
    ltS65_boxOk 2 ⟨2789, 2821, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_166 :
    ltS65_boxOk 2 ⟨2821, 2853, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_167 :
    ltS65_boxOk 2 ⟨2853, 2885, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_168 :
    ltS65_boxOk 2 ⟨2885, 2917, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_169 :
    ltS65_boxOk 2 ⟨2917, 2949, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_170 :
    ltS65_boxOk 2 ⟨2949, 2981, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_171 :
    ltS65_boxOk 2 ⟨2981, 3013, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_172 :
    ltS65_boxOk 2 ⟨3013, 3045, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_173 :
    ltS65_boxOk 2 ⟨3045, 3077, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_174 :
    ltS65_boxOk 2 ⟨3077, 3141, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_175 :
    ltS65_boxOk 2 ⟨3141, 3205, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_176 :
    ltS65_boxOk 2 ⟨3205, 3269, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_177 :
    ltS65_boxOk 2 ⟨3269, 3333, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_178 :
    ltS65_boxOk 2 ⟨3333, 3397, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_179 :
    ltS65_boxOk 2 ⟨3397, 3461, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_180 :
    ltS65_boxOk 2 ⟨3461, 3525, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_181 :
    ltS65_boxOk 2 ⟨3525, 3589, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_182 :
    ltS65_boxOk 2 ⟨3589, 3653, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_183 :
    ltS65_boxOk 2 ⟨3653, 3717, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_184 :
    ltS65_boxOk 2 ⟨3717, 3781, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_185 :
    ltS65_boxOk 2 ⟨3781, 3845, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_186 :
    ltS65_boxOk 2 ⟨3845, 3909, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_187 :
    ltS65_boxOk 2 ⟨3909, 3973, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_188 :
    ltS65_boxOk 2 ⟨3973, 4037, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_189 :
    ltS65_boxOk 2 ⟨4037, 4101, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_190 :
    ltS65_boxOk 2 ⟨4101, 4165, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_191 :
    ltS65_boxOk 2 ⟨4165, 4229, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_192 :
    ltS65_boxOk 2 ⟨4229, 4357, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_193 :
    ltS65_boxOk 2 ⟨4357, 4485, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_194 :
    ltS65_boxOk 2 ⟨4485, 4613, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_195 :
    ltS65_boxOk 2 ⟨4613, 4741, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_196 :
    ltS65_boxOk 2 ⟨4741, 4869, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_197 :
    ltS65_boxOk 2 ⟨4869, 4997, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_198 :
    ltS65_boxOk 2 ⟨4997, 5125, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_199 :
    ltS65_boxOk 2 ⟨5125, 5253, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_200 :
    ltS65_boxOk 2 ⟨5253, 5381, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_201 :
    ltS65_boxOk 2 ⟨5381, 5509, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_202 :
    ltS65_boxOk 2 ⟨5509, 5637, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_203 :
    ltS65_boxOk 2 ⟨5637, 5765, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_204 :
    ltS65_boxOk 2 ⟨5765, 5893, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_205 :
    ltS65_boxOk 2 ⟨5893, 6021, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_206 :
    ltS65_boxOk 2 ⟨6021, 6149, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_207 :
    ltS65_boxOk 2 ⟨6149, 6405, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_208 :
    ltS65_boxOk 2 ⟨6405, 6661, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_209 :
    ltS65_boxOk 2 ⟨6661, 6917, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_210 :
    ltS65_boxOk 2 ⟨6917, 7173, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_211 :
    ltS65_boxOk 2 ⟨7173, 7429, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_212 :
    ltS65_boxOk 2 ⟨7429, 7685, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_213 :
    ltS65_boxOk 2 ⟨7685, 7941, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_214 :
    ltS65_boxOk 2 ⟨7941, 8197, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_215 :
    ltS65_boxOk 2 ⟨8197, 8453, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_216 :
    ltS65_boxOk 2 ⟨8453, 8709, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_217 :
    ltS65_boxOk 2 ⟨8709, 8965, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_218 :
    ltS65_boxOk 2 ⟨8965, 9221, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_219 :
    ltS65_boxOk 2 ⟨9221, 9477, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_220 :
    ltS65_boxOk 2 ⟨9477, 9733, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_221 :
    ltS65_boxOk 2 ⟨9733, 10245, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_222 :
    ltS65_boxOk 2 ⟨10245, 10757, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_223 :
    ltS65_boxOk 2 ⟨10757, 11269, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_224 :
    ltS65_boxOk 2 ⟨11269, 11781, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_225 :
    ltS65_boxOk 2 ⟨11781, 12293, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_226 :
    ltS65_boxOk 2 ⟨12293, 12805, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_227 :
    ltS65_boxOk 2 ⟨12805, 13317, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_228 :
    ltS65_boxOk 2 ⟨13317, 13829, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_229 :
    ltS65_boxOk 2 ⟨13829, 14341, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_230 :
    ltS65_boxOk 2 ⟨28682, 29701, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_231 :
    ltS65_boxOk 2 ⟨29701, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      1383 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      3 1 (ltS65_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_59 <|
  hr
private theorem ltS65_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      1797 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      1383 256 (ltS65_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_119 <|
  hr
private theorem ltS65_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      3461 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      1797 256 (ltS65_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_179 <|
  hr
private theorem ltS65_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      3461 256 ltS65_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp2_231 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      2 60 1
      3 1 ltS65_sp2_boxes = true :=
  ltS65_sp2_ok_s0 <|
  ltS65_sp2_ok_s1 <|
  ltS65_sp2_ok_s2 <|
  ltS65_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
