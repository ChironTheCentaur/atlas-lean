/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS40Core

/-!
# Single Spin Chunk 4 for `[0.50900, 0.50975] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS40` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS40_sp10_0 :
    ltS40_boxOk 10 ⟨1408, 1409, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_1 :
    ltS40_boxOk 10 ⟨1409, 1410, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_2 :
    ltS40_boxOk 10 ⟨1410, 1411, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_3 :
    ltS40_boxOk 10 ⟨1411, 1412, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_4 :
    ltS40_boxOk 10 ⟨1412, 1413, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_5 :
    ltS40_boxOk 10 ⟨1413, 1415, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_6 :
    ltS40_boxOk 10 ⟨1415, 1417, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_7 :
    ltS40_boxOk 10 ⟨1417, 1419, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_8 :
    ltS40_boxOk 10 ⟨1419, 1421, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_9 :
    ltS40_boxOk 10 ⟨1421, 1423, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_10 :
    ltS40_boxOk 10 ⟨1423, 1425, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_11 :
    ltS40_boxOk 10 ⟨1425, 1427, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_12 :
    ltS40_boxOk 10 ⟨1427, 1429, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_13 :
    ltS40_boxOk 10 ⟨1429, 1431, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_14 :
    ltS40_boxOk 10 ⟨1431, 1433, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_15 :
    ltS40_boxOk 10 ⟨1433, 1435, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_16 :
    ltS40_boxOk 10 ⟨1435, 1437, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_17 :
    ltS40_boxOk 10 ⟨1437, 1439, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_18 :
    ltS40_boxOk 10 ⟨1439, 1441, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_19 :
    ltS40_boxOk 10 ⟨1441, 1443, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_20 :
    ltS40_boxOk 10 ⟨1443, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_21 :
    ltS40_boxOk 10 ⟨1445, 1447, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_22 :
    ltS40_boxOk 10 ⟨1447, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_23 :
    ltS40_boxOk 10 ⟨1449, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_24 :
    ltS40_boxOk 10 ⟨1451, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_25 :
    ltS40_boxOk 10 ⟨1453, 1455, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_26 :
    ltS40_boxOk 10 ⟨1455, 1457, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_27 :
    ltS40_boxOk 10 ⟨1457, 1459, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_28 :
    ltS40_boxOk 10 ⟨1459, 1461, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_29 :
    ltS40_boxOk 10 ⟨1461, 1463, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_30 :
    ltS40_boxOk 10 ⟨1463, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_31 :
    ltS40_boxOk 10 ⟨1465, 1467, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_32 :
    ltS40_boxOk 10 ⟨1467, 1469, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_33 :
    ltS40_boxOk 10 ⟨1469, 1471, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_34 :
    ltS40_boxOk 10 ⟨1471, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_35 :
    ltS40_boxOk 10 ⟨1473, 1475, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_36 :
    ltS40_boxOk 10 ⟨1475, 1477, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_37 :
    ltS40_boxOk 10 ⟨1477, 1479, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_38 :
    ltS40_boxOk 10 ⟨1479, 1481, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_39 :
    ltS40_boxOk 10 ⟨1481, 1483, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_40 :
    ltS40_boxOk 10 ⟨1483, 1485, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_41 :
    ltS40_boxOk 10 ⟨1485, 1487, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_42 :
    ltS40_boxOk 10 ⟨1487, 1489, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_43 :
    ltS40_boxOk 10 ⟨1489, 1491, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_44 :
    ltS40_boxOk 10 ⟨1491, 1493, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_45 :
    ltS40_boxOk 10 ⟨1493, 1495, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_46 :
    ltS40_boxOk 10 ⟨1495, 1497, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_47 :
    ltS40_boxOk 10 ⟨1497, 1499, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_48 :
    ltS40_boxOk 10 ⟨1499, 1501, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_49 :
    ltS40_boxOk 10 ⟨1501, 1503, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_50 :
    ltS40_boxOk 10 ⟨1503, 1505, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_51 :
    ltS40_boxOk 10 ⟨1505, 1507, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_52 :
    ltS40_boxOk 10 ⟨1507, 1509, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_53 :
    ltS40_boxOk 10 ⟨1509, 1511, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_54 :
    ltS40_boxOk 10 ⟨1511, 1513, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_55 :
    ltS40_boxOk 10 ⟨1513, 1515, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_56 :
    ltS40_boxOk 10 ⟨1515, 1517, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_57 :
    ltS40_boxOk 10 ⟨1517, 1519, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_58 :
    ltS40_boxOk 10 ⟨1519, 1521, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_59 :
    ltS40_boxOk 10 ⟨1521, 1523, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_60 :
    ltS40_boxOk 10 ⟨1523, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_61 :
    ltS40_boxOk 10 ⟨1525, 1527, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_62 :
    ltS40_boxOk 10 ⟨1527, 1529, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_63 :
    ltS40_boxOk 10 ⟨1529, 1531, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_64 :
    ltS40_boxOk 10 ⟨1531, 1533, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_65 :
    ltS40_boxOk 10 ⟨1533, 1535, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_66 :
    ltS40_boxOk 10 ⟨1535, 1537, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_67 :
    ltS40_boxOk 10 ⟨1537, 1539, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_68 :
    ltS40_boxOk 10 ⟨1539, 1541, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_69 :
    ltS40_boxOk 10 ⟨1541, 1543, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_70 :
    ltS40_boxOk 10 ⟨1543, 1545, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_71 :
    ltS40_boxOk 10 ⟨1545, 1547, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_72 :
    ltS40_boxOk 10 ⟨1547, 1549, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_73 :
    ltS40_boxOk 10 ⟨1549, 1551, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_74 :
    ltS40_boxOk 10 ⟨1551, 1553, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_75 :
    ltS40_boxOk 10 ⟨1553, 1557, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_76 :
    ltS40_boxOk 10 ⟨1557, 1561, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_77 :
    ltS40_boxOk 10 ⟨1561, 1565, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_78 :
    ltS40_boxOk 10 ⟨1565, 1569, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_79 :
    ltS40_boxOk 10 ⟨1569, 1573, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_80 :
    ltS40_boxOk 10 ⟨1573, 1577, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_81 :
    ltS40_boxOk 10 ⟨1577, 1581, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_82 :
    ltS40_boxOk 10 ⟨1581, 1585, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_83 :
    ltS40_boxOk 10 ⟨1585, 1589, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_84 :
    ltS40_boxOk 10 ⟨1589, 1593, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_85 :
    ltS40_boxOk 10 ⟨1593, 1597, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_86 :
    ltS40_boxOk 10 ⟨1597, 1601, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_87 :
    ltS40_boxOk 10 ⟨1601, 1605, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_88 :
    ltS40_boxOk 10 ⟨1605, 1609, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_89 :
    ltS40_boxOk 10 ⟨1609, 1613, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_90 :
    ltS40_boxOk 10 ⟨1613, 1617, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_91 :
    ltS40_boxOk 10 ⟨1617, 1621, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_92 :
    ltS40_boxOk 10 ⟨1621, 1625, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_93 :
    ltS40_boxOk 10 ⟨1625, 1633, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_94 :
    ltS40_boxOk 10 ⟨1633, 1641, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_95 :
    ltS40_boxOk 10 ⟨1641, 1649, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_96 :
    ltS40_boxOk 10 ⟨1649, 1657, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_97 :
    ltS40_boxOk 10 ⟨1657, 1665, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_98 :
    ltS40_boxOk 10 ⟨1665, 1673, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_99 :
    ltS40_boxOk 10 ⟨1673, 1681, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_100 :
    ltS40_boxOk 10 ⟨1681, 1689, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_101 :
    ltS40_boxOk 10 ⟨1689, 1697, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_102 :
    ltS40_boxOk 10 ⟨1697, 1705, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_103 :
    ltS40_boxOk 10 ⟨1705, 1713, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_104 :
    ltS40_boxOk 10 ⟨1713, 1721, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_105 :
    ltS40_boxOk 10 ⟨1721, 1729, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_106 :
    ltS40_boxOk 10 ⟨1729, 1737, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_107 :
    ltS40_boxOk 10 ⟨1737, 1745, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_108 :
    ltS40_boxOk 10 ⟨1745, 1753, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_109 :
    ltS40_boxOk 10 ⟨1753, 1761, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_110 :
    ltS40_boxOk 10 ⟨1761, 1777, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_111 :
    ltS40_boxOk 10 ⟨1777, 1793, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_112 :
    ltS40_boxOk 10 ⟨1793, 1809, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_113 :
    ltS40_boxOk 10 ⟨1809, 1825, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_114 :
    ltS40_boxOk 10 ⟨1825, 1841, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_115 :
    ltS40_boxOk 10 ⟨1841, 1857, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_116 :
    ltS40_boxOk 10 ⟨1857, 1873, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_117 :
    ltS40_boxOk 10 ⟨1873, 1889, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_118 :
    ltS40_boxOk 10 ⟨1889, 1905, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_119 :
    ltS40_boxOk 10 ⟨1905, 1921, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_120 :
    ltS40_boxOk 10 ⟨1921, 1937, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_121 :
    ltS40_boxOk 10 ⟨1937, 1953, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_122 :
    ltS40_boxOk 10 ⟨1953, 1969, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_123 :
    ltS40_boxOk 10 ⟨1969, 1985, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_124 :
    ltS40_boxOk 10 ⟨1985, 2001, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_125 :
    ltS40_boxOk 10 ⟨2001, 2033, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_126 :
    ltS40_boxOk 10 ⟨2033, 2065, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_127 :
    ltS40_boxOk 10 ⟨2065, 2097, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_128 :
    ltS40_boxOk 10 ⟨2097, 2129, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_129 :
    ltS40_boxOk 10 ⟨2129, 2161, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_130 :
    ltS40_boxOk 10 ⟨2161, 2193, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_131 :
    ltS40_boxOk 10 ⟨2193, 2225, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_132 :
    ltS40_boxOk 10 ⟨2225, 2257, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_133 :
    ltS40_boxOk 10 ⟨2257, 2289, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_134 :
    ltS40_boxOk 10 ⟨2289, 2321, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_135 :
    ltS40_boxOk 10 ⟨2321, 2353, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_136 :
    ltS40_boxOk 10 ⟨2353, 2385, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_137 :
    ltS40_boxOk 10 ⟨2385, 2417, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_138 :
    ltS40_boxOk 10 ⟨2417, 2481, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_139 :
    ltS40_boxOk 10 ⟨2481, 2545, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_140 :
    ltS40_boxOk 10 ⟨2545, 2609, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_141 :
    ltS40_boxOk 10 ⟨2609, 2673, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_142 :
    ltS40_boxOk 10 ⟨2673, 2737, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_143 :
    ltS40_boxOk 10 ⟨2737, 2801, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_144 :
    ltS40_boxOk 10 ⟨2801, 2865, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_145 :
    ltS40_boxOk 10 ⟨2865, 2929, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_146 :
    ltS40_boxOk 10 ⟨2929, 2993, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_147 :
    ltS40_boxOk 10 ⟨2993, 3057, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_148 :
    ltS40_boxOk 10 ⟨3057, 3121, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_149 :
    ltS40_boxOk 10 ⟨3121, 3185, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_150 :
    ltS40_boxOk 10 ⟨3185, 3313, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_151 :
    ltS40_boxOk 10 ⟨3313, 3441, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_152 :
    ltS40_boxOk 10 ⟨3441, 3569, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_153 :
    ltS40_boxOk 10 ⟨3569, 3697, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_154 :
    ltS40_boxOk 10 ⟨3697, 3825, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_155 :
    ltS40_boxOk 10 ⟨3825, 3953, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_156 :
    ltS40_boxOk 10 ⟨3953, 4081, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_157 :
    ltS40_boxOk 10 ⟨4081, 4209, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_158 :
    ltS40_boxOk 10 ⟨4209, 4337, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_159 :
    ltS40_boxOk 10 ⟨4337, 4465, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_160 :
    ltS40_boxOk 10 ⟨4465, 4593, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_161 :
    ltS40_boxOk 10 ⟨4593, 4849, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_162 :
    ltS40_boxOk 10 ⟨4849, 5105, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_163 :
    ltS40_boxOk 10 ⟨5105, 5361, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_164 :
    ltS40_boxOk 10 ⟨5361, 5617, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_165 :
    ltS40_boxOk 10 ⟨5617, 5873, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_166 :
    ltS40_boxOk 10 ⟨5873, 6129, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_167 :
    ltS40_boxOk 10 ⟨6129, 6385, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_168 :
    ltS40_boxOk 10 ⟨6385, 6641, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_169 :
    ltS40_boxOk 10 ⟨6641, 6897, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_170 :
    ltS40_boxOk 10 ⟨6897, 7153, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_171 :
    ltS40_boxOk 10 ⟨7153, 7409, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_172 :
    ltS40_boxOk 10 ⟨7409, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      10 60 1
      1523 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      10 60 1
      11 1 (ltS40_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_59 <|
  hr
private theorem ltS40_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      10 60 1
      1921 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      10 60 1
      1523 128 (ltS40_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_119 <|
  hr
private theorem ltS40_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      10 60 1
      1921 128 ltS40_sp10_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp10_172 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS40_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      10 60 1
      11 1 ltS40_sp10_boxes = true :=
  ltS40_sp10_ok_s0 <|
  ltS40_sp10_ok_s1 <|
  ltS40_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
