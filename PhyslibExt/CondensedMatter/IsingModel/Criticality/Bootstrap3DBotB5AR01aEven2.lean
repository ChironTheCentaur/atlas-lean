/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR01aCore

/-!
# Mixed Even Chunk 2 for `[0.5177,0.5184]x[1.376417,1.377125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b5ar_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_01a_ev4_0 :
    b5ar_01a_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_1 :
    b5ar_01a_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_2 :
    b5ar_01a_evBoxOk 4 ⟨1283, 1287, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_3 :
    b5ar_01a_evBoxOk 4 ⟨1287, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_4 :
    b5ar_01a_evBoxOk 4 ⟨1295, 1303, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_5 :
    b5ar_01a_evBoxOk 4 ⟨1303, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_6 :
    b5ar_01a_evBoxOk 4 ⟨1311, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_7 :
    b5ar_01a_evBoxOk 4 ⟨1319, 1323, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_8 :
    b5ar_01a_evBoxOk 4 ⟨1323, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_9 :
    b5ar_01a_evBoxOk 4 ⟨1327, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_10 :
    b5ar_01a_evBoxOk 4 ⟨1331, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_11 :
    b5ar_01a_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_12 :
    b5ar_01a_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_13 :
    b5ar_01a_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_14 :
    b5ar_01a_evBoxOk 4 ⟨1347, 1351, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_15 :
    b5ar_01a_evBoxOk 4 ⟨1351, 1355, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_16 :
    b5ar_01a_evBoxOk 4 ⟨1355, 1359, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_17 :
    b5ar_01a_evBoxOk 4 ⟨1359, 1361, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_18 :
    b5ar_01a_evBoxOk 4 ⟨1361, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_19 :
    b5ar_01a_evBoxOk 4 ⟨1363, 1365, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_20 :
    b5ar_01a_evBoxOk 4 ⟨1365, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_21 :
    b5ar_01a_evBoxOk 4 ⟨1367, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_22 :
    b5ar_01a_evBoxOk 4 ⟨1369, 1373, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_23 :
    b5ar_01a_evBoxOk 4 ⟨1373, 1377, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_24 :
    b5ar_01a_evBoxOk 4 ⟨1377, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_25 :
    b5ar_01a_evBoxOk 4 ⟨1381, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_26 :
    b5ar_01a_evBoxOk 4 ⟨1385, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_27 :
    b5ar_01a_evBoxOk 4 ⟨1389, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_28 :
    b5ar_01a_evBoxOk 4 ⟨1393, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_29 :
    b5ar_01a_evBoxOk 4 ⟨1397, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_30 :
    b5ar_01a_evBoxOk 4 ⟨1401, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_31 :
    b5ar_01a_evBoxOk 4 ⟨1405, 1409, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_32 :
    b5ar_01a_evBoxOk 4 ⟨1409, 1413, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_33 :
    b5ar_01a_evBoxOk 4 ⟨1413, 1417, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_34 :
    b5ar_01a_evBoxOk 4 ⟨1417, 1425, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_35 :
    b5ar_01a_evBoxOk 4 ⟨1425, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_36 :
    b5ar_01a_evBoxOk 4 ⟨1433, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_37 :
    b5ar_01a_evBoxOk 4 ⟨1441, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_38 :
    b5ar_01a_evBoxOk 4 ⟨1449, 1457, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_39 :
    b5ar_01a_evBoxOk 4 ⟨1457, 1465, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_40 :
    b5ar_01a_evBoxOk 4 ⟨1465, 1473, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_41 :
    b5ar_01a_evBoxOk 4 ⟨1473, 1481, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_42 :
    b5ar_01a_evBoxOk 4 ⟨1481, 1489, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_43 :
    b5ar_01a_evBoxOk 4 ⟨1489, 1497, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_44 :
    b5ar_01a_evBoxOk 4 ⟨1497, 1505, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_45 :
    b5ar_01a_evBoxOk 4 ⟨1505, 1513, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_46 :
    b5ar_01a_evBoxOk 4 ⟨1513, 1521, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_47 :
    b5ar_01a_evBoxOk 4 ⟨1521, 1529, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_48 :
    b5ar_01a_evBoxOk 4 ⟨1529, 1537, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_49 :
    b5ar_01a_evBoxOk 4 ⟨1537, 1545, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_50 :
    b5ar_01a_evBoxOk 4 ⟨1545, 1553, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_51 :
    b5ar_01a_evBoxOk 4 ⟨1553, 1561, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_52 :
    b5ar_01a_evBoxOk 4 ⟨1561, 1569, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_53 :
    b5ar_01a_evBoxOk 4 ⟨1569, 1577, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_54 :
    b5ar_01a_evBoxOk 4 ⟨1577, 1585, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_55 :
    b5ar_01a_evBoxOk 4 ⟨1585, 1593, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_56 :
    b5ar_01a_evBoxOk 4 ⟨1593, 1601, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_57 :
    b5ar_01a_evBoxOk 4 ⟨1601, 1609, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_58 :
    b5ar_01a_evBoxOk 4 ⟨1609, 1617, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_59 :
    b5ar_01a_evBoxOk 4 ⟨1617, 1625, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_60 :
    b5ar_01a_evBoxOk 4 ⟨1625, 1633, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_61 :
    b5ar_01a_evBoxOk 4 ⟨1633, 1641, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_62 :
    b5ar_01a_evBoxOk 4 ⟨1641, 1649, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_63 :
    b5ar_01a_evBoxOk 4 ⟨1649, 1657, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_64 :
    b5ar_01a_evBoxOk 4 ⟨1657, 1665, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_65 :
    b5ar_01a_evBoxOk 4 ⟨1665, 1673, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_66 :
    b5ar_01a_evBoxOk 4 ⟨1673, 1677, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_67 :
    b5ar_01a_evBoxOk 4 ⟨1677, 1681, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_68 :
    b5ar_01a_evBoxOk 4 ⟨1681, 1685, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_69 :
    b5ar_01a_evBoxOk 4 ⟨1685, 1689, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_70 :
    b5ar_01a_evBoxOk 4 ⟨1689, 1693, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_71 :
    b5ar_01a_evBoxOk 4 ⟨1693, 1697, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_72 :
    b5ar_01a_evBoxOk 4 ⟨1697, 1701, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_73 :
    b5ar_01a_evBoxOk 4 ⟨1701, 1705, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_74 :
    b5ar_01a_evBoxOk 4 ⟨1705, 1709, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_75 :
    b5ar_01a_evBoxOk 4 ⟨1709, 1713, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_76 :
    b5ar_01a_evBoxOk 4 ⟨1713, 1717, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_77 :
    b5ar_01a_evBoxOk 4 ⟨1717, 1721, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_78 :
    b5ar_01a_evBoxOk 4 ⟨1721, 1725, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_79 :
    b5ar_01a_evBoxOk 4 ⟨1725, 1729, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_80 :
    b5ar_01a_evBoxOk 4 ⟨1729, 1733, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_81 :
    b5ar_01a_evBoxOk 4 ⟨1733, 1737, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_82 :
    b5ar_01a_evBoxOk 4 ⟨1737, 1741, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_83 :
    b5ar_01a_evBoxOk 4 ⟨1741, 1745, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_84 :
    b5ar_01a_evBoxOk 4 ⟨1745, 1749, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_85 :
    b5ar_01a_evBoxOk 4 ⟨1749, 1753, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_86 :
    b5ar_01a_evBoxOk 4 ⟨1753, 1757, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_87 :
    b5ar_01a_evBoxOk 4 ⟨1757, 1761, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_88 :
    b5ar_01a_evBoxOk 4 ⟨1761, 1765, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_89 :
    b5ar_01a_evBoxOk 4 ⟨1765, 1769, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_90 :
    b5ar_01a_evBoxOk 4 ⟨1769, 1773, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_91 :
    b5ar_01a_evBoxOk 4 ⟨1773, 1777, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_92 :
    b5ar_01a_evBoxOk 4 ⟨1777, 1781, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_93 :
    b5ar_01a_evBoxOk 4 ⟨1781, 1785, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_94 :
    b5ar_01a_evBoxOk 4 ⟨1785, 1789, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_95 :
    b5ar_01a_evBoxOk 4 ⟨1789, 1793, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_96 :
    b5ar_01a_evBoxOk 4 ⟨1793, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_97 :
    b5ar_01a_evBoxOk 4 ⟨1797, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_98 :
    b5ar_01a_evBoxOk 4 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_99 :
    b5ar_01a_evBoxOk 4 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_100 :
    b5ar_01a_evBoxOk 4 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_101 :
    b5ar_01a_evBoxOk 4 ⟨1813, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_102 :
    b5ar_01a_evBoxOk 4 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_103 :
    b5ar_01a_evBoxOk 4 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_104 :
    b5ar_01a_evBoxOk 4 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_105 :
    b5ar_01a_evBoxOk 4 ⟨1829, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_106 :
    b5ar_01a_evBoxOk 4 ⟨1833, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_107 :
    b5ar_01a_evBoxOk 4 ⟨1837, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_108 :
    b5ar_01a_evBoxOk 4 ⟨1841, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_109 :
    b5ar_01a_evBoxOk 4 ⟨1845, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_110 :
    b5ar_01a_evBoxOk 4 ⟨1849, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_111 :
    b5ar_01a_evBoxOk 4 ⟨1853, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_112 :
    b5ar_01a_evBoxOk 4 ⟨1857, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_113 :
    b5ar_01a_evBoxOk 4 ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_114 :
    b5ar_01a_evBoxOk 4 ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_115 :
    b5ar_01a_evBoxOk 4 ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_116 :
    b5ar_01a_evBoxOk 4 ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_117 :
    b5ar_01a_evBoxOk 4 ⟨1877, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_118 :
    b5ar_01a_evBoxOk 4 ⟨1881, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_119 :
    b5ar_01a_evBoxOk 4 ⟨1885, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_120 :
    b5ar_01a_evBoxOk 4 ⟨1889, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_121 :
    b5ar_01a_evBoxOk 4 ⟨1893, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_122 :
    b5ar_01a_evBoxOk 4 ⟨1897, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_123 :
    b5ar_01a_evBoxOk 4 ⟨1901, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_124 :
    b5ar_01a_evBoxOk 4 ⟨1905, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_125 :
    b5ar_01a_evBoxOk 4 ⟨1909, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_126 :
    b5ar_01a_evBoxOk 4 ⟨1913, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_127 :
    b5ar_01a_evBoxOk 4 ⟨1917, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_128 :
    b5ar_01a_evBoxOk 4 ⟨1921, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_129 :
    b5ar_01a_evBoxOk 4 ⟨1925, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_130 :
    b5ar_01a_evBoxOk 4 ⟨1929, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_131 :
    b5ar_01a_evBoxOk 4 ⟨1933, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_132 :
    b5ar_01a_evBoxOk 4 ⟨1937, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_133 :
    b5ar_01a_evBoxOk 4 ⟨1941, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_134 :
    b5ar_01a_evBoxOk 4 ⟨1945, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_135 :
    b5ar_01a_evBoxOk 4 ⟨1949, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_136 :
    b5ar_01a_evBoxOk 4 ⟨1953, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_137 :
    b5ar_01a_evBoxOk 4 ⟨1957, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_138 :
    b5ar_01a_evBoxOk 4 ⟨1961, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_139 :
    b5ar_01a_evBoxOk 4 ⟨1965, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_140 :
    b5ar_01a_evBoxOk 4 ⟨1969, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_141 :
    b5ar_01a_evBoxOk 4 ⟨1973, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_142 :
    b5ar_01a_evBoxOk 4 ⟨1977, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_143 :
    b5ar_01a_evBoxOk 4 ⟨1981, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_144 :
    b5ar_01a_evBoxOk 4 ⟨1985, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_145 :
    b5ar_01a_evBoxOk 4 ⟨1989, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_146 :
    b5ar_01a_evBoxOk 4 ⟨1993, 1997, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_147 :
    b5ar_01a_evBoxOk 4 ⟨1997, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_148 :
    b5ar_01a_evBoxOk 4 ⟨2001, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_149 :
    b5ar_01a_evBoxOk 4 ⟨2005, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_150 :
    b5ar_01a_evBoxOk 4 ⟨2009, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_151 :
    b5ar_01a_evBoxOk 4 ⟨2013, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_152 :
    b5ar_01a_evBoxOk 4 ⟨2017, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_153 :
    b5ar_01a_evBoxOk 4 ⟨2021, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_154 :
    b5ar_01a_evBoxOk 4 ⟨2025, 2029, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_155 :
    b5ar_01a_evBoxOk 4 ⟨2029, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_156 :
    b5ar_01a_evBoxOk 4 ⟨2033, 2037, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_157 :
    b5ar_01a_evBoxOk 4 ⟨2037, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_158 :
    b5ar_01a_evBoxOk 4 ⟨2041, 2045, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_159 :
    b5ar_01a_evBoxOk 4 ⟨2045, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_160 :
    b5ar_01a_evBoxOk 4 ⟨2049, 2053, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_161 :
    b5ar_01a_evBoxOk 4 ⟨2053, 2057, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_162 :
    b5ar_01a_evBoxOk 4 ⟨2057, 2061, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_163 :
    b5ar_01a_evBoxOk 4 ⟨2061, 2065, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_164 :
    b5ar_01a_evBoxOk 4 ⟨2065, 2069, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_165 :
    b5ar_01a_evBoxOk 4 ⟨2069, 2073, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_166 :
    b5ar_01a_evBoxOk 4 ⟨2073, 2077, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_167 :
    b5ar_01a_evBoxOk 4 ⟨2077, 2081, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_168 :
    b5ar_01a_evBoxOk 4 ⟨2081, 2085, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_169 :
    b5ar_01a_evBoxOk 4 ⟨2085, 2089, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_170 :
    b5ar_01a_evBoxOk 4 ⟨2089, 2093, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_171 :
    b5ar_01a_evBoxOk 4 ⟨2093, 2097, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_172 :
    b5ar_01a_evBoxOk 4 ⟨2097, 2101, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_173 :
    b5ar_01a_evBoxOk 4 ⟨2101, 2105, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_174 :
    b5ar_01a_evBoxOk 4 ⟨2105, 2109, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_175 :
    b5ar_01a_evBoxOk 4 ⟨2109, 2113, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_176 :
    b5ar_01a_evBoxOk 4 ⟨2113, 2117, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_177 :
    b5ar_01a_evBoxOk 4 ⟨2117, 2121, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_178 :
    b5ar_01a_evBoxOk 4 ⟨2121, 2125, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_179 :
    b5ar_01a_evBoxOk 4 ⟨2125, 2129, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_180 :
    b5ar_01a_evBoxOk 4 ⟨2129, 2133, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_181 :
    b5ar_01a_evBoxOk 4 ⟨2133, 2137, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_182 :
    b5ar_01a_evBoxOk 4 ⟨2137, 2141, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_183 :
    b5ar_01a_evBoxOk 4 ⟨2141, 2145, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_184 :
    b5ar_01a_evBoxOk 4 ⟨2145, 2149, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_185 :
    b5ar_01a_evBoxOk 4 ⟨2149, 2153, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_186 :
    b5ar_01a_evBoxOk 4 ⟨2153, 2157, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_187 :
    b5ar_01a_evBoxOk 4 ⟨2157, 2161, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_188 :
    b5ar_01a_evBoxOk 4 ⟨2161, 2165, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_189 :
    b5ar_01a_evBoxOk 4 ⟨2165, 2169, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_190 :
    b5ar_01a_evBoxOk 4 ⟨2169, 2173, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_191 :
    b5ar_01a_evBoxOk 4 ⟨2173, 2177, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_192 :
    b5ar_01a_evBoxOk 4 ⟨2177, 2181, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_193 :
    b5ar_01a_evBoxOk 4 ⟨2181, 2185, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_194 :
    b5ar_01a_evBoxOk 4 ⟨2185, 2189, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_195 :
    b5ar_01a_evBoxOk 4 ⟨2189, 2193, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_196 :
    b5ar_01a_evBoxOk 4 ⟨2193, 2197, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_197 :
    b5ar_01a_evBoxOk 4 ⟨2197, 2201, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_198 :
    b5ar_01a_evBoxOk 4 ⟨2201, 2205, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_199 :
    b5ar_01a_evBoxOk 4 ⟨2205, 2209, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_200 :
    b5ar_01a_evBoxOk 4 ⟨2209, 2213, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_201 :
    b5ar_01a_evBoxOk 4 ⟨2213, 2217, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_202 :
    b5ar_01a_evBoxOk 4 ⟨2217, 2221, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_203 :
    b5ar_01a_evBoxOk 4 ⟨2221, 2225, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_204 :
    b5ar_01a_evBoxOk 4 ⟨2225, 2229, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_205 :
    b5ar_01a_evBoxOk 4 ⟨2229, 2233, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_206 :
    b5ar_01a_evBoxOk 4 ⟨2233, 2237, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_207 :
    b5ar_01a_evBoxOk 4 ⟨2237, 2241, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_208 :
    b5ar_01a_evBoxOk 4 ⟨2241, 2245, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_209 :
    b5ar_01a_evBoxOk 4 ⟨2245, 2249, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_210 :
    b5ar_01a_evBoxOk 4 ⟨2249, 2253, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_211 :
    b5ar_01a_evBoxOk 4 ⟨2253, 2257, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_212 :
    b5ar_01a_evBoxOk 4 ⟨2257, 2261, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_213 :
    b5ar_01a_evBoxOk 4 ⟨2261, 2265, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_214 :
    b5ar_01a_evBoxOk 4 ⟨2265, 2269, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_215 :
    b5ar_01a_evBoxOk 4 ⟨2269, 2273, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_216 :
    b5ar_01a_evBoxOk 4 ⟨2273, 2277, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_217 :
    b5ar_01a_evBoxOk 4 ⟨2277, 2281, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_218 :
    b5ar_01a_evBoxOk 4 ⟨2281, 2285, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_219 :
    b5ar_01a_evBoxOk 4 ⟨2285, 2289, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_220 :
    b5ar_01a_evBoxOk 4 ⟨2289, 2293, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_221 :
    b5ar_01a_evBoxOk 4 ⟨2293, 2297, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_222 :
    b5ar_01a_evBoxOk 4 ⟨2297, 2301, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_223 :
    b5ar_01a_evBoxOk 4 ⟨2301, 2305, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_224 :
    b5ar_01a_evBoxOk 4 ⟨2305, 2309, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_225 :
    b5ar_01a_evBoxOk 4 ⟨2309, 2313, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_226 :
    b5ar_01a_evBoxOk 4 ⟨2313, 2317, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_227 :
    b5ar_01a_evBoxOk 4 ⟨2317, 2321, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_228 :
    b5ar_01a_evBoxOk 4 ⟨2321, 2325, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_229 :
    b5ar_01a_evBoxOk 4 ⟨2325, 2329, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_230 :
    b5ar_01a_evBoxOk 4 ⟨2329, 2333, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_231 :
    b5ar_01a_evBoxOk 4 ⟨2333, 2337, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_232 :
    b5ar_01a_evBoxOk 4 ⟨2337, 2341, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_233 :
    b5ar_01a_evBoxOk 4 ⟨2341, 2345, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_234 :
    b5ar_01a_evBoxOk 4 ⟨2345, 2349, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_235 :
    b5ar_01a_evBoxOk 4 ⟨2349, 2353, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_236 :
    b5ar_01a_evBoxOk 4 ⟨2353, 2357, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_237 :
    b5ar_01a_evBoxOk 4 ⟨2357, 2361, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_238 :
    b5ar_01a_evBoxOk 4 ⟨2361, 2365, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_239 :
    b5ar_01a_evBoxOk 4 ⟨2365, 2369, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_240 :
    b5ar_01a_evBoxOk 4 ⟨2369, 2373, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_241 :
    b5ar_01a_evBoxOk 4 ⟨2373, 2377, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_242 :
    b5ar_01a_evBoxOk 4 ⟨2377, 2381, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_243 :
    b5ar_01a_evBoxOk 4 ⟨2381, 2385, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_244 :
    b5ar_01a_evBoxOk 4 ⟨2385, 2389, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_245 :
    b5ar_01a_evBoxOk 4 ⟨2389, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_246 :
    b5ar_01a_evBoxOk 4 ⟨2393, 2397, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_247 :
    b5ar_01a_evBoxOk 4 ⟨2397, 2401, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_248 :
    b5ar_01a_evBoxOk 4 ⟨2401, 2405, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_249 :
    b5ar_01a_evBoxOk 4 ⟨2405, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_250 :
    b5ar_01a_evBoxOk 4 ⟨2409, 2413, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_251 :
    b5ar_01a_evBoxOk 4 ⟨2413, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_252 :
    b5ar_01a_evBoxOk 4 ⟨2417, 2421, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_253 :
    b5ar_01a_evBoxOk 4 ⟨2421, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_254 :
    b5ar_01a_evBoxOk 4 ⟨2425, 2429, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_255 :
    b5ar_01a_evBoxOk 4 ⟨2429, 2433, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_256 :
    b5ar_01a_evBoxOk 4 ⟨2433, 2437, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_257 :
    b5ar_01a_evBoxOk 4 ⟨2437, 2441, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_258 :
    b5ar_01a_evBoxOk 4 ⟨2441, 2445, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_259 :
    b5ar_01a_evBoxOk 4 ⟨2445, 2449, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_260 :
    b5ar_01a_evBoxOk 4 ⟨2449, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_261 :
    b5ar_01a_evBoxOk 4 ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_262 :
    b5ar_01a_evBoxOk 4 ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_263 :
    b5ar_01a_evBoxOk 4 ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_264 :
    b5ar_01a_evBoxOk 4 ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_265 :
    b5ar_01a_evBoxOk 4 ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_266 :
    b5ar_01a_evBoxOk 4 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_267 :
    b5ar_01a_evBoxOk 4 ⟨2477, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_268 :
    b5ar_01a_evBoxOk 4 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_269 :
    b5ar_01a_evBoxOk 4 ⟨2485, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_270 :
    b5ar_01a_evBoxOk 4 ⟨2489, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_271 :
    b5ar_01a_evBoxOk 4 ⟨2493, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_272 :
    b5ar_01a_evBoxOk 4 ⟨2497, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_273 :
    b5ar_01a_evBoxOk 4 ⟨2501, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_274 :
    b5ar_01a_evBoxOk 4 ⟨2505, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_275 :
    b5ar_01a_evBoxOk 4 ⟨2509, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_276 :
    b5ar_01a_evBoxOk 4 ⟨2513, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_277 :
    b5ar_01a_evBoxOk 4 ⟨2517, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_278 :
    b5ar_01a_evBoxOk 4 ⟨2521, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_279 :
    b5ar_01a_evBoxOk 4 ⟨2525, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_280 :
    b5ar_01a_evBoxOk 4 ⟨2529, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_281 :
    b5ar_01a_evBoxOk 4 ⟨2533, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_282 :
    b5ar_01a_evBoxOk 4 ⟨2537, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_283 :
    b5ar_01a_evBoxOk 4 ⟨2541, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_284 :
    b5ar_01a_evBoxOk 4 ⟨2545, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_285 :
    b5ar_01a_evBoxOk 4 ⟨2549, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_286 :
    b5ar_01a_evBoxOk 4 ⟨2553, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_287 :
    b5ar_01a_evBoxOk 4 ⟨2557, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_288 :
    b5ar_01a_evBoxOk 4 ⟨2561, 2565, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_289 :
    b5ar_01a_evBoxOk 4 ⟨2565, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_290 :
    b5ar_01a_evBoxOk 4 ⟨2569, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_291 :
    b5ar_01a_evBoxOk 4 ⟨2573, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_292 :
    b5ar_01a_evBoxOk 4 ⟨2577, 2581, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_293 :
    b5ar_01a_evBoxOk 4 ⟨2581, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_294 :
    b5ar_01a_evBoxOk 4 ⟨2585, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_295 :
    b5ar_01a_evBoxOk 4 ⟨2589, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_296 :
    b5ar_01a_evBoxOk 4 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_297 :
    b5ar_01a_evBoxOk 4 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_298 :
    b5ar_01a_evBoxOk 4 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_299 :
    b5ar_01a_evBoxOk 4 ⟨2605, 2609, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_300 :
    b5ar_01a_evBoxOk 4 ⟨2609, 2613, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_301 :
    b5ar_01a_evBoxOk 4 ⟨2613, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_302 :
    b5ar_01a_evBoxOk 4 ⟨2617, 2621, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_303 :
    b5ar_01a_evBoxOk 4 ⟨2621, 2625, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_304 :
    b5ar_01a_evBoxOk 4 ⟨2625, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_305 :
    b5ar_01a_evBoxOk 4 ⟨2629, 2633, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_306 :
    b5ar_01a_evBoxOk 4 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_307 :
    b5ar_01a_evBoxOk 4 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_308 :
    b5ar_01a_evBoxOk 4 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_309 :
    b5ar_01a_evBoxOk 4 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_310 :
    b5ar_01a_evBoxOk 4 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_311 :
    b5ar_01a_evBoxOk 4 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_312 :
    b5ar_01a_evBoxOk 4 ⟨2657, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_313 :
    b5ar_01a_evBoxOk 4 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_314 :
    b5ar_01a_evBoxOk 4 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_315 :
    b5ar_01a_evBoxOk 4 ⟨2669, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_316 :
    b5ar_01a_evBoxOk 4 ⟨2673, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_317 :
    b5ar_01a_evBoxOk 4 ⟨2677, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_318 :
    b5ar_01a_evBoxOk 4 ⟨2681, 2689, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_319 :
    b5ar_01a_evBoxOk 4 ⟨2689, 2697, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_320 :
    b5ar_01a_evBoxOk 4 ⟨2697, 2705, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_321 :
    b5ar_01a_evBoxOk 4 ⟨2705, 2713, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_322 :
    b5ar_01a_evBoxOk 4 ⟨2713, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_323 :
    b5ar_01a_evBoxOk 4 ⟨2721, 2729, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_324 :
    b5ar_01a_evBoxOk 4 ⟨2729, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_325 :
    b5ar_01a_evBoxOk 4 ⟨2737, 2745, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_326 :
    b5ar_01a_evBoxOk 4 ⟨2745, 2753, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_327 :
    b5ar_01a_evBoxOk 4 ⟨2753, 2761, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_328 :
    b5ar_01a_evBoxOk 4 ⟨2761, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_329 :
    b5ar_01a_evBoxOk 4 ⟨2769, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_330 :
    b5ar_01a_evBoxOk 4 ⟨2777, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_331 :
    b5ar_01a_evBoxOk 4 ⟨2785, 2793, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_332 :
    b5ar_01a_evBoxOk 4 ⟨2793, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_333 :
    b5ar_01a_evBoxOk 4 ⟨2801, 2809, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_334 :
    b5ar_01a_evBoxOk 4 ⟨2809, 2817, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_335 :
    b5ar_01a_evBoxOk 4 ⟨2817, 2825, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_336 :
    b5ar_01a_evBoxOk 4 ⟨2825, 2833, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_337 :
    b5ar_01a_evBoxOk 4 ⟨2833, 2841, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_338 :
    b5ar_01a_evBoxOk 4 ⟨2841, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_339 :
    b5ar_01a_evBoxOk 4 ⟨2849, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_340 :
    b5ar_01a_evBoxOk 4 ⟨2857, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_341 :
    b5ar_01a_evBoxOk 4 ⟨2865, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_342 :
    b5ar_01a_evBoxOk 4 ⟨2873, 2881, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_343 :
    b5ar_01a_evBoxOk 4 ⟨2881, 2889, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_344 :
    b5ar_01a_evBoxOk 4 ⟨2889, 2897, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_345 :
    b5ar_01a_evBoxOk 4 ⟨2897, 2905, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_346 :
    b5ar_01a_evBoxOk 4 ⟨2905, 2921, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_347 :
    b5ar_01a_evBoxOk 4 ⟨2921, 2937, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_348 :
    b5ar_01a_evBoxOk 4 ⟨2937, 2953, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_349 :
    b5ar_01a_evBoxOk 4 ⟨2953, 2969, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_350 :
    b5ar_01a_evBoxOk 4 ⟨2969, 2985, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_351 :
    b5ar_01a_evBoxOk 4 ⟨2985, 3001, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_352 :
    b5ar_01a_evBoxOk 4 ⟨3001, 3017, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_353 :
    b5ar_01a_evBoxOk 4 ⟨3017, 3033, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_354 :
    b5ar_01a_evBoxOk 4 ⟨3033, 3049, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_355 :
    b5ar_01a_evBoxOk 4 ⟨3049, 3065, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_356 :
    b5ar_01a_evBoxOk 4 ⟨3065, 3081, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_357 :
    b5ar_01a_evBoxOk 4 ⟨3081, 3097, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_358 :
    b5ar_01a_evBoxOk 4 ⟨3097, 3113, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_359 :
    b5ar_01a_evBoxOk 4 ⟨3113, 3129, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_360 :
    b5ar_01a_evBoxOk 4 ⟨3129, 3145, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_361 :
    b5ar_01a_evBoxOk 4 ⟨3145, 3161, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_362 :
    b5ar_01a_evBoxOk 4 ⟨3161, 3177, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_363 :
    b5ar_01a_evBoxOk 4 ⟨3177, 3193, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_364 :
    b5ar_01a_evBoxOk 4 ⟨3193, 3209, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_365 :
    b5ar_01a_evBoxOk 4 ⟨3209, 3225, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_366 :
    b5ar_01a_evBoxOk 4 ⟨3225, 3241, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_367 :
    b5ar_01a_evBoxOk 4 ⟨3241, 3257, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_368 :
    b5ar_01a_evBoxOk 4 ⟨3257, 3273, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_369 :
    b5ar_01a_evBoxOk 4 ⟨3273, 3289, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_370 :
    b5ar_01a_evBoxOk 4 ⟨3289, 3321, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_371 :
    b5ar_01a_evBoxOk 4 ⟨3321, 3353, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_372 :
    b5ar_01a_evBoxOk 4 ⟨3353, 3385, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_373 :
    b5ar_01a_evBoxOk 4 ⟨3385, 3417, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_374 :
    b5ar_01a_evBoxOk 4 ⟨3417, 3449, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_375 :
    b5ar_01a_evBoxOk 4 ⟨3449, 3481, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_376 :
    b5ar_01a_evBoxOk 4 ⟨3481, 3513, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_377 :
    b5ar_01a_evBoxOk 4 ⟨3513, 3545, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_378 :
    b5ar_01a_evBoxOk 4 ⟨3545, 3577, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_379 :
    b5ar_01a_evBoxOk 4 ⟨3577, 3609, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_380 :
    b5ar_01a_evBoxOk 4 ⟨3609, 3641, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_381 :
    b5ar_01a_evBoxOk 4 ⟨3641, 3673, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_382 :
    b5ar_01a_evBoxOk 4 ⟨3673, 3705, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_383 :
    b5ar_01a_evBoxOk 4 ⟨3705, 3737, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_384 :
    b5ar_01a_evBoxOk 4 ⟨3737, 3769, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_385 :
    b5ar_01a_evBoxOk 4 ⟨3769, 3801, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_386 :
    b5ar_01a_evBoxOk 4 ⟨3801, 3833, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_387 :
    b5ar_01a_evBoxOk 4 ⟨3833, 3865, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_388 :
    b5ar_01a_evBoxOk 4 ⟨3865, 3897, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_389 :
    b5ar_01a_evBoxOk 4 ⟨3897, 3929, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_390 :
    b5ar_01a_evBoxOk 4 ⟨3929, 3961, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_391 :
    b5ar_01a_evBoxOk 4 ⟨3961, 3993, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_392 :
    b5ar_01a_evBoxOk 4 ⟨3993, 4057, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_393 :
    b5ar_01a_evBoxOk 4 ⟨4057, 4121, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_394 :
    b5ar_01a_evBoxOk 4 ⟨4121, 4185, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_395 :
    b5ar_01a_evBoxOk 4 ⟨4185, 4249, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_396 :
    b5ar_01a_evBoxOk 4 ⟨4249, 4313, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_397 :
    b5ar_01a_evBoxOk 4 ⟨4313, 4377, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_398 :
    b5ar_01a_evBoxOk 4 ⟨4377, 4441, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_399 :
    b5ar_01a_evBoxOk 4 ⟨4441, 4505, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_400 :
    b5ar_01a_evBoxOk 4 ⟨4505, 4569, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_401 :
    b5ar_01a_evBoxOk 4 ⟨4569, 4633, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_402 :
    b5ar_01a_evBoxOk 4 ⟨4633, 4697, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_403 :
    b5ar_01a_evBoxOk 4 ⟨4697, 4761, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_404 :
    b5ar_01a_evBoxOk 4 ⟨4761, 4825, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_405 :
    b5ar_01a_evBoxOk 4 ⟨4825, 4889, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_406 :
    b5ar_01a_evBoxOk 4 ⟨4889, 4953, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_407 :
    b5ar_01a_evBoxOk 4 ⟨4953, 5017, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_408 :
    b5ar_01a_evBoxOk 4 ⟨5017, 5081, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_409 :
    b5ar_01a_evBoxOk 4 ⟨5081, 5145, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_410 :
    b5ar_01a_evBoxOk 4 ⟨5145, 5209, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_411 :
    b5ar_01a_evBoxOk 4 ⟨5209, 5273, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_412 :
    b5ar_01a_evBoxOk 4 ⟨5273, 5337, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_413 :
    b5ar_01a_evBoxOk 4 ⟨5337, 5465, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_414 :
    b5ar_01a_evBoxOk 4 ⟨5465, 5593, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_415 :
    b5ar_01a_evBoxOk 4 ⟨5593, 5721, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_416 :
    b5ar_01a_evBoxOk 4 ⟨5721, 5849, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_417 :
    b5ar_01a_evBoxOk 4 ⟨5849, 5977, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_418 :
    b5ar_01a_evBoxOk 4 ⟨5977, 6105, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_419 :
    b5ar_01a_evBoxOk 4 ⟨6105, 6233, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_420 :
    b5ar_01a_evBoxOk 4 ⟨6233, 6361, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_421 :
    b5ar_01a_evBoxOk 4 ⟨6361, 6489, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_422 :
    b5ar_01a_evBoxOk 4 ⟨6489, 6617, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_423 :
    b5ar_01a_evBoxOk 4 ⟨6617, 6745, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_424 :
    b5ar_01a_evBoxOk 4 ⟨6745, 6873, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_425 :
    b5ar_01a_evBoxOk 4 ⟨6873, 7001, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_426 :
    b5ar_01a_evBoxOk 4 ⟨7001, 7129, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_427 :
    b5ar_01a_evBoxOk 4 ⟨7129, 7257, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_428 :
    b5ar_01a_evBoxOk 4 ⟨7257, 7385, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_429 :
    b5ar_01a_evBoxOk 4 ⟨7385, 7513, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_430 :
    b5ar_01a_evBoxOk 4 ⟨7513, 7641, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_431 :
    b5ar_01a_evBoxOk 4 ⟨7641, 7769, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_432 :
    b5ar_01a_evBoxOk 4 ⟨7769, 7897, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_433 :
    b5ar_01a_evBoxOk 4 ⟨7897, 8025, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_434 :
    b5ar_01a_evBoxOk 4 ⟨8025, 8153, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_435 :
    b5ar_01a_evBoxOk 4 ⟨8153, 8409, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_436 :
    b5ar_01a_evBoxOk 4 ⟨8409, 8665, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_437 :
    b5ar_01a_evBoxOk 4 ⟨8665, 8921, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_438 :
    b5ar_01a_evBoxOk 4 ⟨8921, 9177, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_439 :
    b5ar_01a_evBoxOk 4 ⟨9177, 9433, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_440 :
    b5ar_01a_evBoxOk 4 ⟨9433, 9689, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_441 :
    b5ar_01a_evBoxOk 4 ⟨9689, 9945, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_442 :
    b5ar_01a_evBoxOk 4 ⟨9945, 10201, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_443 :
    b5ar_01a_evBoxOk 4 ⟨10201, 10457, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_444 :
    b5ar_01a_evBoxOk 4 ⟨10457, 10713, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_445 :
    b5ar_01a_evBoxOk 4 ⟨10713, 10969, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_446 :
    b5ar_01a_evBoxOk 4 ⟨10969, 11225, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_447 :
    b5ar_01a_evBoxOk 4 ⟨11225, 11481, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_448 :
    b5ar_01a_evBoxOk 4 ⟨11481, 11737, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_449 :
    b5ar_01a_evBoxOk 4 ⟨11737, 11993, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_450 :
    b5ar_01a_evBoxOk 4 ⟨11993, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5ar_01a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      1625 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      5 1 (b5ar_01a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_59 <|
  hr
private theorem b5ar_01a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      1889 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      1625 256 (b5ar_01a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_119 <|
  hr
private theorem b5ar_01a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      2129 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      1889 256 (b5ar_01a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_179 <|
  hr
private theorem b5ar_01a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      2369 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      2129 256 (b5ar_01a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_239 <|
  hr
private theorem b5ar_01a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      2609 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      2369 256 (b5ar_01a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_299 <|
  hr
private theorem b5ar_01a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      3129 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      2609 256 (b5ar_01a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_359 <|
  hr
private theorem b5ar_01a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      6233 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      3129 256 (b5ar_01a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_419 <|
  hr
private theorem b5ar_01a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      6233 256 b5ar_01a_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_01a_ev4_450 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5ar_01a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_01a_m11 b5ar_01a_m12 b5ar_01a_m22
      b5ar_01a_m11Col b5ar_01a_m12Col b5ar_01a_m22Col
      b5ar_01a_hsI b5ar_01a_hσI b5ar_01a_heI
      4 48 1
      5 1 b5ar_01a_ev4_boxes = true :=
  b5ar_01a_ev4_ok_s0 <|
  b5ar_01a_ev4_ok_s1 <|
  b5ar_01a_ev4_ok_s2 <|
  b5ar_01a_ev4_ok_s3 <|
  b5ar_01a_ev4_ok_s4 <|
  b5ar_01a_ev4_ok_s5 <|
  b5ar_01a_ev4_ok_s6 <|
  b5ar_01a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
