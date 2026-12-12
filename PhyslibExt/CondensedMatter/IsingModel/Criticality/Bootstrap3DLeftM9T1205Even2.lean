/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1205Core

/-!
# Mixed Even Chunk 2 for `[0.516,0.517]x[1.4065,1.407]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t12_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_05_ev4_0 :
    m9t12_05_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_1 :
    m9t12_05_evBoxOk 4 ⟨1281, 1283, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_2 :
    m9t12_05_evBoxOk 4 ⟨1283, 1287, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_3 :
    m9t12_05_evBoxOk 4 ⟨1287, 1295, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_4 :
    m9t12_05_evBoxOk 4 ⟨1295, 1303, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_5 :
    m9t12_05_evBoxOk 4 ⟨1303, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_6 :
    m9t12_05_evBoxOk 4 ⟨1311, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_7 :
    m9t12_05_evBoxOk 4 ⟨1319, 1327, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_8 :
    m9t12_05_evBoxOk 4 ⟨1327, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_9 :
    m9t12_05_evBoxOk 4 ⟨1331, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_10 :
    m9t12_05_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_11 :
    m9t12_05_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_12 :
    m9t12_05_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_13 :
    m9t12_05_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_14 :
    m9t12_05_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_15 :
    m9t12_05_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_16 :
    m9t12_05_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_17 :
    m9t12_05_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_18 :
    m9t12_05_evBoxOk 4 ⟨1367, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_19 :
    m9t12_05_evBoxOk 4 ⟨1371, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_20 :
    m9t12_05_evBoxOk 4 ⟨1375, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_21 :
    m9t12_05_evBoxOk 4 ⟨1379, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_22 :
    m9t12_05_evBoxOk 4 ⟨1383, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_23 :
    m9t12_05_evBoxOk 4 ⟨1387, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_24 :
    m9t12_05_evBoxOk 4 ⟨1391, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_25 :
    m9t12_05_evBoxOk 4 ⟨1395, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_26 :
    m9t12_05_evBoxOk 4 ⟨1399, 1403, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_27 :
    m9t12_05_evBoxOk 4 ⟨1403, 1407, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_28 :
    m9t12_05_evBoxOk 4 ⟨1407, 1415, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_29 :
    m9t12_05_evBoxOk 4 ⟨1415, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_30 :
    m9t12_05_evBoxOk 4 ⟨1423, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_31 :
    m9t12_05_evBoxOk 4 ⟨1431, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_32 :
    m9t12_05_evBoxOk 4 ⟨1439, 1447, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_33 :
    m9t12_05_evBoxOk 4 ⟨1447, 1455, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_34 :
    m9t12_05_evBoxOk 4 ⟨1455, 1463, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_35 :
    m9t12_05_evBoxOk 4 ⟨1463, 1471, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_36 :
    m9t12_05_evBoxOk 4 ⟨1471, 1479, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_37 :
    m9t12_05_evBoxOk 4 ⟨1479, 1487, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_38 :
    m9t12_05_evBoxOk 4 ⟨1487, 1495, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_39 :
    m9t12_05_evBoxOk 4 ⟨1495, 1503, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_40 :
    m9t12_05_evBoxOk 4 ⟨1503, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_41 :
    m9t12_05_evBoxOk 4 ⟨1511, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_42 :
    m9t12_05_evBoxOk 4 ⟨1519, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_43 :
    m9t12_05_evBoxOk 4 ⟨1527, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_44 :
    m9t12_05_evBoxOk 4 ⟨1535, 1543, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_45 :
    m9t12_05_evBoxOk 4 ⟨1543, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_46 :
    m9t12_05_evBoxOk 4 ⟨1551, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_47 :
    m9t12_05_evBoxOk 4 ⟨1559, 1567, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_48 :
    m9t12_05_evBoxOk 4 ⟨1567, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_49 :
    m9t12_05_evBoxOk 4 ⟨1575, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_50 :
    m9t12_05_evBoxOk 4 ⟨1583, 1591, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_51 :
    m9t12_05_evBoxOk 4 ⟨1591, 1599, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_52 :
    m9t12_05_evBoxOk 4 ⟨1599, 1607, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_53 :
    m9t12_05_evBoxOk 4 ⟨1607, 1615, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_54 :
    m9t12_05_evBoxOk 4 ⟨1615, 1623, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_55 :
    m9t12_05_evBoxOk 4 ⟨1623, 1631, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_56 :
    m9t12_05_evBoxOk 4 ⟨1631, 1639, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_57 :
    m9t12_05_evBoxOk 4 ⟨1639, 1647, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_58 :
    m9t12_05_evBoxOk 4 ⟨1647, 1655, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_59 :
    m9t12_05_evBoxOk 4 ⟨1655, 1663, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_60 :
    m9t12_05_evBoxOk 4 ⟨1663, 1671, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_61 :
    m9t12_05_evBoxOk 4 ⟨1671, 1679, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_62 :
    m9t12_05_evBoxOk 4 ⟨1679, 1687, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_63 :
    m9t12_05_evBoxOk 4 ⟨1687, 1695, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_64 :
    m9t12_05_evBoxOk 4 ⟨1695, 1703, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_65 :
    m9t12_05_evBoxOk 4 ⟨1703, 1711, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_66 :
    m9t12_05_evBoxOk 4 ⟨1711, 1719, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_67 :
    m9t12_05_evBoxOk 4 ⟨1719, 1723, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_68 :
    m9t12_05_evBoxOk 4 ⟨1723, 1727, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_69 :
    m9t12_05_evBoxOk 4 ⟨1727, 1731, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_70 :
    m9t12_05_evBoxOk 4 ⟨1731, 1735, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_71 :
    m9t12_05_evBoxOk 4 ⟨1735, 1739, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_72 :
    m9t12_05_evBoxOk 4 ⟨1739, 1743, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_73 :
    m9t12_05_evBoxOk 4 ⟨1743, 1747, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_74 :
    m9t12_05_evBoxOk 4 ⟨1747, 1751, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_75 :
    m9t12_05_evBoxOk 4 ⟨1751, 1755, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_76 :
    m9t12_05_evBoxOk 4 ⟨1755, 1759, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_77 :
    m9t12_05_evBoxOk 4 ⟨1759, 1763, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_78 :
    m9t12_05_evBoxOk 4 ⟨1763, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_79 :
    m9t12_05_evBoxOk 4 ⟨1767, 1771, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_80 :
    m9t12_05_evBoxOk 4 ⟨1771, 1775, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_81 :
    m9t12_05_evBoxOk 4 ⟨1775, 1779, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_82 :
    m9t12_05_evBoxOk 4 ⟨1779, 1783, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_83 :
    m9t12_05_evBoxOk 4 ⟨1783, 1787, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_84 :
    m9t12_05_evBoxOk 4 ⟨1787, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_85 :
    m9t12_05_evBoxOk 4 ⟨1791, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_86 :
    m9t12_05_evBoxOk 4 ⟨1795, 1799, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_87 :
    m9t12_05_evBoxOk 4 ⟨1799, 1803, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_88 :
    m9t12_05_evBoxOk 4 ⟨1803, 1807, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_89 :
    m9t12_05_evBoxOk 4 ⟨1807, 1811, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_90 :
    m9t12_05_evBoxOk 4 ⟨1811, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_91 :
    m9t12_05_evBoxOk 4 ⟨1813, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_92 :
    m9t12_05_evBoxOk 4 ⟨1815, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_93 :
    m9t12_05_evBoxOk 4 ⟨1817, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_94 :
    m9t12_05_evBoxOk 4 ⟨1819, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_95 :
    m9t12_05_evBoxOk 4 ⟨1821, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_96 :
    m9t12_05_evBoxOk 4 ⟨1823, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_97 :
    m9t12_05_evBoxOk 4 ⟨1825, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_98 :
    m9t12_05_evBoxOk 4 ⟨1827, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_99 :
    m9t12_05_evBoxOk 4 ⟨1829, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_100 :
    m9t12_05_evBoxOk 4 ⟨1831, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_101 :
    m9t12_05_evBoxOk 4 ⟨1833, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_102 :
    m9t12_05_evBoxOk 4 ⟨1835, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_103 :
    m9t12_05_evBoxOk 4 ⟨1837, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_104 :
    m9t12_05_evBoxOk 4 ⟨1839, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_105 :
    m9t12_05_evBoxOk 4 ⟨1841, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_106 :
    m9t12_05_evBoxOk 4 ⟨1843, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_107 :
    m9t12_05_evBoxOk 4 ⟨1845, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_108 :
    m9t12_05_evBoxOk 4 ⟨1847, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_109 :
    m9t12_05_evBoxOk 4 ⟨1849, 1853, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_110 :
    m9t12_05_evBoxOk 4 ⟨1853, 1857, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_111 :
    m9t12_05_evBoxOk 4 ⟨1857, 1861, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_112 :
    m9t12_05_evBoxOk 4 ⟨1861, 1865, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_113 :
    m9t12_05_evBoxOk 4 ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_114 :
    m9t12_05_evBoxOk 4 ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_115 :
    m9t12_05_evBoxOk 4 ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_116 :
    m9t12_05_evBoxOk 4 ⟨1877, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_117 :
    m9t12_05_evBoxOk 4 ⟨1881, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_118 :
    m9t12_05_evBoxOk 4 ⟨1885, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_119 :
    m9t12_05_evBoxOk 4 ⟨1889, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_120 :
    m9t12_05_evBoxOk 4 ⟨1893, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_121 :
    m9t12_05_evBoxOk 4 ⟨1897, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_122 :
    m9t12_05_evBoxOk 4 ⟨1901, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_123 :
    m9t12_05_evBoxOk 4 ⟨1905, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_124 :
    m9t12_05_evBoxOk 4 ⟨1909, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_125 :
    m9t12_05_evBoxOk 4 ⟨1913, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_126 :
    m9t12_05_evBoxOk 4 ⟨1917, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_127 :
    m9t12_05_evBoxOk 4 ⟨1921, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_128 :
    m9t12_05_evBoxOk 4 ⟨1925, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_129 :
    m9t12_05_evBoxOk 4 ⟨1929, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_130 :
    m9t12_05_evBoxOk 4 ⟨1933, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_131 :
    m9t12_05_evBoxOk 4 ⟨1937, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_132 :
    m9t12_05_evBoxOk 4 ⟨1941, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_133 :
    m9t12_05_evBoxOk 4 ⟨1945, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_134 :
    m9t12_05_evBoxOk 4 ⟨1949, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_135 :
    m9t12_05_evBoxOk 4 ⟨1953, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_136 :
    m9t12_05_evBoxOk 4 ⟨1957, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_137 :
    m9t12_05_evBoxOk 4 ⟨1961, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_138 :
    m9t12_05_evBoxOk 4 ⟨1965, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_139 :
    m9t12_05_evBoxOk 4 ⟨1969, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_140 :
    m9t12_05_evBoxOk 4 ⟨1973, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_141 :
    m9t12_05_evBoxOk 4 ⟨1977, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_142 :
    m9t12_05_evBoxOk 4 ⟨1981, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_143 :
    m9t12_05_evBoxOk 4 ⟨1985, 1989, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_144 :
    m9t12_05_evBoxOk 4 ⟨1989, 1993, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_145 :
    m9t12_05_evBoxOk 4 ⟨1993, 1997, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_146 :
    m9t12_05_evBoxOk 4 ⟨1997, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_147 :
    m9t12_05_evBoxOk 4 ⟨2001, 2005, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_148 :
    m9t12_05_evBoxOk 4 ⟨2005, 2009, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_149 :
    m9t12_05_evBoxOk 4 ⟨2009, 2013, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_150 :
    m9t12_05_evBoxOk 4 ⟨2013, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_151 :
    m9t12_05_evBoxOk 4 ⟨2017, 2021, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_152 :
    m9t12_05_evBoxOk 4 ⟨2021, 2025, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_153 :
    m9t12_05_evBoxOk 4 ⟨2025, 2029, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_154 :
    m9t12_05_evBoxOk 4 ⟨2029, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_155 :
    m9t12_05_evBoxOk 4 ⟨2033, 2037, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_156 :
    m9t12_05_evBoxOk 4 ⟨2037, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_157 :
    m9t12_05_evBoxOk 4 ⟨2041, 2045, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_158 :
    m9t12_05_evBoxOk 4 ⟨2045, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_159 :
    m9t12_05_evBoxOk 4 ⟨2049, 2053, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_160 :
    m9t12_05_evBoxOk 4 ⟨2053, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_161 :
    m9t12_05_evBoxOk 4 ⟨2057, 2061, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_162 :
    m9t12_05_evBoxOk 4 ⟨2061, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_163 :
    m9t12_05_evBoxOk 4 ⟨2065, 2069, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_164 :
    m9t12_05_evBoxOk 4 ⟨2069, 2077, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_165 :
    m9t12_05_evBoxOk 4 ⟨2077, 2085, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_166 :
    m9t12_05_evBoxOk 4 ⟨2085, 2093, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_167 :
    m9t12_05_evBoxOk 4 ⟨2093, 2101, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_168 :
    m9t12_05_evBoxOk 4 ⟨2101, 2109, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_169 :
    m9t12_05_evBoxOk 4 ⟨2109, 2117, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_170 :
    m9t12_05_evBoxOk 4 ⟨2117, 2125, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_171 :
    m9t12_05_evBoxOk 4 ⟨2125, 2133, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_172 :
    m9t12_05_evBoxOk 4 ⟨2133, 2141, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_173 :
    m9t12_05_evBoxOk 4 ⟨2141, 2149, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_174 :
    m9t12_05_evBoxOk 4 ⟨2149, 2157, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_175 :
    m9t12_05_evBoxOk 4 ⟨2157, 2165, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_176 :
    m9t12_05_evBoxOk 4 ⟨2165, 2173, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_177 :
    m9t12_05_evBoxOk 4 ⟨2173, 2181, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_178 :
    m9t12_05_evBoxOk 4 ⟨2181, 2189, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_179 :
    m9t12_05_evBoxOk 4 ⟨2189, 2197, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_180 :
    m9t12_05_evBoxOk 4 ⟨2197, 2205, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_181 :
    m9t12_05_evBoxOk 4 ⟨2205, 2213, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_182 :
    m9t12_05_evBoxOk 4 ⟨2213, 2221, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_183 :
    m9t12_05_evBoxOk 4 ⟨2221, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_184 :
    m9t12_05_evBoxOk 4 ⟨2229, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_185 :
    m9t12_05_evBoxOk 4 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_186 :
    m9t12_05_evBoxOk 4 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_187 :
    m9t12_05_evBoxOk 4 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_188 :
    m9t12_05_evBoxOk 4 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_189 :
    m9t12_05_evBoxOk 4 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_190 :
    m9t12_05_evBoxOk 4 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_191 :
    m9t12_05_evBoxOk 4 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_192 :
    m9t12_05_evBoxOk 4 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_193 :
    m9t12_05_evBoxOk 4 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_194 :
    m9t12_05_evBoxOk 4 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_195 :
    m9t12_05_evBoxOk 4 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_196 :
    m9t12_05_evBoxOk 4 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_197 :
    m9t12_05_evBoxOk 4 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_198 :
    m9t12_05_evBoxOk 4 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_199 :
    m9t12_05_evBoxOk 4 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_200 :
    m9t12_05_evBoxOk 4 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_201 :
    m9t12_05_evBoxOk 4 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_202 :
    m9t12_05_evBoxOk 4 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_203 :
    m9t12_05_evBoxOk 4 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_204 :
    m9t12_05_evBoxOk 4 ⟨2389, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_205 :
    m9t12_05_evBoxOk 4 ⟨2397, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_206 :
    m9t12_05_evBoxOk 4 ⟨2405, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_207 :
    m9t12_05_evBoxOk 4 ⟨2413, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_208 :
    m9t12_05_evBoxOk 4 ⟨2421, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_209 :
    m9t12_05_evBoxOk 4 ⟨2429, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_210 :
    m9t12_05_evBoxOk 4 ⟨2437, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_211 :
    m9t12_05_evBoxOk 4 ⟨2445, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_212 :
    m9t12_05_evBoxOk 4 ⟨2453, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_213 :
    m9t12_05_evBoxOk 4 ⟨2461, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_214 :
    m9t12_05_evBoxOk 4 ⟨2469, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_215 :
    m9t12_05_evBoxOk 4 ⟨2477, 2485, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_216 :
    m9t12_05_evBoxOk 4 ⟨2485, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_217 :
    m9t12_05_evBoxOk 4 ⟨2493, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_218 :
    m9t12_05_evBoxOk 4 ⟨2501, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_219 :
    m9t12_05_evBoxOk 4 ⟨2509, 2517, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_220 :
    m9t12_05_evBoxOk 4 ⟨2517, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_221 :
    m9t12_05_evBoxOk 4 ⟨2525, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_222 :
    m9t12_05_evBoxOk 4 ⟨2533, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_223 :
    m9t12_05_evBoxOk 4 ⟨2541, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_224 :
    m9t12_05_evBoxOk 4 ⟨2549, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_225 :
    m9t12_05_evBoxOk 4 ⟨2557, 2565, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_226 :
    m9t12_05_evBoxOk 4 ⟨2565, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_227 :
    m9t12_05_evBoxOk 4 ⟨2573, 2581, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_228 :
    m9t12_05_evBoxOk 4 ⟨2581, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_229 :
    m9t12_05_evBoxOk 4 ⟨2589, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_230 :
    m9t12_05_evBoxOk 4 ⟨2597, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_231 :
    m9t12_05_evBoxOk 4 ⟨2605, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_232 :
    m9t12_05_evBoxOk 4 ⟨2613, 2621, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_233 :
    m9t12_05_evBoxOk 4 ⟨2621, 2629, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_234 :
    m9t12_05_evBoxOk 4 ⟨2629, 2633, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_235 :
    m9t12_05_evBoxOk 4 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_236 :
    m9t12_05_evBoxOk 4 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_237 :
    m9t12_05_evBoxOk 4 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_238 :
    m9t12_05_evBoxOk 4 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_239 :
    m9t12_05_evBoxOk 4 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_240 :
    m9t12_05_evBoxOk 4 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_241 :
    m9t12_05_evBoxOk 4 ⟨2657, 2665, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_242 :
    m9t12_05_evBoxOk 4 ⟨2665, 2673, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_243 :
    m9t12_05_evBoxOk 4 ⟨2673, 2681, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_244 :
    m9t12_05_evBoxOk 4 ⟨2681, 2689, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_245 :
    m9t12_05_evBoxOk 4 ⟨2689, 2697, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_246 :
    m9t12_05_evBoxOk 4 ⟨2697, 2705, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_247 :
    m9t12_05_evBoxOk 4 ⟨2705, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_248 :
    m9t12_05_evBoxOk 4 ⟨2713, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_249 :
    m9t12_05_evBoxOk 4 ⟨2721, 2729, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_250 :
    m9t12_05_evBoxOk 4 ⟨2729, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_251 :
    m9t12_05_evBoxOk 4 ⟨2737, 2745, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_252 :
    m9t12_05_evBoxOk 4 ⟨2745, 2753, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_253 :
    m9t12_05_evBoxOk 4 ⟨2753, 2761, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_254 :
    m9t12_05_evBoxOk 4 ⟨2761, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_255 :
    m9t12_05_evBoxOk 4 ⟨2769, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_256 :
    m9t12_05_evBoxOk 4 ⟨2777, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_257 :
    m9t12_05_evBoxOk 4 ⟨2785, 2793, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_258 :
    m9t12_05_evBoxOk 4 ⟨2793, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_259 :
    m9t12_05_evBoxOk 4 ⟨2801, 2809, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_260 :
    m9t12_05_evBoxOk 4 ⟨2809, 2817, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_261 :
    m9t12_05_evBoxOk 4 ⟨2817, 2825, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_262 :
    m9t12_05_evBoxOk 4 ⟨2825, 2833, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_263 :
    m9t12_05_evBoxOk 4 ⟨2833, 2841, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_264 :
    m9t12_05_evBoxOk 4 ⟨2841, 2849, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_265 :
    m9t12_05_evBoxOk 4 ⟨2849, 2857, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_266 :
    m9t12_05_evBoxOk 4 ⟨2857, 2873, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_267 :
    m9t12_05_evBoxOk 4 ⟨2873, 2889, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_268 :
    m9t12_05_evBoxOk 4 ⟨2889, 2905, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_269 :
    m9t12_05_evBoxOk 4 ⟨2905, 2921, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_270 :
    m9t12_05_evBoxOk 4 ⟨2921, 2937, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_271 :
    m9t12_05_evBoxOk 4 ⟨2937, 2953, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_272 :
    m9t12_05_evBoxOk 4 ⟨2953, 2969, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_273 :
    m9t12_05_evBoxOk 4 ⟨2969, 2985, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_274 :
    m9t12_05_evBoxOk 4 ⟨2985, 3001, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_275 :
    m9t12_05_evBoxOk 4 ⟨3001, 3017, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_276 :
    m9t12_05_evBoxOk 4 ⟨3017, 3033, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_277 :
    m9t12_05_evBoxOk 4 ⟨3033, 3049, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_278 :
    m9t12_05_evBoxOk 4 ⟨3049, 3065, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_279 :
    m9t12_05_evBoxOk 4 ⟨3065, 3081, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_280 :
    m9t12_05_evBoxOk 4 ⟨3081, 3097, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_281 :
    m9t12_05_evBoxOk 4 ⟨3097, 3113, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_282 :
    m9t12_05_evBoxOk 4 ⟨3113, 3129, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_283 :
    m9t12_05_evBoxOk 4 ⟨3129, 3161, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_284 :
    m9t12_05_evBoxOk 4 ⟨3161, 3193, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_285 :
    m9t12_05_evBoxOk 4 ⟨3193, 3225, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_286 :
    m9t12_05_evBoxOk 4 ⟨3225, 3257, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_287 :
    m9t12_05_evBoxOk 4 ⟨3257, 3289, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_288 :
    m9t12_05_evBoxOk 4 ⟨3289, 3321, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_289 :
    m9t12_05_evBoxOk 4 ⟨3321, 3353, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_290 :
    m9t12_05_evBoxOk 4 ⟨3353, 3385, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_291 :
    m9t12_05_evBoxOk 4 ⟨3385, 3417, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_292 :
    m9t12_05_evBoxOk 4 ⟨3417, 3449, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_293 :
    m9t12_05_evBoxOk 4 ⟨3449, 3481, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_294 :
    m9t12_05_evBoxOk 4 ⟨3481, 3513, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_295 :
    m9t12_05_evBoxOk 4 ⟨3513, 3545, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_296 :
    m9t12_05_evBoxOk 4 ⟨3545, 3577, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_297 :
    m9t12_05_evBoxOk 4 ⟨3577, 3609, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_298 :
    m9t12_05_evBoxOk 4 ⟨3609, 3641, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_299 :
    m9t12_05_evBoxOk 4 ⟨3641, 3705, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_300 :
    m9t12_05_evBoxOk 4 ⟨3705, 3769, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_301 :
    m9t12_05_evBoxOk 4 ⟨3769, 3833, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_302 :
    m9t12_05_evBoxOk 4 ⟨3833, 3897, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_303 :
    m9t12_05_evBoxOk 4 ⟨3897, 3961, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_304 :
    m9t12_05_evBoxOk 4 ⟨3961, 4025, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_305 :
    m9t12_05_evBoxOk 4 ⟨4025, 4089, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_306 :
    m9t12_05_evBoxOk 4 ⟨4089, 4153, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_307 :
    m9t12_05_evBoxOk 4 ⟨4153, 4217, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_308 :
    m9t12_05_evBoxOk 4 ⟨4217, 4281, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_309 :
    m9t12_05_evBoxOk 4 ⟨4281, 4345, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_310 :
    m9t12_05_evBoxOk 4 ⟨4345, 4409, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_311 :
    m9t12_05_evBoxOk 4 ⟨4409, 4473, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_312 :
    m9t12_05_evBoxOk 4 ⟨4473, 4537, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_313 :
    m9t12_05_evBoxOk 4 ⟨4537, 4601, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_314 :
    m9t12_05_evBoxOk 4 ⟨4601, 4665, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_315 :
    m9t12_05_evBoxOk 4 ⟨4665, 4793, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_316 :
    m9t12_05_evBoxOk 4 ⟨4793, 4921, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_317 :
    m9t12_05_evBoxOk 4 ⟨4921, 5049, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_318 :
    m9t12_05_evBoxOk 4 ⟨5049, 5177, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_319 :
    m9t12_05_evBoxOk 4 ⟨5177, 5305, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_320 :
    m9t12_05_evBoxOk 4 ⟨5305, 5433, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_321 :
    m9t12_05_evBoxOk 4 ⟨5433, 5561, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_322 :
    m9t12_05_evBoxOk 4 ⟨5561, 5689, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_323 :
    m9t12_05_evBoxOk 4 ⟨5689, 5817, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_324 :
    m9t12_05_evBoxOk 4 ⟨5817, 5945, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_325 :
    m9t12_05_evBoxOk 4 ⟨5945, 6073, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_326 :
    m9t12_05_evBoxOk 4 ⟨6073, 6201, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_327 :
    m9t12_05_evBoxOk 4 ⟨6201, 6329, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_328 :
    m9t12_05_evBoxOk 4 ⟨6329, 6457, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_329 :
    m9t12_05_evBoxOk 4 ⟨6457, 6585, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_330 :
    m9t12_05_evBoxOk 4 ⟨6585, 6713, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_331 :
    m9t12_05_evBoxOk 4 ⟨6713, 6841, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_332 :
    m9t12_05_evBoxOk 4 ⟨6841, 6969, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_333 :
    m9t12_05_evBoxOk 4 ⟨6969, 7225, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_334 :
    m9t12_05_evBoxOk 4 ⟨7225, 7481, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_335 :
    m9t12_05_evBoxOk 4 ⟨7481, 7737, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_336 :
    m9t12_05_evBoxOk 4 ⟨7737, 7993, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_337 :
    m9t12_05_evBoxOk 4 ⟨7993, 8249, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_338 :
    m9t12_05_evBoxOk 4 ⟨8249, 8505, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_339 :
    m9t12_05_evBoxOk 4 ⟨8505, 8761, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_340 :
    m9t12_05_evBoxOk 4 ⟨8761, 9017, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_341 :
    m9t12_05_evBoxOk 4 ⟨9017, 9273, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_342 :
    m9t12_05_evBoxOk 4 ⟨9273, 9529, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_343 :
    m9t12_05_evBoxOk 4 ⟨9529, 9785, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_344 :
    m9t12_05_evBoxOk 4 ⟨9785, 10041, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_345 :
    m9t12_05_evBoxOk 4 ⟨10041, 10297, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_346 :
    m9t12_05_evBoxOk 4 ⟨10297, 10553, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_347 :
    m9t12_05_evBoxOk 4 ⟨10553, 10809, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_348 :
    m9t12_05_evBoxOk 4 ⟨10809, 11065, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_349 :
    m9t12_05_evBoxOk 4 ⟨11065, 11321, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_350 :
    m9t12_05_evBoxOk 4 ⟨11321, 11577, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_351 :
    m9t12_05_evBoxOk 4 ⟨11577, 11833, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_352 :
    m9t12_05_evBoxOk 4 ⟨11833, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t12_05_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      1663 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      5 1 (m9t12_05_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_59 <|
  hr
private theorem m9t12_05_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      1893 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      1663 256 (m9t12_05_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_119 <|
  hr
private theorem m9t12_05_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      2197 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      1893 256 (m9t12_05_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_179 <|
  hr
private theorem m9t12_05_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      2653 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      2197 256 (m9t12_05_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_239 <|
  hr
private theorem m9t12_05_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      3705 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      2653 256 (m9t12_05_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_299 <|
  hr
private theorem m9t12_05_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      3705 256 m9t12_05_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_05_ev4_352 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t12_05_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_05_m11 m9t12_05_m12 m9t12_05_m22
      m9t12_05_m11Col m9t12_05_m12Col m9t12_05_m22Col
      m9t12_05_hsI m9t12_05_hσI m9t12_05_heI
      4 48 1
      5 1 m9t12_05_ev4_boxes = true :=
  m9t12_05_ev4_ok_s0 <|
  m9t12_05_ev4_ok_s1 <|
  m9t12_05_ev4_ok_s2 <|
  m9t12_05_ev4_ok_s3 <|
  m9t12_05_ev4_ok_s4 <|
  m9t12_05_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
