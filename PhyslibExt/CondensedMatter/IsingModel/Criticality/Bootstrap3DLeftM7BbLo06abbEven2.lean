/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abbCore

/-!
# Mixed Even Chunk 2 for `[0.51425,0.515]x[1.335938,1.336875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7bblo_06abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06abb_ev4_0 :
    m7bblo_06abb_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_1 :
    m7bblo_06abb_evBoxOk 4 ⟨1281, 1283, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_2 :
    m7bblo_06abb_evBoxOk 4 ⟨1283, 1287, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_3 :
    m7bblo_06abb_evBoxOk 4 ⟨1287, 1295, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_4 :
    m7bblo_06abb_evBoxOk 4 ⟨1295, 1303, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_5 :
    m7bblo_06abb_evBoxOk 4 ⟨1303, 1311, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_6 :
    m7bblo_06abb_evBoxOk 4 ⟨1311, 1319, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_7 :
    m7bblo_06abb_evBoxOk 4 ⟨1319, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_8 :
    m7bblo_06abb_evBoxOk 4 ⟨1327, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_9 :
    m7bblo_06abb_evBoxOk 4 ⟨1335, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_10 :
    m7bblo_06abb_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_11 :
    m7bblo_06abb_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_12 :
    m7bblo_06abb_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_13 :
    m7bblo_06abb_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_14 :
    m7bblo_06abb_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_15 :
    m7bblo_06abb_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_16 :
    m7bblo_06abb_evBoxOk 4 ⟨1367, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_17 :
    m7bblo_06abb_evBoxOk 4 ⟨1371, 1375, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_18 :
    m7bblo_06abb_evBoxOk 4 ⟨1375, 1379, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_19 :
    m7bblo_06abb_evBoxOk 4 ⟨1379, 1383, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_20 :
    m7bblo_06abb_evBoxOk 4 ⟨1383, 1387, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_21 :
    m7bblo_06abb_evBoxOk 4 ⟨1387, 1391, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_22 :
    m7bblo_06abb_evBoxOk 4 ⟨1391, 1395, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_23 :
    m7bblo_06abb_evBoxOk 4 ⟨1395, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_24 :
    m7bblo_06abb_evBoxOk 4 ⟨1399, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_25 :
    m7bblo_06abb_evBoxOk 4 ⟨1403, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_26 :
    m7bblo_06abb_evBoxOk 4 ⟨1407, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_27 :
    m7bblo_06abb_evBoxOk 4 ⟨1411, 1415, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_28 :
    m7bblo_06abb_evBoxOk 4 ⟨1415, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_29 :
    m7bblo_06abb_evBoxOk 4 ⟨1419, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_30 :
    m7bblo_06abb_evBoxOk 4 ⟨1423, 1427, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_31 :
    m7bblo_06abb_evBoxOk 4 ⟨1427, 1431, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_32 :
    m7bblo_06abb_evBoxOk 4 ⟨1431, 1439, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_33 :
    m7bblo_06abb_evBoxOk 4 ⟨1439, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_34 :
    m7bblo_06abb_evBoxOk 4 ⟨1447, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_35 :
    m7bblo_06abb_evBoxOk 4 ⟨1455, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_36 :
    m7bblo_06abb_evBoxOk 4 ⟨1463, 1471, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_37 :
    m7bblo_06abb_evBoxOk 4 ⟨1471, 1479, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_38 :
    m7bblo_06abb_evBoxOk 4 ⟨1479, 1487, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_39 :
    m7bblo_06abb_evBoxOk 4 ⟨1487, 1495, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_40 :
    m7bblo_06abb_evBoxOk 4 ⟨1495, 1503, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_41 :
    m7bblo_06abb_evBoxOk 4 ⟨1503, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_42 :
    m7bblo_06abb_evBoxOk 4 ⟨1511, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_43 :
    m7bblo_06abb_evBoxOk 4 ⟨1519, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_44 :
    m7bblo_06abb_evBoxOk 4 ⟨1527, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_45 :
    m7bblo_06abb_evBoxOk 4 ⟨1535, 1543, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_46 :
    m7bblo_06abb_evBoxOk 4 ⟨1543, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_47 :
    m7bblo_06abb_evBoxOk 4 ⟨1551, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_48 :
    m7bblo_06abb_evBoxOk 4 ⟨1559, 1567, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_49 :
    m7bblo_06abb_evBoxOk 4 ⟨1567, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_50 :
    m7bblo_06abb_evBoxOk 4 ⟨1575, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_51 :
    m7bblo_06abb_evBoxOk 4 ⟨1583, 1591, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_52 :
    m7bblo_06abb_evBoxOk 4 ⟨1591, 1599, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_53 :
    m7bblo_06abb_evBoxOk 4 ⟨1599, 1607, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_54 :
    m7bblo_06abb_evBoxOk 4 ⟨1607, 1615, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_55 :
    m7bblo_06abb_evBoxOk 4 ⟨1615, 1623, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_56 :
    m7bblo_06abb_evBoxOk 4 ⟨1623, 1631, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_57 :
    m7bblo_06abb_evBoxOk 4 ⟨1631, 1639, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_58 :
    m7bblo_06abb_evBoxOk 4 ⟨1639, 1647, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_59 :
    m7bblo_06abb_evBoxOk 4 ⟨1647, 1655, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_60 :
    m7bblo_06abb_evBoxOk 4 ⟨1655, 1663, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_61 :
    m7bblo_06abb_evBoxOk 4 ⟨1663, 1671, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_62 :
    m7bblo_06abb_evBoxOk 4 ⟨1671, 1679, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_63 :
    m7bblo_06abb_evBoxOk 4 ⟨1679, 1687, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_64 :
    m7bblo_06abb_evBoxOk 4 ⟨1687, 1695, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_65 :
    m7bblo_06abb_evBoxOk 4 ⟨1695, 1703, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_66 :
    m7bblo_06abb_evBoxOk 4 ⟨1703, 1711, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_67 :
    m7bblo_06abb_evBoxOk 4 ⟨1711, 1719, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_68 :
    m7bblo_06abb_evBoxOk 4 ⟨1719, 1727, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_69 :
    m7bblo_06abb_evBoxOk 4 ⟨1727, 1735, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_70 :
    m7bblo_06abb_evBoxOk 4 ⟨1735, 1743, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_71 :
    m7bblo_06abb_evBoxOk 4 ⟨1743, 1751, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_72 :
    m7bblo_06abb_evBoxOk 4 ⟨1751, 1759, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_73 :
    m7bblo_06abb_evBoxOk 4 ⟨1759, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_74 :
    m7bblo_06abb_evBoxOk 4 ⟨1767, 1775, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_75 :
    m7bblo_06abb_evBoxOk 4 ⟨1775, 1783, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_76 :
    m7bblo_06abb_evBoxOk 4 ⟨1783, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_77 :
    m7bblo_06abb_evBoxOk 4 ⟨1791, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_78 :
    m7bblo_06abb_evBoxOk 4 ⟨1799, 1807, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_79 :
    m7bblo_06abb_evBoxOk 4 ⟨1807, 1815, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_80 :
    m7bblo_06abb_evBoxOk 4 ⟨1815, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_81 :
    m7bblo_06abb_evBoxOk 4 ⟨1819, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_82 :
    m7bblo_06abb_evBoxOk 4 ⟨1823, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_83 :
    m7bblo_06abb_evBoxOk 4 ⟨1827, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_84 :
    m7bblo_06abb_evBoxOk 4 ⟨1831, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_85 :
    m7bblo_06abb_evBoxOk 4 ⟨1835, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_86 :
    m7bblo_06abb_evBoxOk 4 ⟨1839, 1843, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_87 :
    m7bblo_06abb_evBoxOk 4 ⟨1843, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_88 :
    m7bblo_06abb_evBoxOk 4 ⟨1847, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_89 :
    m7bblo_06abb_evBoxOk 4 ⟨1851, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_90 :
    m7bblo_06abb_evBoxOk 4 ⟨1855, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_91 :
    m7bblo_06abb_evBoxOk 4 ⟨1859, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_92 :
    m7bblo_06abb_evBoxOk 4 ⟨1863, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_93 :
    m7bblo_06abb_evBoxOk 4 ⟨1867, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_94 :
    m7bblo_06abb_evBoxOk 4 ⟨1871, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_95 :
    m7bblo_06abb_evBoxOk 4 ⟨1875, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_96 :
    m7bblo_06abb_evBoxOk 4 ⟨1879, 1883, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_97 :
    m7bblo_06abb_evBoxOk 4 ⟨1883, 1887, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_98 :
    m7bblo_06abb_evBoxOk 4 ⟨1887, 1891, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_99 :
    m7bblo_06abb_evBoxOk 4 ⟨1891, 1895, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_100 :
    m7bblo_06abb_evBoxOk 4 ⟨1895, 1899, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_101 :
    m7bblo_06abb_evBoxOk 4 ⟨1899, 1903, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_102 :
    m7bblo_06abb_evBoxOk 4 ⟨1903, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_103 :
    m7bblo_06abb_evBoxOk 4 ⟨1907, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_104 :
    m7bblo_06abb_evBoxOk 4 ⟨1911, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_105 :
    m7bblo_06abb_evBoxOk 4 ⟨1915, 1919, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_106 :
    m7bblo_06abb_evBoxOk 4 ⟨1919, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_107 :
    m7bblo_06abb_evBoxOk 4 ⟨1923, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_108 :
    m7bblo_06abb_evBoxOk 4 ⟨1927, 1935, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_109 :
    m7bblo_06abb_evBoxOk 4 ⟨1935, 1943, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_110 :
    m7bblo_06abb_evBoxOk 4 ⟨1943, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_111 :
    m7bblo_06abb_evBoxOk 4 ⟨1951, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_112 :
    m7bblo_06abb_evBoxOk 4 ⟨1959, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_113 :
    m7bblo_06abb_evBoxOk 4 ⟨1967, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_114 :
    m7bblo_06abb_evBoxOk 4 ⟨1975, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_115 :
    m7bblo_06abb_evBoxOk 4 ⟨1983, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_116 :
    m7bblo_06abb_evBoxOk 4 ⟨1991, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_117 :
    m7bblo_06abb_evBoxOk 4 ⟨1999, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_118 :
    m7bblo_06abb_evBoxOk 4 ⟨2007, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_119 :
    m7bblo_06abb_evBoxOk 4 ⟨2015, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_120 :
    m7bblo_06abb_evBoxOk 4 ⟨2023, 2031, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_121 :
    m7bblo_06abb_evBoxOk 4 ⟨2031, 2039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_122 :
    m7bblo_06abb_evBoxOk 4 ⟨2039, 2047, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_123 :
    m7bblo_06abb_evBoxOk 4 ⟨2047, 2055, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_124 :
    m7bblo_06abb_evBoxOk 4 ⟨2055, 2063, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_125 :
    m7bblo_06abb_evBoxOk 4 ⟨2063, 2071, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_126 :
    m7bblo_06abb_evBoxOk 4 ⟨2071, 2079, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_127 :
    m7bblo_06abb_evBoxOk 4 ⟨2079, 2087, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_128 :
    m7bblo_06abb_evBoxOk 4 ⟨2087, 2095, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_129 :
    m7bblo_06abb_evBoxOk 4 ⟨2095, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_130 :
    m7bblo_06abb_evBoxOk 4 ⟨2103, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_131 :
    m7bblo_06abb_evBoxOk 4 ⟨2111, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_132 :
    m7bblo_06abb_evBoxOk 4 ⟨2119, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_133 :
    m7bblo_06abb_evBoxOk 4 ⟨2127, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_134 :
    m7bblo_06abb_evBoxOk 4 ⟨2135, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_135 :
    m7bblo_06abb_evBoxOk 4 ⟨2143, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_136 :
    m7bblo_06abb_evBoxOk 4 ⟨2151, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_137 :
    m7bblo_06abb_evBoxOk 4 ⟨2159, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_138 :
    m7bblo_06abb_evBoxOk 4 ⟨2167, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_139 :
    m7bblo_06abb_evBoxOk 4 ⟨2175, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_140 :
    m7bblo_06abb_evBoxOk 4 ⟨2183, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_141 :
    m7bblo_06abb_evBoxOk 4 ⟨2191, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_142 :
    m7bblo_06abb_evBoxOk 4 ⟨2199, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_143 :
    m7bblo_06abb_evBoxOk 4 ⟨2207, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_144 :
    m7bblo_06abb_evBoxOk 4 ⟨2215, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_145 :
    m7bblo_06abb_evBoxOk 4 ⟨2223, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_146 :
    m7bblo_06abb_evBoxOk 4 ⟨2231, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_147 :
    m7bblo_06abb_evBoxOk 4 ⟨2239, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_148 :
    m7bblo_06abb_evBoxOk 4 ⟨2247, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_149 :
    m7bblo_06abb_evBoxOk 4 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_150 :
    m7bblo_06abb_evBoxOk 4 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_151 :
    m7bblo_06abb_evBoxOk 4 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_152 :
    m7bblo_06abb_evBoxOk 4 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_153 :
    m7bblo_06abb_evBoxOk 4 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_154 :
    m7bblo_06abb_evBoxOk 4 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_155 :
    m7bblo_06abb_evBoxOk 4 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_156 :
    m7bblo_06abb_evBoxOk 4 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_157 :
    m7bblo_06abb_evBoxOk 4 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_158 :
    m7bblo_06abb_evBoxOk 4 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_159 :
    m7bblo_06abb_evBoxOk 4 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_160 :
    m7bblo_06abb_evBoxOk 4 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_161 :
    m7bblo_06abb_evBoxOk 4 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_162 :
    m7bblo_06abb_evBoxOk 4 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_163 :
    m7bblo_06abb_evBoxOk 4 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_164 :
    m7bblo_06abb_evBoxOk 4 ⟨2375, 2383, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_165 :
    m7bblo_06abb_evBoxOk 4 ⟨2383, 2391, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_166 :
    m7bblo_06abb_evBoxOk 4 ⟨2391, 2399, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_167 :
    m7bblo_06abb_evBoxOk 4 ⟨2399, 2407, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_168 :
    m7bblo_06abb_evBoxOk 4 ⟨2407, 2415, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_169 :
    m7bblo_06abb_evBoxOk 4 ⟨2415, 2423, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_170 :
    m7bblo_06abb_evBoxOk 4 ⟨2423, 2431, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_171 :
    m7bblo_06abb_evBoxOk 4 ⟨2431, 2439, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_172 :
    m7bblo_06abb_evBoxOk 4 ⟨2439, 2447, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_173 :
    m7bblo_06abb_evBoxOk 4 ⟨2447, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_174 :
    m7bblo_06abb_evBoxOk 4 ⟨2455, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_175 :
    m7bblo_06abb_evBoxOk 4 ⟨2463, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_176 :
    m7bblo_06abb_evBoxOk 4 ⟨2471, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_177 :
    m7bblo_06abb_evBoxOk 4 ⟨2479, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_178 :
    m7bblo_06abb_evBoxOk 4 ⟨2487, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_179 :
    m7bblo_06abb_evBoxOk 4 ⟨2495, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_180 :
    m7bblo_06abb_evBoxOk 4 ⟨2503, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_181 :
    m7bblo_06abb_evBoxOk 4 ⟨2511, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_182 :
    m7bblo_06abb_evBoxOk 4 ⟨2519, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_183 :
    m7bblo_06abb_evBoxOk 4 ⟨2527, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_184 :
    m7bblo_06abb_evBoxOk 4 ⟨2535, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_185 :
    m7bblo_06abb_evBoxOk 4 ⟨2543, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_186 :
    m7bblo_06abb_evBoxOk 4 ⟨2551, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_187 :
    m7bblo_06abb_evBoxOk 4 ⟨2559, 2567, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_188 :
    m7bblo_06abb_evBoxOk 4 ⟨2567, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_189 :
    m7bblo_06abb_evBoxOk 4 ⟨2575, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_190 :
    m7bblo_06abb_evBoxOk 4 ⟨2583, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_191 :
    m7bblo_06abb_evBoxOk 4 ⟨2591, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_192 :
    m7bblo_06abb_evBoxOk 4 ⟨2599, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_193 :
    m7bblo_06abb_evBoxOk 4 ⟨2607, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_194 :
    m7bblo_06abb_evBoxOk 4 ⟨2615, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_195 :
    m7bblo_06abb_evBoxOk 4 ⟨2623, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_196 :
    m7bblo_06abb_evBoxOk 4 ⟨2631, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_197 :
    m7bblo_06abb_evBoxOk 4 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_198 :
    m7bblo_06abb_evBoxOk 4 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_199 :
    m7bblo_06abb_evBoxOk 4 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_200 :
    m7bblo_06abb_evBoxOk 4 ⟨2663, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_201 :
    m7bblo_06abb_evBoxOk 4 ⟨2671, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_202 :
    m7bblo_06abb_evBoxOk 4 ⟨2679, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_203 :
    m7bblo_06abb_evBoxOk 4 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_204 :
    m7bblo_06abb_evBoxOk 4 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_205 :
    m7bblo_06abb_evBoxOk 4 ⟨2703, 2711, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_206 :
    m7bblo_06abb_evBoxOk 4 ⟨2711, 2727, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_207 :
    m7bblo_06abb_evBoxOk 4 ⟨2727, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_208 :
    m7bblo_06abb_evBoxOk 4 ⟨2743, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_209 :
    m7bblo_06abb_evBoxOk 4 ⟨2759, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_210 :
    m7bblo_06abb_evBoxOk 4 ⟨2775, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_211 :
    m7bblo_06abb_evBoxOk 4 ⟨2791, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_212 :
    m7bblo_06abb_evBoxOk 4 ⟨2807, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_213 :
    m7bblo_06abb_evBoxOk 4 ⟨2823, 2839, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_214 :
    m7bblo_06abb_evBoxOk 4 ⟨2839, 2855, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_215 :
    m7bblo_06abb_evBoxOk 4 ⟨2855, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_216 :
    m7bblo_06abb_evBoxOk 4 ⟨2871, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_217 :
    m7bblo_06abb_evBoxOk 4 ⟨2887, 2903, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_218 :
    m7bblo_06abb_evBoxOk 4 ⟨2903, 2919, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_219 :
    m7bblo_06abb_evBoxOk 4 ⟨2919, 2935, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_220 :
    m7bblo_06abb_evBoxOk 4 ⟨2935, 2951, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_221 :
    m7bblo_06abb_evBoxOk 4 ⟨2951, 2967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_222 :
    m7bblo_06abb_evBoxOk 4 ⟨2967, 2983, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_223 :
    m7bblo_06abb_evBoxOk 4 ⟨2983, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_224 :
    m7bblo_06abb_evBoxOk 4 ⟨2999, 3015, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_225 :
    m7bblo_06abb_evBoxOk 4 ⟨3015, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_226 :
    m7bblo_06abb_evBoxOk 4 ⟨3031, 3063, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_227 :
    m7bblo_06abb_evBoxOk 4 ⟨3063, 3095, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_228 :
    m7bblo_06abb_evBoxOk 4 ⟨3095, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_229 :
    m7bblo_06abb_evBoxOk 4 ⟨3127, 3159, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_230 :
    m7bblo_06abb_evBoxOk 4 ⟨3159, 3191, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_231 :
    m7bblo_06abb_evBoxOk 4 ⟨3191, 3223, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_232 :
    m7bblo_06abb_evBoxOk 4 ⟨3223, 3255, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_233 :
    m7bblo_06abb_evBoxOk 4 ⟨3255, 3287, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_234 :
    m7bblo_06abb_evBoxOk 4 ⟨3287, 3319, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_235 :
    m7bblo_06abb_evBoxOk 4 ⟨3319, 3351, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_236 :
    m7bblo_06abb_evBoxOk 4 ⟨3351, 3383, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_237 :
    m7bblo_06abb_evBoxOk 4 ⟨3383, 3415, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_238 :
    m7bblo_06abb_evBoxOk 4 ⟨3415, 3447, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_239 :
    m7bblo_06abb_evBoxOk 4 ⟨3447, 3479, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_240 :
    m7bblo_06abb_evBoxOk 4 ⟨3479, 3511, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_241 :
    m7bblo_06abb_evBoxOk 4 ⟨3511, 3543, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_242 :
    m7bblo_06abb_evBoxOk 4 ⟨3543, 3575, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_243 :
    m7bblo_06abb_evBoxOk 4 ⟨3575, 3607, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_244 :
    m7bblo_06abb_evBoxOk 4 ⟨3607, 3671, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_245 :
    m7bblo_06abb_evBoxOk 4 ⟨3671, 3735, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_246 :
    m7bblo_06abb_evBoxOk 4 ⟨3735, 3799, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_247 :
    m7bblo_06abb_evBoxOk 4 ⟨3799, 3863, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_248 :
    m7bblo_06abb_evBoxOk 4 ⟨3863, 3927, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_249 :
    m7bblo_06abb_evBoxOk 4 ⟨3927, 3991, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_250 :
    m7bblo_06abb_evBoxOk 4 ⟨3991, 4055, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_251 :
    m7bblo_06abb_evBoxOk 4 ⟨4055, 4119, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_252 :
    m7bblo_06abb_evBoxOk 4 ⟨4119, 4183, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_253 :
    m7bblo_06abb_evBoxOk 4 ⟨4183, 4247, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_254 :
    m7bblo_06abb_evBoxOk 4 ⟨4247, 4311, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_255 :
    m7bblo_06abb_evBoxOk 4 ⟨4311, 4375, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_256 :
    m7bblo_06abb_evBoxOk 4 ⟨4375, 4439, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_257 :
    m7bblo_06abb_evBoxOk 4 ⟨4439, 4503, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_258 :
    m7bblo_06abb_evBoxOk 4 ⟨4503, 4567, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_259 :
    m7bblo_06abb_evBoxOk 4 ⟨4567, 4631, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_260 :
    m7bblo_06abb_evBoxOk 4 ⟨4631, 4695, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_261 :
    m7bblo_06abb_evBoxOk 4 ⟨4695, 4823, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_262 :
    m7bblo_06abb_evBoxOk 4 ⟨4823, 4951, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_263 :
    m7bblo_06abb_evBoxOk 4 ⟨4951, 5079, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_264 :
    m7bblo_06abb_evBoxOk 4 ⟨5079, 5207, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_265 :
    m7bblo_06abb_evBoxOk 4 ⟨5207, 5335, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_266 :
    m7bblo_06abb_evBoxOk 4 ⟨5335, 5463, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_267 :
    m7bblo_06abb_evBoxOk 4 ⟨5463, 5591, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_268 :
    m7bblo_06abb_evBoxOk 4 ⟨5591, 5719, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_269 :
    m7bblo_06abb_evBoxOk 4 ⟨5719, 5847, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_270 :
    m7bblo_06abb_evBoxOk 4 ⟨5847, 5975, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_271 :
    m7bblo_06abb_evBoxOk 4 ⟨5975, 6103, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_272 :
    m7bblo_06abb_evBoxOk 4 ⟨6103, 6231, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_273 :
    m7bblo_06abb_evBoxOk 4 ⟨6231, 6359, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_274 :
    m7bblo_06abb_evBoxOk 4 ⟨6359, 6487, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_275 :
    m7bblo_06abb_evBoxOk 4 ⟨6487, 6615, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_276 :
    m7bblo_06abb_evBoxOk 4 ⟨6615, 6743, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_277 :
    m7bblo_06abb_evBoxOk 4 ⟨6743, 6871, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_278 :
    m7bblo_06abb_evBoxOk 4 ⟨6871, 6999, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_279 :
    m7bblo_06abb_evBoxOk 4 ⟨6999, 7255, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_280 :
    m7bblo_06abb_evBoxOk 4 ⟨7255, 7511, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_281 :
    m7bblo_06abb_evBoxOk 4 ⟨7511, 7767, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_282 :
    m7bblo_06abb_evBoxOk 4 ⟨7767, 8023, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_283 :
    m7bblo_06abb_evBoxOk 4 ⟨8023, 8279, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_284 :
    m7bblo_06abb_evBoxOk 4 ⟨8279, 8535, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_285 :
    m7bblo_06abb_evBoxOk 4 ⟨8535, 8791, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_286 :
    m7bblo_06abb_evBoxOk 4 ⟨8791, 9047, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_287 :
    m7bblo_06abb_evBoxOk 4 ⟨9047, 9303, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_288 :
    m7bblo_06abb_evBoxOk 4 ⟨9303, 9559, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_289 :
    m7bblo_06abb_evBoxOk 4 ⟨9559, 9815, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_290 :
    m7bblo_06abb_evBoxOk 4 ⟨9815, 10071, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_291 :
    m7bblo_06abb_evBoxOk 4 ⟨10071, 10327, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_292 :
    m7bblo_06abb_evBoxOk 4 ⟨10327, 10583, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_293 :
    m7bblo_06abb_evBoxOk 4 ⟨10583, 10839, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_294 :
    m7bblo_06abb_evBoxOk 4 ⟨10839, 11095, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_295 :
    m7bblo_06abb_evBoxOk 4 ⟨11095, 11351, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_296 :
    m7bblo_06abb_evBoxOk 4 ⟨11351, 11607, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_297 :
    m7bblo_06abb_evBoxOk 4 ⟨11607, 12119, 256, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_298 :
    m7bblo_06abb_evBoxOk 4 ⟨12119, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      1655 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      5 1 (m7bblo_06abb_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_59 <|
  hr
private theorem m7bblo_06abb_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      2023 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      1655 256 (m7bblo_06abb_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_119 <|
  hr
private theorem m7bblo_06abb_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      2503 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      2023 256 (m7bblo_06abb_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_179 <|
  hr
private theorem m7bblo_06abb_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      3479 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      2503 256 (m7bblo_06abb_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_239 <|
  hr
private theorem m7bblo_06abb_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      3479 256 m7bblo_06abb_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_ev4_298 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_06abb_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_m11 m7bblo_06abb_m12 m7bblo_06abb_m22
      m7bblo_06abb_m11Col m7bblo_06abb_m12Col m7bblo_06abb_m22Col
      m7bblo_06abb_hsI m7bblo_06abb_hσI m7bblo_06abb_heI
      4 48 1
      5 1 m7bblo_06abb_ev4_boxes = true :=
  m7bblo_06abb_ev4_ok_s0 <|
  m7bblo_06abb_ev4_ok_s1 <|
  m7bblo_06abb_ev4_ok_s2 <|
  m7bblo_06abb_ev4_ok_s3 <|
  m7bblo_06abb_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
