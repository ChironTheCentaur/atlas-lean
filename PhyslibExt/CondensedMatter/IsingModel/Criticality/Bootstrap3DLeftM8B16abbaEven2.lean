/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16abbaCore

/-!
# Mixed Even Chunk 2 for `[0.5165,0.517]x[1.28125,1.281875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8b_16abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16abba_ev4_0 :
    m8b_16abba_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_1 :
    m8b_16abba_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_2 :
    m8b_16abba_evBoxOk 4 ⟨1283, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_3 :
    m8b_16abba_evBoxOk 4 ⟨1287, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_4 :
    m8b_16abba_evBoxOk 4 ⟨1291, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_5 :
    m8b_16abba_evBoxOk 4 ⟨1295, 1299, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_6 :
    m8b_16abba_evBoxOk 4 ⟨1299, 1303, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_7 :
    m8b_16abba_evBoxOk 4 ⟨1303, 1307, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_8 :
    m8b_16abba_evBoxOk 4 ⟨1307, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_9 :
    m8b_16abba_evBoxOk 4 ⟨1311, 1315, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_10 :
    m8b_16abba_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_11 :
    m8b_16abba_evBoxOk 4 ⟨1317, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_12 :
    m8b_16abba_evBoxOk 4 ⟨1319, 1321, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_13 :
    m8b_16abba_evBoxOk 4 ⟨1321, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_14 :
    m8b_16abba_evBoxOk 4 ⟨1323, 1327, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_15 :
    m8b_16abba_evBoxOk 4 ⟨1327, 1331, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_16 :
    m8b_16abba_evBoxOk 4 ⟨1331, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_17 :
    m8b_16abba_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_18 :
    m8b_16abba_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_19 :
    m8b_16abba_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_20 :
    m8b_16abba_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_21 :
    m8b_16abba_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_22 :
    m8b_16abba_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_23 :
    m8b_16abba_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_24 :
    m8b_16abba_evBoxOk 4 ⟨1363, 1367, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_25 :
    m8b_16abba_evBoxOk 4 ⟨1367, 1375, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_26 :
    m8b_16abba_evBoxOk 4 ⟨1375, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_27 :
    m8b_16abba_evBoxOk 4 ⟨1383, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_28 :
    m8b_16abba_evBoxOk 4 ⟨1391, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_29 :
    m8b_16abba_evBoxOk 4 ⟨1399, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_30 :
    m8b_16abba_evBoxOk 4 ⟨1407, 1415, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_31 :
    m8b_16abba_evBoxOk 4 ⟨1415, 1423, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_32 :
    m8b_16abba_evBoxOk 4 ⟨1423, 1431, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_33 :
    m8b_16abba_evBoxOk 4 ⟨1431, 1439, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_34 :
    m8b_16abba_evBoxOk 4 ⟨1439, 1447, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_35 :
    m8b_16abba_evBoxOk 4 ⟨1447, 1455, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_36 :
    m8b_16abba_evBoxOk 4 ⟨1455, 1463, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_37 :
    m8b_16abba_evBoxOk 4 ⟨1463, 1471, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_38 :
    m8b_16abba_evBoxOk 4 ⟨1471, 1479, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_39 :
    m8b_16abba_evBoxOk 4 ⟨1479, 1487, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_40 :
    m8b_16abba_evBoxOk 4 ⟨1487, 1495, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_41 :
    m8b_16abba_evBoxOk 4 ⟨1495, 1503, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_42 :
    m8b_16abba_evBoxOk 4 ⟨1503, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_43 :
    m8b_16abba_evBoxOk 4 ⟨1511, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_44 :
    m8b_16abba_evBoxOk 4 ⟨1519, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_45 :
    m8b_16abba_evBoxOk 4 ⟨1527, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_46 :
    m8b_16abba_evBoxOk 4 ⟨1535, 1543, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_47 :
    m8b_16abba_evBoxOk 4 ⟨1543, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_48 :
    m8b_16abba_evBoxOk 4 ⟨1551, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_49 :
    m8b_16abba_evBoxOk 4 ⟨1559, 1567, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_50 :
    m8b_16abba_evBoxOk 4 ⟨1567, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_51 :
    m8b_16abba_evBoxOk 4 ⟨1575, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_52 :
    m8b_16abba_evBoxOk 4 ⟨1583, 1591, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_53 :
    m8b_16abba_evBoxOk 4 ⟨1591, 1599, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_54 :
    m8b_16abba_evBoxOk 4 ⟨1599, 1607, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_55 :
    m8b_16abba_evBoxOk 4 ⟨1607, 1615, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_56 :
    m8b_16abba_evBoxOk 4 ⟨1615, 1623, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_57 :
    m8b_16abba_evBoxOk 4 ⟨1623, 1631, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_58 :
    m8b_16abba_evBoxOk 4 ⟨1631, 1639, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_59 :
    m8b_16abba_evBoxOk 4 ⟨1639, 1647, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_60 :
    m8b_16abba_evBoxOk 4 ⟨1647, 1655, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_61 :
    m8b_16abba_evBoxOk 4 ⟨1655, 1663, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_62 :
    m8b_16abba_evBoxOk 4 ⟨1663, 1671, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_63 :
    m8b_16abba_evBoxOk 4 ⟨1671, 1679, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_64 :
    m8b_16abba_evBoxOk 4 ⟨1679, 1687, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_65 :
    m8b_16abba_evBoxOk 4 ⟨1687, 1695, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_66 :
    m8b_16abba_evBoxOk 4 ⟨1695, 1703, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_67 :
    m8b_16abba_evBoxOk 4 ⟨1703, 1711, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_68 :
    m8b_16abba_evBoxOk 4 ⟨1711, 1719, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_69 :
    m8b_16abba_evBoxOk 4 ⟨1719, 1727, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_70 :
    m8b_16abba_evBoxOk 4 ⟨1727, 1735, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_71 :
    m8b_16abba_evBoxOk 4 ⟨1735, 1743, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_72 :
    m8b_16abba_evBoxOk 4 ⟨1743, 1751, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_73 :
    m8b_16abba_evBoxOk 4 ⟨1751, 1759, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_74 :
    m8b_16abba_evBoxOk 4 ⟨1759, 1767, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_75 :
    m8b_16abba_evBoxOk 4 ⟨1767, 1775, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_76 :
    m8b_16abba_evBoxOk 4 ⟨1775, 1783, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_77 :
    m8b_16abba_evBoxOk 4 ⟨1783, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_78 :
    m8b_16abba_evBoxOk 4 ⟨1791, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_79 :
    m8b_16abba_evBoxOk 4 ⟨1799, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_80 :
    m8b_16abba_evBoxOk 4 ⟨1807, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_81 :
    m8b_16abba_evBoxOk 4 ⟨1815, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_82 :
    m8b_16abba_evBoxOk 4 ⟨1823, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_83 :
    m8b_16abba_evBoxOk 4 ⟨1831, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_84 :
    m8b_16abba_evBoxOk 4 ⟨1839, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_85 :
    m8b_16abba_evBoxOk 4 ⟨1847, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_86 :
    m8b_16abba_evBoxOk 4 ⟨1855, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_87 :
    m8b_16abba_evBoxOk 4 ⟨1863, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_88 :
    m8b_16abba_evBoxOk 4 ⟨1871, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_89 :
    m8b_16abba_evBoxOk 4 ⟨1879, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_90 :
    m8b_16abba_evBoxOk 4 ⟨1887, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_91 :
    m8b_16abba_evBoxOk 4 ⟨1895, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_92 :
    m8b_16abba_evBoxOk 4 ⟨1903, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_93 :
    m8b_16abba_evBoxOk 4 ⟨1911, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_94 :
    m8b_16abba_evBoxOk 4 ⟨1919, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_95 :
    m8b_16abba_evBoxOk 4 ⟨1927, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_96 :
    m8b_16abba_evBoxOk 4 ⟨1935, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_97 :
    m8b_16abba_evBoxOk 4 ⟨1943, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_98 :
    m8b_16abba_evBoxOk 4 ⟨1951, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_99 :
    m8b_16abba_evBoxOk 4 ⟨1959, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_100 :
    m8b_16abba_evBoxOk 4 ⟨1967, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_101 :
    m8b_16abba_evBoxOk 4 ⟨1975, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_102 :
    m8b_16abba_evBoxOk 4 ⟨1983, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_103 :
    m8b_16abba_evBoxOk 4 ⟨1991, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_104 :
    m8b_16abba_evBoxOk 4 ⟨1999, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_105 :
    m8b_16abba_evBoxOk 4 ⟨2007, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_106 :
    m8b_16abba_evBoxOk 4 ⟨2015, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_107 :
    m8b_16abba_evBoxOk 4 ⟨2023, 2031, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_108 :
    m8b_16abba_evBoxOk 4 ⟨2031, 2039, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_109 :
    m8b_16abba_evBoxOk 4 ⟨2039, 2047, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_110 :
    m8b_16abba_evBoxOk 4 ⟨2047, 2055, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_111 :
    m8b_16abba_evBoxOk 4 ⟨2055, 2063, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_112 :
    m8b_16abba_evBoxOk 4 ⟨2063, 2071, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_113 :
    m8b_16abba_evBoxOk 4 ⟨2071, 2079, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_114 :
    m8b_16abba_evBoxOk 4 ⟨2079, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_115 :
    m8b_16abba_evBoxOk 4 ⟨2087, 2095, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_116 :
    m8b_16abba_evBoxOk 4 ⟨2095, 2103, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_117 :
    m8b_16abba_evBoxOk 4 ⟨2103, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_118 :
    m8b_16abba_evBoxOk 4 ⟨2111, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_119 :
    m8b_16abba_evBoxOk 4 ⟨2119, 2127, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_120 :
    m8b_16abba_evBoxOk 4 ⟨2127, 2135, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_121 :
    m8b_16abba_evBoxOk 4 ⟨2135, 2143, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_122 :
    m8b_16abba_evBoxOk 4 ⟨2143, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_123 :
    m8b_16abba_evBoxOk 4 ⟨2151, 2159, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_124 :
    m8b_16abba_evBoxOk 4 ⟨2159, 2167, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_125 :
    m8b_16abba_evBoxOk 4 ⟨2167, 2175, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_126 :
    m8b_16abba_evBoxOk 4 ⟨2175, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_127 :
    m8b_16abba_evBoxOk 4 ⟨2183, 2191, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_128 :
    m8b_16abba_evBoxOk 4 ⟨2191, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_129 :
    m8b_16abba_evBoxOk 4 ⟨2199, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_130 :
    m8b_16abba_evBoxOk 4 ⟨2207, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_131 :
    m8b_16abba_evBoxOk 4 ⟨2215, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_132 :
    m8b_16abba_evBoxOk 4 ⟨2223, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_133 :
    m8b_16abba_evBoxOk 4 ⟨2231, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_134 :
    m8b_16abba_evBoxOk 4 ⟨2239, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_135 :
    m8b_16abba_evBoxOk 4 ⟨2247, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_136 :
    m8b_16abba_evBoxOk 4 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_137 :
    m8b_16abba_evBoxOk 4 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_138 :
    m8b_16abba_evBoxOk 4 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_139 :
    m8b_16abba_evBoxOk 4 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_140 :
    m8b_16abba_evBoxOk 4 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_141 :
    m8b_16abba_evBoxOk 4 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_142 :
    m8b_16abba_evBoxOk 4 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_143 :
    m8b_16abba_evBoxOk 4 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_144 :
    m8b_16abba_evBoxOk 4 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_145 :
    m8b_16abba_evBoxOk 4 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_146 :
    m8b_16abba_evBoxOk 4 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_147 :
    m8b_16abba_evBoxOk 4 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_148 :
    m8b_16abba_evBoxOk 4 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_149 :
    m8b_16abba_evBoxOk 4 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_150 :
    m8b_16abba_evBoxOk 4 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_151 :
    m8b_16abba_evBoxOk 4 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_152 :
    m8b_16abba_evBoxOk 4 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_153 :
    m8b_16abba_evBoxOk 4 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_154 :
    m8b_16abba_evBoxOk 4 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_155 :
    m8b_16abba_evBoxOk 4 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_156 :
    m8b_16abba_evBoxOk 4 ⟨2415, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_157 :
    m8b_16abba_evBoxOk 4 ⟨2423, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_158 :
    m8b_16abba_evBoxOk 4 ⟨2431, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_159 :
    m8b_16abba_evBoxOk 4 ⟨2439, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_160 :
    m8b_16abba_evBoxOk 4 ⟨2447, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_161 :
    m8b_16abba_evBoxOk 4 ⟨2455, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_162 :
    m8b_16abba_evBoxOk 4 ⟨2463, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_163 :
    m8b_16abba_evBoxOk 4 ⟨2471, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_164 :
    m8b_16abba_evBoxOk 4 ⟨2479, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_165 :
    m8b_16abba_evBoxOk 4 ⟨2487, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_166 :
    m8b_16abba_evBoxOk 4 ⟨2495, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_167 :
    m8b_16abba_evBoxOk 4 ⟨2503, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_168 :
    m8b_16abba_evBoxOk 4 ⟨2511, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_169 :
    m8b_16abba_evBoxOk 4 ⟨2519, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_170 :
    m8b_16abba_evBoxOk 4 ⟨2527, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_171 :
    m8b_16abba_evBoxOk 4 ⟨2535, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_172 :
    m8b_16abba_evBoxOk 4 ⟨2543, 2551, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_173 :
    m8b_16abba_evBoxOk 4 ⟨2551, 2559, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_174 :
    m8b_16abba_evBoxOk 4 ⟨2559, 2575, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_175 :
    m8b_16abba_evBoxOk 4 ⟨2575, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_176 :
    m8b_16abba_evBoxOk 4 ⟨2591, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_177 :
    m8b_16abba_evBoxOk 4 ⟨2607, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_178 :
    m8b_16abba_evBoxOk 4 ⟨2623, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_179 :
    m8b_16abba_evBoxOk 4 ⟨2639, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_180 :
    m8b_16abba_evBoxOk 4 ⟨2655, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_181 :
    m8b_16abba_evBoxOk 4 ⟨2671, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_182 :
    m8b_16abba_evBoxOk 4 ⟨2687, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_183 :
    m8b_16abba_evBoxOk 4 ⟨2703, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_184 :
    m8b_16abba_evBoxOk 4 ⟨2719, 2735, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_185 :
    m8b_16abba_evBoxOk 4 ⟨2735, 2751, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_186 :
    m8b_16abba_evBoxOk 4 ⟨2751, 2767, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_187 :
    m8b_16abba_evBoxOk 4 ⟨2767, 2783, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_188 :
    m8b_16abba_evBoxOk 4 ⟨2783, 2799, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_189 :
    m8b_16abba_evBoxOk 4 ⟨2799, 2815, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_190 :
    m8b_16abba_evBoxOk 4 ⟨2815, 2831, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_191 :
    m8b_16abba_evBoxOk 4 ⟨2831, 2847, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_192 :
    m8b_16abba_evBoxOk 4 ⟨2847, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_193 :
    m8b_16abba_evBoxOk 4 ⟨2863, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_194 :
    m8b_16abba_evBoxOk 4 ⟨2879, 2895, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_195 :
    m8b_16abba_evBoxOk 4 ⟨2895, 2911, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_196 :
    m8b_16abba_evBoxOk 4 ⟨2911, 2927, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_197 :
    m8b_16abba_evBoxOk 4 ⟨2927, 2943, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_198 :
    m8b_16abba_evBoxOk 4 ⟨2943, 2959, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_199 :
    m8b_16abba_evBoxOk 4 ⟨2959, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_200 :
    m8b_16abba_evBoxOk 4 ⟨2975, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_201 :
    m8b_16abba_evBoxOk 4 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_202 :
    m8b_16abba_evBoxOk 4 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_203 :
    m8b_16abba_evBoxOk 4 ⟨3023, 3055, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_204 :
    m8b_16abba_evBoxOk 4 ⟨3055, 3087, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_205 :
    m8b_16abba_evBoxOk 4 ⟨3087, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_206 :
    m8b_16abba_evBoxOk 4 ⟨3119, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_207 :
    m8b_16abba_evBoxOk 4 ⟨3151, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_208 :
    m8b_16abba_evBoxOk 4 ⟨3183, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_209 :
    m8b_16abba_evBoxOk 4 ⟨3215, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_210 :
    m8b_16abba_evBoxOk 4 ⟨3247, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_211 :
    m8b_16abba_evBoxOk 4 ⟨3279, 3311, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_212 :
    m8b_16abba_evBoxOk 4 ⟨3311, 3343, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_213 :
    m8b_16abba_evBoxOk 4 ⟨3343, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_214 :
    m8b_16abba_evBoxOk 4 ⟨3375, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_215 :
    m8b_16abba_evBoxOk 4 ⟨3407, 3439, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_216 :
    m8b_16abba_evBoxOk 4 ⟨3439, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_217 :
    m8b_16abba_evBoxOk 4 ⟨3471, 3503, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_218 :
    m8b_16abba_evBoxOk 4 ⟨3503, 3535, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_219 :
    m8b_16abba_evBoxOk 4 ⟨3535, 3567, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_220 :
    m8b_16abba_evBoxOk 4 ⟨3567, 3599, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_221 :
    m8b_16abba_evBoxOk 4 ⟨3599, 3631, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_222 :
    m8b_16abba_evBoxOk 4 ⟨3631, 3663, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_223 :
    m8b_16abba_evBoxOk 4 ⟨3663, 3695, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_224 :
    m8b_16abba_evBoxOk 4 ⟨3695, 3727, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_225 :
    m8b_16abba_evBoxOk 4 ⟨3727, 3759, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_226 :
    m8b_16abba_evBoxOk 4 ⟨3759, 3823, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_227 :
    m8b_16abba_evBoxOk 4 ⟨3823, 3887, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_228 :
    m8b_16abba_evBoxOk 4 ⟨3887, 3951, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_229 :
    m8b_16abba_evBoxOk 4 ⟨3951, 4015, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_230 :
    m8b_16abba_evBoxOk 4 ⟨4015, 4079, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_231 :
    m8b_16abba_evBoxOk 4 ⟨4079, 4143, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_232 :
    m8b_16abba_evBoxOk 4 ⟨4143, 4207, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_233 :
    m8b_16abba_evBoxOk 4 ⟨4207, 4271, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_234 :
    m8b_16abba_evBoxOk 4 ⟨4271, 4335, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_235 :
    m8b_16abba_evBoxOk 4 ⟨4335, 4399, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_236 :
    m8b_16abba_evBoxOk 4 ⟨4399, 4463, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_237 :
    m8b_16abba_evBoxOk 4 ⟨4463, 4527, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_238 :
    m8b_16abba_evBoxOk 4 ⟨4527, 4591, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_239 :
    m8b_16abba_evBoxOk 4 ⟨4591, 4655, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_240 :
    m8b_16abba_evBoxOk 4 ⟨4655, 4719, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_241 :
    m8b_16abba_evBoxOk 4 ⟨4719, 4783, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_242 :
    m8b_16abba_evBoxOk 4 ⟨4783, 4847, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_243 :
    m8b_16abba_evBoxOk 4 ⟨4847, 4911, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_244 :
    m8b_16abba_evBoxOk 4 ⟨4911, 4975, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_245 :
    m8b_16abba_evBoxOk 4 ⟨4975, 5039, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_246 :
    m8b_16abba_evBoxOk 4 ⟨5039, 5103, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_247 :
    m8b_16abba_evBoxOk 4 ⟨5103, 5231, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_248 :
    m8b_16abba_evBoxOk 4 ⟨5231, 5359, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_249 :
    m8b_16abba_evBoxOk 4 ⟨5359, 5487, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_250 :
    m8b_16abba_evBoxOk 4 ⟨5487, 5615, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_251 :
    m8b_16abba_evBoxOk 4 ⟨5615, 5743, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_252 :
    m8b_16abba_evBoxOk 4 ⟨5743, 5871, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_253 :
    m8b_16abba_evBoxOk 4 ⟨5871, 5999, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_254 :
    m8b_16abba_evBoxOk 4 ⟨5999, 6127, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_255 :
    m8b_16abba_evBoxOk 4 ⟨6127, 6255, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_256 :
    m8b_16abba_evBoxOk 4 ⟨6255, 6383, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_257 :
    m8b_16abba_evBoxOk 4 ⟨6383, 6511, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_258 :
    m8b_16abba_evBoxOk 4 ⟨6511, 6639, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_259 :
    m8b_16abba_evBoxOk 4 ⟨6639, 6767, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_260 :
    m8b_16abba_evBoxOk 4 ⟨6767, 6895, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_261 :
    m8b_16abba_evBoxOk 4 ⟨6895, 7023, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_262 :
    m8b_16abba_evBoxOk 4 ⟨7023, 7151, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_263 :
    m8b_16abba_evBoxOk 4 ⟨7151, 7279, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_264 :
    m8b_16abba_evBoxOk 4 ⟨7279, 7407, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_265 :
    m8b_16abba_evBoxOk 4 ⟨7407, 7535, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_266 :
    m8b_16abba_evBoxOk 4 ⟨7535, 7663, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_267 :
    m8b_16abba_evBoxOk 4 ⟨7663, 7791, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_268 :
    m8b_16abba_evBoxOk 4 ⟨7791, 8047, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_269 :
    m8b_16abba_evBoxOk 4 ⟨8047, 8303, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_270 :
    m8b_16abba_evBoxOk 4 ⟨8303, 8559, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_271 :
    m8b_16abba_evBoxOk 4 ⟨8559, 8815, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_272 :
    m8b_16abba_evBoxOk 4 ⟨8815, 9071, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_273 :
    m8b_16abba_evBoxOk 4 ⟨9071, 9327, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_274 :
    m8b_16abba_evBoxOk 4 ⟨9327, 9583, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_275 :
    m8b_16abba_evBoxOk 4 ⟨9583, 9839, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_276 :
    m8b_16abba_evBoxOk 4 ⟨9839, 10095, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_277 :
    m8b_16abba_evBoxOk 4 ⟨10095, 10351, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_278 :
    m8b_16abba_evBoxOk 4 ⟨10351, 10607, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_279 :
    m8b_16abba_evBoxOk 4 ⟨10607, 10863, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_280 :
    m8b_16abba_evBoxOk 4 ⟨10863, 11119, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_281 :
    m8b_16abba_evBoxOk 4 ⟨11119, 11375, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_282 :
    m8b_16abba_evBoxOk 4 ⟨11375, 11631, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_283 :
    m8b_16abba_evBoxOk 4 ⟨11631, 11887, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_284 :
    m8b_16abba_evBoxOk 4 ⟨11887, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      1647 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      5 1 (m8b_16abba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_59 <|
  hr
private theorem m8b_16abba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      2127 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      1647 256 (m8b_16abba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_119 <|
  hr
private theorem m8b_16abba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      2655 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      2127 256 (m8b_16abba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_179 <|
  hr
private theorem m8b_16abba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      4655 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      2655 256 (m8b_16abba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_239 <|
  hr
private theorem m8b_16abba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      4655 256 m8b_16abba_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev4_284 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_16abba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      4 48 1
      5 1 m8b_16abba_ev4_boxes = true :=
  m8b_16abba_ev4_ok_s0 <|
  m8b_16abba_ev4_ok_s1 <|
  m8b_16abba_ev4_ok_s2 <|
  m8b_16abba_ev4_ok_s3 <|
  m8b_16abba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
