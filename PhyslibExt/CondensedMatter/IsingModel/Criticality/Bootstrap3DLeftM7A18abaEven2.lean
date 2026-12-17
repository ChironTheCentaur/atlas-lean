/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18abaCore

/-!
# Mixed Even Chunk 2 for `[0.51425,0.515]x[1.2,1.20125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7a_18aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18aba_ev4_0 :
    m7a_18aba_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_1 :
    m7a_18aba_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_2 :
    m7a_18aba_evBoxOk 4 ⟨1283, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_3 :
    m7a_18aba_evBoxOk 4 ⟨1287, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_4 :
    m7a_18aba_evBoxOk 4 ⟨1291, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_5 :
    m7a_18aba_evBoxOk 4 ⟨1295, 1299, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_6 :
    m7a_18aba_evBoxOk 4 ⟨1299, 1303, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_7 :
    m7a_18aba_evBoxOk 4 ⟨1303, 1307, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_8 :
    m7a_18aba_evBoxOk 4 ⟨1307, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_9 :
    m7a_18aba_evBoxOk 4 ⟨1311, 1315, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_10 :
    m7a_18aba_evBoxOk 4 ⟨1315, 1319, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_11 :
    m7a_18aba_evBoxOk 4 ⟨1319, 1323, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_12 :
    m7a_18aba_evBoxOk 4 ⟨1323, 1327, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_13 :
    m7a_18aba_evBoxOk 4 ⟨1327, 1331, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_14 :
    m7a_18aba_evBoxOk 4 ⟨1331, 1335, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_15 :
    m7a_18aba_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_16 :
    m7a_18aba_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_17 :
    m7a_18aba_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_18 :
    m7a_18aba_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_19 :
    m7a_18aba_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_20 :
    m7a_18aba_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_21 :
    m7a_18aba_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_22 :
    m7a_18aba_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_23 :
    m7a_18aba_evBoxOk 4 ⟨1367, 1375, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_24 :
    m7a_18aba_evBoxOk 4 ⟨1375, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_25 :
    m7a_18aba_evBoxOk 4 ⟨1383, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_26 :
    m7a_18aba_evBoxOk 4 ⟨1391, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_27 :
    m7a_18aba_evBoxOk 4 ⟨1399, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_28 :
    m7a_18aba_evBoxOk 4 ⟨1407, 1415, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_29 :
    m7a_18aba_evBoxOk 4 ⟨1415, 1423, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_30 :
    m7a_18aba_evBoxOk 4 ⟨1423, 1431, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_31 :
    m7a_18aba_evBoxOk 4 ⟨1431, 1439, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_32 :
    m7a_18aba_evBoxOk 4 ⟨1439, 1447, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_33 :
    m7a_18aba_evBoxOk 4 ⟨1447, 1455, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_34 :
    m7a_18aba_evBoxOk 4 ⟨1455, 1463, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_35 :
    m7a_18aba_evBoxOk 4 ⟨1463, 1471, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_36 :
    m7a_18aba_evBoxOk 4 ⟨1471, 1479, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_37 :
    m7a_18aba_evBoxOk 4 ⟨1479, 1487, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_38 :
    m7a_18aba_evBoxOk 4 ⟨1487, 1495, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_39 :
    m7a_18aba_evBoxOk 4 ⟨1495, 1503, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_40 :
    m7a_18aba_evBoxOk 4 ⟨1503, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_41 :
    m7a_18aba_evBoxOk 4 ⟨1511, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_42 :
    m7a_18aba_evBoxOk 4 ⟨1519, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_43 :
    m7a_18aba_evBoxOk 4 ⟨1527, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_44 :
    m7a_18aba_evBoxOk 4 ⟨1535, 1543, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_45 :
    m7a_18aba_evBoxOk 4 ⟨1543, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_46 :
    m7a_18aba_evBoxOk 4 ⟨1551, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_47 :
    m7a_18aba_evBoxOk 4 ⟨1559, 1567, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_48 :
    m7a_18aba_evBoxOk 4 ⟨1567, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_49 :
    m7a_18aba_evBoxOk 4 ⟨1575, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_50 :
    m7a_18aba_evBoxOk 4 ⟨1583, 1591, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_51 :
    m7a_18aba_evBoxOk 4 ⟨1591, 1599, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_52 :
    m7a_18aba_evBoxOk 4 ⟨1599, 1607, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_53 :
    m7a_18aba_evBoxOk 4 ⟨1607, 1615, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_54 :
    m7a_18aba_evBoxOk 4 ⟨1615, 1623, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_55 :
    m7a_18aba_evBoxOk 4 ⟨1623, 1631, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_56 :
    m7a_18aba_evBoxOk 4 ⟨1631, 1639, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_57 :
    m7a_18aba_evBoxOk 4 ⟨1639, 1647, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_58 :
    m7a_18aba_evBoxOk 4 ⟨1647, 1655, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_59 :
    m7a_18aba_evBoxOk 4 ⟨1655, 1663, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_60 :
    m7a_18aba_evBoxOk 4 ⟨1663, 1671, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_61 :
    m7a_18aba_evBoxOk 4 ⟨1671, 1679, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_62 :
    m7a_18aba_evBoxOk 4 ⟨1679, 1687, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_63 :
    m7a_18aba_evBoxOk 4 ⟨1687, 1695, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_64 :
    m7a_18aba_evBoxOk 4 ⟨1695, 1703, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_65 :
    m7a_18aba_evBoxOk 4 ⟨1703, 1711, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_66 :
    m7a_18aba_evBoxOk 4 ⟨1711, 1719, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_67 :
    m7a_18aba_evBoxOk 4 ⟨1719, 1727, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_68 :
    m7a_18aba_evBoxOk 4 ⟨1727, 1735, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_69 :
    m7a_18aba_evBoxOk 4 ⟨1735, 1743, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_70 :
    m7a_18aba_evBoxOk 4 ⟨1743, 1751, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_71 :
    m7a_18aba_evBoxOk 4 ⟨1751, 1759, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_72 :
    m7a_18aba_evBoxOk 4 ⟨1759, 1767, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_73 :
    m7a_18aba_evBoxOk 4 ⟨1767, 1775, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_74 :
    m7a_18aba_evBoxOk 4 ⟨1775, 1783, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_75 :
    m7a_18aba_evBoxOk 4 ⟨1783, 1791, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_76 :
    m7a_18aba_evBoxOk 4 ⟨1791, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_77 :
    m7a_18aba_evBoxOk 4 ⟨1799, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_78 :
    m7a_18aba_evBoxOk 4 ⟨1807, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_79 :
    m7a_18aba_evBoxOk 4 ⟨1815, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_80 :
    m7a_18aba_evBoxOk 4 ⟨1823, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_81 :
    m7a_18aba_evBoxOk 4 ⟨1831, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_82 :
    m7a_18aba_evBoxOk 4 ⟨1839, 1847, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_83 :
    m7a_18aba_evBoxOk 4 ⟨1847, 1855, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_84 :
    m7a_18aba_evBoxOk 4 ⟨1855, 1863, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_85 :
    m7a_18aba_evBoxOk 4 ⟨1863, 1871, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_86 :
    m7a_18aba_evBoxOk 4 ⟨1871, 1879, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_87 :
    m7a_18aba_evBoxOk 4 ⟨1879, 1887, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_88 :
    m7a_18aba_evBoxOk 4 ⟨1887, 1895, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_89 :
    m7a_18aba_evBoxOk 4 ⟨1895, 1903, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_90 :
    m7a_18aba_evBoxOk 4 ⟨1903, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_91 :
    m7a_18aba_evBoxOk 4 ⟨1911, 1919, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_92 :
    m7a_18aba_evBoxOk 4 ⟨1919, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_93 :
    m7a_18aba_evBoxOk 4 ⟨1927, 1935, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_94 :
    m7a_18aba_evBoxOk 4 ⟨1935, 1943, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_95 :
    m7a_18aba_evBoxOk 4 ⟨1943, 1951, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_96 :
    m7a_18aba_evBoxOk 4 ⟨1951, 1959, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_97 :
    m7a_18aba_evBoxOk 4 ⟨1959, 1967, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_98 :
    m7a_18aba_evBoxOk 4 ⟨1967, 1975, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_99 :
    m7a_18aba_evBoxOk 4 ⟨1975, 1983, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_100 :
    m7a_18aba_evBoxOk 4 ⟨1983, 1991, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_101 :
    m7a_18aba_evBoxOk 4 ⟨1991, 1999, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_102 :
    m7a_18aba_evBoxOk 4 ⟨1999, 2007, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_103 :
    m7a_18aba_evBoxOk 4 ⟨2007, 2015, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_104 :
    m7a_18aba_evBoxOk 4 ⟨2015, 2023, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_105 :
    m7a_18aba_evBoxOk 4 ⟨2023, 2031, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_106 :
    m7a_18aba_evBoxOk 4 ⟨2031, 2039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_107 :
    m7a_18aba_evBoxOk 4 ⟨2039, 2047, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_108 :
    m7a_18aba_evBoxOk 4 ⟨2047, 2055, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_109 :
    m7a_18aba_evBoxOk 4 ⟨2055, 2063, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_110 :
    m7a_18aba_evBoxOk 4 ⟨2063, 2071, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_111 :
    m7a_18aba_evBoxOk 4 ⟨2071, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_112 :
    m7a_18aba_evBoxOk 4 ⟨2087, 2103, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_113 :
    m7a_18aba_evBoxOk 4 ⟨2103, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_114 :
    m7a_18aba_evBoxOk 4 ⟨2119, 2135, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_115 :
    m7a_18aba_evBoxOk 4 ⟨2135, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_116 :
    m7a_18aba_evBoxOk 4 ⟨2151, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_117 :
    m7a_18aba_evBoxOk 4 ⟨2167, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_118 :
    m7a_18aba_evBoxOk 4 ⟨2183, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_119 :
    m7a_18aba_evBoxOk 4 ⟨2199, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_120 :
    m7a_18aba_evBoxOk 4 ⟨2215, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_121 :
    m7a_18aba_evBoxOk 4 ⟨2231, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_122 :
    m7a_18aba_evBoxOk 4 ⟨2247, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_123 :
    m7a_18aba_evBoxOk 4 ⟨2263, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_124 :
    m7a_18aba_evBoxOk 4 ⟨2279, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_125 :
    m7a_18aba_evBoxOk 4 ⟨2295, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_126 :
    m7a_18aba_evBoxOk 4 ⟨2311, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_127 :
    m7a_18aba_evBoxOk 4 ⟨2327, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_128 :
    m7a_18aba_evBoxOk 4 ⟨2343, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_129 :
    m7a_18aba_evBoxOk 4 ⟨2359, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_130 :
    m7a_18aba_evBoxOk 4 ⟨2375, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_131 :
    m7a_18aba_evBoxOk 4 ⟨2391, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_132 :
    m7a_18aba_evBoxOk 4 ⟨2407, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_133 :
    m7a_18aba_evBoxOk 4 ⟨2423, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_134 :
    m7a_18aba_evBoxOk 4 ⟨2439, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_135 :
    m7a_18aba_evBoxOk 4 ⟨2455, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_136 :
    m7a_18aba_evBoxOk 4 ⟨2471, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_137 :
    m7a_18aba_evBoxOk 4 ⟨2487, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_138 :
    m7a_18aba_evBoxOk 4 ⟨2503, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_139 :
    m7a_18aba_evBoxOk 4 ⟨2519, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_140 :
    m7a_18aba_evBoxOk 4 ⟨2535, 2551, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_141 :
    m7a_18aba_evBoxOk 4 ⟨2551, 2567, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_142 :
    m7a_18aba_evBoxOk 4 ⟨2567, 2583, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_143 :
    m7a_18aba_evBoxOk 4 ⟨2583, 2599, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_144 :
    m7a_18aba_evBoxOk 4 ⟨2599, 2615, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_145 :
    m7a_18aba_evBoxOk 4 ⟨2615, 2631, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_146 :
    m7a_18aba_evBoxOk 4 ⟨2631, 2647, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_147 :
    m7a_18aba_evBoxOk 4 ⟨2647, 2663, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_148 :
    m7a_18aba_evBoxOk 4 ⟨2663, 2679, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_149 :
    m7a_18aba_evBoxOk 4 ⟨2679, 2695, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_150 :
    m7a_18aba_evBoxOk 4 ⟨2695, 2711, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_151 :
    m7a_18aba_evBoxOk 4 ⟨2711, 2727, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_152 :
    m7a_18aba_evBoxOk 4 ⟨2727, 2743, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_153 :
    m7a_18aba_evBoxOk 4 ⟨2743, 2759, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_154 :
    m7a_18aba_evBoxOk 4 ⟨2759, 2775, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_155 :
    m7a_18aba_evBoxOk 4 ⟨2775, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_156 :
    m7a_18aba_evBoxOk 4 ⟨2807, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_157 :
    m7a_18aba_evBoxOk 4 ⟨2839, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_158 :
    m7a_18aba_evBoxOk 4 ⟨2871, 2903, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_159 :
    m7a_18aba_evBoxOk 4 ⟨2903, 2935, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_160 :
    m7a_18aba_evBoxOk 4 ⟨2935, 2967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_161 :
    m7a_18aba_evBoxOk 4 ⟨2967, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_162 :
    m7a_18aba_evBoxOk 4 ⟨2999, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_163 :
    m7a_18aba_evBoxOk 4 ⟨3031, 3063, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_164 :
    m7a_18aba_evBoxOk 4 ⟨3063, 3095, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_165 :
    m7a_18aba_evBoxOk 4 ⟨3095, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_166 :
    m7a_18aba_evBoxOk 4 ⟨3127, 3159, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_167 :
    m7a_18aba_evBoxOk 4 ⟨3159, 3191, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_168 :
    m7a_18aba_evBoxOk 4 ⟨3191, 3223, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_169 :
    m7a_18aba_evBoxOk 4 ⟨3223, 3255, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_170 :
    m7a_18aba_evBoxOk 4 ⟨3255, 3287, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_171 :
    m7a_18aba_evBoxOk 4 ⟨3287, 3351, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_172 :
    m7a_18aba_evBoxOk 4 ⟨3351, 3415, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_173 :
    m7a_18aba_evBoxOk 4 ⟨3415, 3479, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_174 :
    m7a_18aba_evBoxOk 4 ⟨3479, 3543, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_175 :
    m7a_18aba_evBoxOk 4 ⟨3543, 3607, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_176 :
    m7a_18aba_evBoxOk 4 ⟨3607, 3671, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_177 :
    m7a_18aba_evBoxOk 4 ⟨3671, 3735, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_178 :
    m7a_18aba_evBoxOk 4 ⟨3735, 3799, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_179 :
    m7a_18aba_evBoxOk 4 ⟨3799, 3863, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_180 :
    m7a_18aba_evBoxOk 4 ⟨3863, 3927, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_181 :
    m7a_18aba_evBoxOk 4 ⟨3927, 3991, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_182 :
    m7a_18aba_evBoxOk 4 ⟨3991, 4055, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_183 :
    m7a_18aba_evBoxOk 4 ⟨4055, 4119, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_184 :
    m7a_18aba_evBoxOk 4 ⟨4119, 4183, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_185 :
    m7a_18aba_evBoxOk 4 ⟨4183, 4247, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_186 :
    m7a_18aba_evBoxOk 4 ⟨4247, 4311, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_187 :
    m7a_18aba_evBoxOk 4 ⟨4311, 4439, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_188 :
    m7a_18aba_evBoxOk 4 ⟨4439, 4567, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_189 :
    m7a_18aba_evBoxOk 4 ⟨4567, 4695, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_190 :
    m7a_18aba_evBoxOk 4 ⟨4695, 4823, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_191 :
    m7a_18aba_evBoxOk 4 ⟨4823, 4951, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_192 :
    m7a_18aba_evBoxOk 4 ⟨4951, 5079, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_193 :
    m7a_18aba_evBoxOk 4 ⟨5079, 5207, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_194 :
    m7a_18aba_evBoxOk 4 ⟨5207, 5335, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_195 :
    m7a_18aba_evBoxOk 4 ⟨5335, 5463, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_196 :
    m7a_18aba_evBoxOk 4 ⟨5463, 5591, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_197 :
    m7a_18aba_evBoxOk 4 ⟨5591, 5719, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_198 :
    m7a_18aba_evBoxOk 4 ⟨5719, 5847, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_199 :
    m7a_18aba_evBoxOk 4 ⟨5847, 5975, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_200 :
    m7a_18aba_evBoxOk 4 ⟨5975, 6103, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_201 :
    m7a_18aba_evBoxOk 4 ⟨6103, 6231, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_202 :
    m7a_18aba_evBoxOk 4 ⟨6231, 6359, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_203 :
    m7a_18aba_evBoxOk 4 ⟨6359, 6615, 256, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_204 :
    m7a_18aba_evBoxOk 4 ⟨6615, 6871, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_205 :
    m7a_18aba_evBoxOk 4 ⟨6871, 7127, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_206 :
    m7a_18aba_evBoxOk 4 ⟨7127, 7383, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_207 :
    m7a_18aba_evBoxOk 4 ⟨7383, 7639, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_208 :
    m7a_18aba_evBoxOk 4 ⟨7639, 7895, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_209 :
    m7a_18aba_evBoxOk 4 ⟨7895, 8151, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_210 :
    m7a_18aba_evBoxOk 4 ⟨8151, 8407, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_211 :
    m7a_18aba_evBoxOk 4 ⟨8407, 8663, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_212 :
    m7a_18aba_evBoxOk 4 ⟨8663, 8919, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_213 :
    m7a_18aba_evBoxOk 4 ⟨8919, 9175, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_214 :
    m7a_18aba_evBoxOk 4 ⟨9175, 9431, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_215 :
    m7a_18aba_evBoxOk 4 ⟨9431, 9687, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_216 :
    m7a_18aba_evBoxOk 4 ⟨9687, 9943, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_217 :
    m7a_18aba_evBoxOk 4 ⟨9943, 10199, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_218 :
    m7a_18aba_evBoxOk 4 ⟨10199, 10455, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_219 :
    m7a_18aba_evBoxOk 4 ⟨10455, 10711, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_220 :
    m7a_18aba_evBoxOk 4 ⟨10711, 11223, 256, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_221 :
    m7a_18aba_evBoxOk 4 ⟨11223, 11735, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_222 :
    m7a_18aba_evBoxOk 4 ⟨11735, 12288, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7a_18aba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      1663 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      5 1 (m7a_18aba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_59 <|
  hr
private theorem m7a_18aba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      2215 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      1663 256 (m7a_18aba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_119 <|
  hr
private theorem m7a_18aba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      3863 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      2215 256 (m7a_18aba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_179 <|
  hr
private theorem m7a_18aba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      3863 256 m7a_18aba_ev4_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7a_18aba_ev4_222 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7a_18aba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aba_m11 m7a_18aba_m12 m7a_18aba_m22
      m7a_18aba_m11Col m7a_18aba_m12Col m7a_18aba_m22Col
      m7a_18aba_hsI m7a_18aba_hσI m7a_18aba_heI
      4 48 1
      5 1 m7a_18aba_ev4_boxes = true :=
  m7a_18aba_ev4_ok_s0 <|
  m7a_18aba_ev4_ok_s1 <|
  m7a_18aba_ev4_ok_s2 <|
  m7a_18aba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
