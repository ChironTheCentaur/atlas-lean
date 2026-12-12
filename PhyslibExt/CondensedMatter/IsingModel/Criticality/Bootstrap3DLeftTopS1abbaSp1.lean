/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 1 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp4_0 :
    ltS1abba_boxOk 4 ⟨1280, 1281, 256, 18, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_1 :
    ltS1abba_boxOk 4 ⟨1281, 1283, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_2 :
    ltS1abba_boxOk 4 ⟨1283, 1287, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_3 :
    ltS1abba_boxOk 4 ⟨1287, 1295, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_4 :
    ltS1abba_boxOk 4 ⟨1295, 1303, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_5 :
    ltS1abba_boxOk 4 ⟨1303, 1311, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_6 :
    ltS1abba_boxOk 4 ⟨1311, 1319, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_7 :
    ltS1abba_boxOk 4 ⟨1319, 1335, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_8 :
    ltS1abba_boxOk 4 ⟨1335, 1351, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_9 :
    ltS1abba_boxOk 4 ⟨1351, 1367, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_10 :
    ltS1abba_boxOk 4 ⟨1367, 1383, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_11 :
    ltS1abba_boxOk 4 ⟨1383, 1399, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_12 :
    ltS1abba_boxOk 4 ⟨1399, 1415, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_13 :
    ltS1abba_boxOk 4 ⟨1415, 1431, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_14 :
    ltS1abba_boxOk 4 ⟨1431, 1447, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_15 :
    ltS1abba_boxOk 4 ⟨1447, 1463, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_16 :
    ltS1abba_boxOk 4 ⟨1463, 1479, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_17 :
    ltS1abba_boxOk 4 ⟨1479, 1495, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_18 :
    ltS1abba_boxOk 4 ⟨1495, 1511, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_19 :
    ltS1abba_boxOk 4 ⟨1511, 1527, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_20 :
    ltS1abba_boxOk 4 ⟨1527, 1543, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_21 :
    ltS1abba_boxOk 4 ⟨1543, 1559, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_22 :
    ltS1abba_boxOk 4 ⟨1559, 1575, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_23 :
    ltS1abba_boxOk 4 ⟨1575, 1591, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_24 :
    ltS1abba_boxOk 4 ⟨1591, 1607, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_25 :
    ltS1abba_boxOk 4 ⟨1607, 1623, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_26 :
    ltS1abba_boxOk 4 ⟨1623, 1639, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_27 :
    ltS1abba_boxOk 4 ⟨1639, 1655, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_28 :
    ltS1abba_boxOk 4 ⟨1655, 1671, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_29 :
    ltS1abba_boxOk 4 ⟨1671, 1679, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_30 :
    ltS1abba_boxOk 4 ⟨1679, 1687, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_31 :
    ltS1abba_boxOk 4 ⟨1687, 1695, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_32 :
    ltS1abba_boxOk 4 ⟨1695, 1703, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_33 :
    ltS1abba_boxOk 4 ⟨1703, 1711, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_34 :
    ltS1abba_boxOk 4 ⟨1711, 1719, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_35 :
    ltS1abba_boxOk 4 ⟨1719, 1727, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_36 :
    ltS1abba_boxOk 4 ⟨1727, 1735, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_37 :
    ltS1abba_boxOk 4 ⟨1735, 1743, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_38 :
    ltS1abba_boxOk 4 ⟨1743, 1751, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_39 :
    ltS1abba_boxOk 4 ⟨1751, 1759, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_40 :
    ltS1abba_boxOk 4 ⟨1759, 1767, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_41 :
    ltS1abba_boxOk 4 ⟨1767, 1775, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_42 :
    ltS1abba_boxOk 4 ⟨1775, 1783, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_43 :
    ltS1abba_boxOk 4 ⟨1783, 1791, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_44 :
    ltS1abba_boxOk 4 ⟨1791, 1795, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_45 :
    ltS1abba_boxOk 4 ⟨1795, 1799, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_46 :
    ltS1abba_boxOk 4 ⟨1799, 1803, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_47 :
    ltS1abba_boxOk 4 ⟨1803, 1807, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_48 :
    ltS1abba_boxOk 4 ⟨1807, 1811, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_49 :
    ltS1abba_boxOk 4 ⟨1811, 1815, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_50 :
    ltS1abba_boxOk 4 ⟨1815, 1819, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_51 :
    ltS1abba_boxOk 4 ⟨1819, 1823, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_52 :
    ltS1abba_boxOk 4 ⟨1823, 1827, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_53 :
    ltS1abba_boxOk 4 ⟨1827, 1831, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_54 :
    ltS1abba_boxOk 4 ⟨1831, 1835, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_55 :
    ltS1abba_boxOk 4 ⟨1835, 1839, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_56 :
    ltS1abba_boxOk 4 ⟨1839, 1843, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_57 :
    ltS1abba_boxOk 4 ⟨1843, 1847, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_58 :
    ltS1abba_boxOk 4 ⟨1847, 1851, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_59 :
    ltS1abba_boxOk 4 ⟨1851, 1855, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_60 :
    ltS1abba_boxOk 4 ⟨1855, 1859, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_61 :
    ltS1abba_boxOk 4 ⟨1859, 1863, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_62 :
    ltS1abba_boxOk 4 ⟨1863, 1867, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_63 :
    ltS1abba_boxOk 4 ⟨1867, 1871, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_64 :
    ltS1abba_boxOk 4 ⟨1871, 1875, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_65 :
    ltS1abba_boxOk 4 ⟨1875, 1879, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_66 :
    ltS1abba_boxOk 4 ⟨1879, 1883, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_67 :
    ltS1abba_boxOk 4 ⟨1883, 1891, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_68 :
    ltS1abba_boxOk 4 ⟨1891, 1899, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_69 :
    ltS1abba_boxOk 4 ⟨1899, 1907, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_70 :
    ltS1abba_boxOk 4 ⟨1907, 1915, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_71 :
    ltS1abba_boxOk 4 ⟨1915, 1923, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_72 :
    ltS1abba_boxOk 4 ⟨1923, 1931, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_73 :
    ltS1abba_boxOk 4 ⟨1931, 1939, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_74 :
    ltS1abba_boxOk 4 ⟨1939, 1947, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_75 :
    ltS1abba_boxOk 4 ⟨1947, 1955, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_76 :
    ltS1abba_boxOk 4 ⟨1955, 1963, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_77 :
    ltS1abba_boxOk 4 ⟨1963, 1971, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_78 :
    ltS1abba_boxOk 4 ⟨1971, 1979, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_79 :
    ltS1abba_boxOk 4 ⟨1979, 1995, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_80 :
    ltS1abba_boxOk 4 ⟨1995, 2011, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_81 :
    ltS1abba_boxOk 4 ⟨2011, 2027, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_82 :
    ltS1abba_boxOk 4 ⟨2027, 2043, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_83 :
    ltS1abba_boxOk 4 ⟨2043, 2059, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_84 :
    ltS1abba_boxOk 4 ⟨2059, 2075, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_85 :
    ltS1abba_boxOk 4 ⟨2075, 2091, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_86 :
    ltS1abba_boxOk 4 ⟨2091, 2107, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_87 :
    ltS1abba_boxOk 4 ⟨2107, 2123, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_88 :
    ltS1abba_boxOk 4 ⟨2123, 2139, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_89 :
    ltS1abba_boxOk 4 ⟨2139, 2155, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_90 :
    ltS1abba_boxOk 4 ⟨2155, 2171, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_91 :
    ltS1abba_boxOk 4 ⟨2171, 2187, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_92 :
    ltS1abba_boxOk 4 ⟨2187, 2203, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_93 :
    ltS1abba_boxOk 4 ⟨2203, 2219, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_94 :
    ltS1abba_boxOk 4 ⟨2219, 2251, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_95 :
    ltS1abba_boxOk 4 ⟨2251, 2283, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_96 :
    ltS1abba_boxOk 4 ⟨2283, 2315, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_97 :
    ltS1abba_boxOk 4 ⟨2315, 2347, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_98 :
    ltS1abba_boxOk 4 ⟨2347, 2379, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_99 :
    ltS1abba_boxOk 4 ⟨2379, 2411, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_100 :
    ltS1abba_boxOk 4 ⟨2411, 2443, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_101 :
    ltS1abba_boxOk 4 ⟨2443, 2475, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_102 :
    ltS1abba_boxOk 4 ⟨2475, 2507, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_103 :
    ltS1abba_boxOk 4 ⟨2507, 2539, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_104 :
    ltS1abba_boxOk 4 ⟨2539, 2571, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_105 :
    ltS1abba_boxOk 4 ⟨2571, 2603, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_106 :
    ltS1abba_boxOk 4 ⟨2603, 2635, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_107 :
    ltS1abba_boxOk 4 ⟨2635, 2667, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_108 :
    ltS1abba_boxOk 4 ⟨2667, 2699, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_109 :
    ltS1abba_boxOk 4 ⟨2699, 2731, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_110 :
    ltS1abba_boxOk 4 ⟨2731, 2763, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_111 :
    ltS1abba_boxOk 4 ⟨2763, 2827, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_112 :
    ltS1abba_boxOk 4 ⟨2827, 2891, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_113 :
    ltS1abba_boxOk 4 ⟨2891, 2955, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_114 :
    ltS1abba_boxOk 4 ⟨2955, 3019, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_115 :
    ltS1abba_boxOk 4 ⟨3019, 3083, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_116 :
    ltS1abba_boxOk 4 ⟨3083, 3147, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_117 :
    ltS1abba_boxOk 4 ⟨3147, 3211, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_118 :
    ltS1abba_boxOk 4 ⟨3211, 3275, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_119 :
    ltS1abba_boxOk 4 ⟨3275, 3339, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_120 :
    ltS1abba_boxOk 4 ⟨3339, 3403, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_121 :
    ltS1abba_boxOk 4 ⟨3403, 3467, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_122 :
    ltS1abba_boxOk 4 ⟨3467, 3531, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_123 :
    ltS1abba_boxOk 4 ⟨3531, 3595, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_124 :
    ltS1abba_boxOk 4 ⟨3595, 3659, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_125 :
    ltS1abba_boxOk 4 ⟨3659, 3723, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_126 :
    ltS1abba_boxOk 4 ⟨3723, 3851, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_127 :
    ltS1abba_boxOk 4 ⟨3851, 3979, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_128 :
    ltS1abba_boxOk 4 ⟨3979, 4107, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_129 :
    ltS1abba_boxOk 4 ⟨4107, 4235, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_130 :
    ltS1abba_boxOk 4 ⟨4235, 4363, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_131 :
    ltS1abba_boxOk 4 ⟨4363, 4491, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_132 :
    ltS1abba_boxOk 4 ⟨4491, 4619, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_133 :
    ltS1abba_boxOk 4 ⟨4619, 4747, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_134 :
    ltS1abba_boxOk 4 ⟨4747, 4875, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_135 :
    ltS1abba_boxOk 4 ⟨4875, 5003, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_136 :
    ltS1abba_boxOk 4 ⟨5003, 5131, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_137 :
    ltS1abba_boxOk 4 ⟨5131, 5259, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_138 :
    ltS1abba_boxOk 4 ⟨5259, 5515, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_139 :
    ltS1abba_boxOk 4 ⟨5515, 5771, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_140 :
    ltS1abba_boxOk 4 ⟨5771, 6027, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_141 :
    ltS1abba_boxOk 4 ⟨6027, 6283, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_142 :
    ltS1abba_boxOk 4 ⟨6283, 6539, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_143 :
    ltS1abba_boxOk 4 ⟨6539, 6795, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_144 :
    ltS1abba_boxOk 4 ⟨6795, 7051, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_145 :
    ltS1abba_boxOk 4 ⟨7051, 7307, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_146 :
    ltS1abba_boxOk 4 ⟨7307, 7563, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_147 :
    ltS1abba_boxOk 4 ⟨7563, 7819, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_148 :
    ltS1abba_boxOk 4 ⟨7819, 8331, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_149 :
    ltS1abba_boxOk 4 ⟨8331, 8843, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_150 :
    ltS1abba_boxOk 4 ⟨8843, 9355, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_151 :
    ltS1abba_boxOk 4 ⟨18710, 19595, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_152 :
    ltS1abba_boxOk 4 ⟨19595, 20480, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      4 40 1
      1855 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      4 40 1
      5 1 (ltS1abba_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_59 <|
  hr
private theorem ltS1abba_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      4 40 1
      3339 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      4 40 1
      1855 256 (ltS1abba_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_119 <|
  hr
private theorem ltS1abba_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      4 40 1
      3339 256 ltS1abba_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp4_152 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abba_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      4 40 1
      5 1 ltS1abba_sp4_boxes = true :=
  ltS1abba_sp4_ok_s0 <|
  ltS1abba_sp4_ok_s1 <|
  ltS1abba_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
