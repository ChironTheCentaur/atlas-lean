/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baCore

/-!
# Single-Correlator Spinning Continuum Chunk 5 for `[0.51805, 0.518225] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `top_1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1ba_sp12_0 :
    top_1ba_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_1 :
    top_1ba_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_2 :
    top_1ba_boxOk 12 ⟨1666, 1667, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_3 :
    top_1ba_boxOk 12 ⟨1667, 1668, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_4 :
    top_1ba_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_5 :
    top_1ba_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_6 :
    top_1ba_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_7 :
    top_1ba_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_8 :
    top_1ba_boxOk 12 ⟨1672, 1673, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_9 :
    top_1ba_boxOk 12 ⟨1673, 1675, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_10 :
    top_1ba_boxOk 12 ⟨1675, 1677, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_11 :
    top_1ba_boxOk 12 ⟨1677, 1679, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_12 :
    top_1ba_boxOk 12 ⟨1679, 1681, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_13 :
    top_1ba_boxOk 12 ⟨1681, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_14 :
    top_1ba_boxOk 12 ⟨1683, 1685, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_15 :
    top_1ba_boxOk 12 ⟨1685, 1687, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_16 :
    top_1ba_boxOk 12 ⟨1687, 1689, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_17 :
    top_1ba_boxOk 12 ⟨1689, 1691, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_18 :
    top_1ba_boxOk 12 ⟨1691, 1693, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_19 :
    top_1ba_boxOk 12 ⟨1693, 1695, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_20 :
    top_1ba_boxOk 12 ⟨1695, 1697, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_21 :
    top_1ba_boxOk 12 ⟨1697, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_22 :
    top_1ba_boxOk 12 ⟨1699, 1701, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_23 :
    top_1ba_boxOk 12 ⟨1701, 1703, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_24 :
    top_1ba_boxOk 12 ⟨1703, 1705, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_25 :
    top_1ba_boxOk 12 ⟨1705, 1707, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_26 :
    top_1ba_boxOk 12 ⟨1707, 1709, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_27 :
    top_1ba_boxOk 12 ⟨1709, 1711, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_28 :
    top_1ba_boxOk 12 ⟨1711, 1713, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_29 :
    top_1ba_boxOk 12 ⟨1713, 1715, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_30 :
    top_1ba_boxOk 12 ⟨1715, 1719, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_31 :
    top_1ba_boxOk 12 ⟨1719, 1723, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_32 :
    top_1ba_boxOk 12 ⟨1723, 1727, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_33 :
    top_1ba_boxOk 12 ⟨1727, 1731, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_34 :
    top_1ba_boxOk 12 ⟨1731, 1735, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_35 :
    top_1ba_boxOk 12 ⟨1735, 1739, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_36 :
    top_1ba_boxOk 12 ⟨1739, 1743, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_37 :
    top_1ba_boxOk 12 ⟨1743, 1747, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_38 :
    top_1ba_boxOk 12 ⟨1747, 1751, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_39 :
    top_1ba_boxOk 12 ⟨1751, 1755, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_40 :
    top_1ba_boxOk 12 ⟨1755, 1759, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_41 :
    top_1ba_boxOk 12 ⟨1759, 1763, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_42 :
    top_1ba_boxOk 12 ⟨1763, 1767, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_43 :
    top_1ba_boxOk 12 ⟨1767, 1771, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_44 :
    top_1ba_boxOk 12 ⟨1771, 1775, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_45 :
    top_1ba_boxOk 12 ⟨1775, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_46 :
    top_1ba_boxOk 12 ⟨1779, 1783, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_47 :
    top_1ba_boxOk 12 ⟨1783, 1787, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_48 :
    top_1ba_boxOk 12 ⟨1787, 1791, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_49 :
    top_1ba_boxOk 12 ⟨1791, 1795, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_50 :
    top_1ba_boxOk 12 ⟨1795, 1799, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_51 :
    top_1ba_boxOk 12 ⟨1799, 1803, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_52 :
    top_1ba_boxOk 12 ⟨1803, 1807, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_53 :
    top_1ba_boxOk 12 ⟨1807, 1811, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_54 :
    top_1ba_boxOk 12 ⟨1811, 1815, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_55 :
    top_1ba_boxOk 12 ⟨1815, 1819, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_56 :
    top_1ba_boxOk 12 ⟨1819, 1823, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_57 :
    top_1ba_boxOk 12 ⟨1823, 1827, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_58 :
    top_1ba_boxOk 12 ⟨1827, 1831, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_59 :
    top_1ba_boxOk 12 ⟨1831, 1839, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_60 :
    top_1ba_boxOk 12 ⟨1839, 1847, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_61 :
    top_1ba_boxOk 12 ⟨1847, 1855, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_62 :
    top_1ba_boxOk 12 ⟨1855, 1863, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_63 :
    top_1ba_boxOk 12 ⟨1863, 1871, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_64 :
    top_1ba_boxOk 12 ⟨1871, 1879, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_65 :
    top_1ba_boxOk 12 ⟨1879, 1887, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_66 :
    top_1ba_boxOk 12 ⟨1887, 1895, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_67 :
    top_1ba_boxOk 12 ⟨1895, 1903, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_68 :
    top_1ba_boxOk 12 ⟨1903, 1911, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_69 :
    top_1ba_boxOk 12 ⟨1911, 1919, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_70 :
    top_1ba_boxOk 12 ⟨1919, 1927, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_71 :
    top_1ba_boxOk 12 ⟨1927, 1935, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_72 :
    top_1ba_boxOk 12 ⟨1935, 1943, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_73 :
    top_1ba_boxOk 12 ⟨1943, 1951, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_74 :
    top_1ba_boxOk 12 ⟨1951, 1959, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_75 :
    top_1ba_boxOk 12 ⟨1959, 1967, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_76 :
    top_1ba_boxOk 12 ⟨1967, 1975, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_77 :
    top_1ba_boxOk 12 ⟨1975, 1983, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_78 :
    top_1ba_boxOk 12 ⟨1983, 1999, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_79 :
    top_1ba_boxOk 12 ⟨1999, 2015, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_80 :
    top_1ba_boxOk 12 ⟨2015, 2031, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_81 :
    top_1ba_boxOk 12 ⟨2031, 2047, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_82 :
    top_1ba_boxOk 12 ⟨2047, 2063, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_83 :
    top_1ba_boxOk 12 ⟨2063, 2079, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_84 :
    top_1ba_boxOk 12 ⟨2079, 2095, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_85 :
    top_1ba_boxOk 12 ⟨2095, 2111, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_86 :
    top_1ba_boxOk 12 ⟨2111, 2127, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_87 :
    top_1ba_boxOk 12 ⟨2127, 2143, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_88 :
    top_1ba_boxOk 12 ⟨2143, 2159, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_89 :
    top_1ba_boxOk 12 ⟨2159, 2175, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_90 :
    top_1ba_boxOk 12 ⟨2175, 2191, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_91 :
    top_1ba_boxOk 12 ⟨2191, 2207, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_92 :
    top_1ba_boxOk 12 ⟨2207, 2239, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_93 :
    top_1ba_boxOk 12 ⟨2239, 2271, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_94 :
    top_1ba_boxOk 12 ⟨2271, 2303, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_95 :
    top_1ba_boxOk 12 ⟨2303, 2335, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_96 :
    top_1ba_boxOk 12 ⟨2335, 2367, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_97 :
    top_1ba_boxOk 12 ⟨2367, 2399, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_98 :
    top_1ba_boxOk 12 ⟨2399, 2431, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_99 :
    top_1ba_boxOk 12 ⟨2431, 2463, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_100 :
    top_1ba_boxOk 12 ⟨2463, 2495, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_101 :
    top_1ba_boxOk 12 ⟨2495, 2527, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_102 :
    top_1ba_boxOk 12 ⟨2527, 2559, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_103 :
    top_1ba_boxOk 12 ⟨2559, 2591, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_104 :
    top_1ba_boxOk 12 ⟨2591, 2623, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_105 :
    top_1ba_boxOk 12 ⟨2623, 2687, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_106 :
    top_1ba_boxOk 12 ⟨2687, 2751, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_107 :
    top_1ba_boxOk 12 ⟨2751, 2815, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_108 :
    top_1ba_boxOk 12 ⟨2815, 2879, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_109 :
    top_1ba_boxOk 12 ⟨2879, 2943, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_110 :
    top_1ba_boxOk 12 ⟨2943, 3007, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_111 :
    top_1ba_boxOk 12 ⟨3007, 3071, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_112 :
    top_1ba_boxOk 12 ⟨3071, 3135, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_113 :
    top_1ba_boxOk 12 ⟨3135, 3199, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_114 :
    top_1ba_boxOk 12 ⟨3199, 3263, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_115 :
    top_1ba_boxOk 12 ⟨3263, 3327, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_116 :
    top_1ba_boxOk 12 ⟨3327, 3391, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_117 :
    top_1ba_boxOk 12 ⟨3391, 3519, 128, 17, 5, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_118 :
    top_1ba_boxOk 12 ⟨3519, 3647, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_119 :
    top_1ba_boxOk 12 ⟨3647, 3775, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_120 :
    top_1ba_boxOk 12 ⟨3775, 3903, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_121 :
    top_1ba_boxOk 12 ⟨3903, 4031, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_122 :
    top_1ba_boxOk 12 ⟨4031, 4159, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_123 :
    top_1ba_boxOk 12 ⟨4159, 4287, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_124 :
    top_1ba_boxOk 12 ⟨4287, 4415, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_125 :
    top_1ba_boxOk 12 ⟨4415, 4543, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_126 :
    top_1ba_boxOk 12 ⟨4543, 4671, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_127 :
    top_1ba_boxOk 12 ⟨4671, 4799, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_128 :
    top_1ba_boxOk 12 ⟨4799, 4927, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_129 :
    top_1ba_boxOk 12 ⟨4927, 5183, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_130 :
    top_1ba_boxOk 12 ⟨5183, 5439, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_131 :
    top_1ba_boxOk 12 ⟨5439, 5695, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_132 :
    top_1ba_boxOk 12 ⟨5695, 5951, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_133 :
    top_1ba_boxOk 12 ⟨5951, 6207, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_134 :
    top_1ba_boxOk 12 ⟨6207, 6463, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_135 :
    top_1ba_boxOk 12 ⟨6463, 6719, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_136 :
    top_1ba_boxOk 12 ⟨6719, 6975, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_137 :
    top_1ba_boxOk 12 ⟨6975, 7231, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_138 :
    top_1ba_boxOk 12 ⟨7231, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      12 60 1
      1839 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      12 60 1
      13 1 (top_1ba_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_59 <|
  hr
private theorem top_1ba_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      12 60 1
      3775 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      12 60 1
      1839 128 (top_1ba_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_119 <|
  hr
private theorem top_1ba_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      12 60 1
      3775 128 top_1ba_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp12_138 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1ba_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      12 60 1
      13 1 top_1ba_sp12_boxes = true :=
  top_1ba_sp12_ok_s0 <|
  top_1ba_sp12_ok_s1 <|
  top_1ba_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
