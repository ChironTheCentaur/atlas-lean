/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS61Core

/-!
# Single Spin Chunk 5 for `[0.51530, 0.51560] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS61` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS61_sp12_0 :
    ltS61_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_1 :
    ltS61_boxOk 12 ⟨1665, 1666, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_2 :
    ltS61_boxOk 12 ⟨1666, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_3 :
    ltS61_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_4 :
    ltS61_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_5 :
    ltS61_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_6 :
    ltS61_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_7 :
    ltS61_boxOk 12 ⟨1671, 1673, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_8 :
    ltS61_boxOk 12 ⟨1673, 1675, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_9 :
    ltS61_boxOk 12 ⟨1675, 1677, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_10 :
    ltS61_boxOk 12 ⟨1677, 1679, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_11 :
    ltS61_boxOk 12 ⟨1679, 1681, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_12 :
    ltS61_boxOk 12 ⟨1681, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_13 :
    ltS61_boxOk 12 ⟨1683, 1685, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_14 :
    ltS61_boxOk 12 ⟨1685, 1687, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_15 :
    ltS61_boxOk 12 ⟨1687, 1689, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_16 :
    ltS61_boxOk 12 ⟨1689, 1691, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_17 :
    ltS61_boxOk 12 ⟨1691, 1693, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_18 :
    ltS61_boxOk 12 ⟨1693, 1695, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_19 :
    ltS61_boxOk 12 ⟨1695, 1697, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_20 :
    ltS61_boxOk 12 ⟨1697, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_21 :
    ltS61_boxOk 12 ⟨1699, 1701, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_22 :
    ltS61_boxOk 12 ⟨1701, 1703, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_23 :
    ltS61_boxOk 12 ⟨1703, 1705, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_24 :
    ltS61_boxOk 12 ⟨1705, 1707, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_25 :
    ltS61_boxOk 12 ⟨1707, 1709, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_26 :
    ltS61_boxOk 12 ⟨1709, 1711, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_27 :
    ltS61_boxOk 12 ⟨1711, 1715, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_28 :
    ltS61_boxOk 12 ⟨1715, 1719, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_29 :
    ltS61_boxOk 12 ⟨1719, 1723, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_30 :
    ltS61_boxOk 12 ⟨1723, 1727, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_31 :
    ltS61_boxOk 12 ⟨1727, 1731, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_32 :
    ltS61_boxOk 12 ⟨1731, 1735, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_33 :
    ltS61_boxOk 12 ⟨1735, 1739, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_34 :
    ltS61_boxOk 12 ⟨1739, 1743, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_35 :
    ltS61_boxOk 12 ⟨1743, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_36 :
    ltS61_boxOk 12 ⟨1747, 1751, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_37 :
    ltS61_boxOk 12 ⟨1751, 1755, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_38 :
    ltS61_boxOk 12 ⟨1755, 1759, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_39 :
    ltS61_boxOk 12 ⟨1759, 1763, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_40 :
    ltS61_boxOk 12 ⟨1763, 1767, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_41 :
    ltS61_boxOk 12 ⟨1767, 1771, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_42 :
    ltS61_boxOk 12 ⟨1771, 1775, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_43 :
    ltS61_boxOk 12 ⟨1775, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_44 :
    ltS61_boxOk 12 ⟨1779, 1783, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_45 :
    ltS61_boxOk 12 ⟨1783, 1787, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_46 :
    ltS61_boxOk 12 ⟨1787, 1791, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_47 :
    ltS61_boxOk 12 ⟨1791, 1795, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_48 :
    ltS61_boxOk 12 ⟨1795, 1799, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_49 :
    ltS61_boxOk 12 ⟨1799, 1803, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_50 :
    ltS61_boxOk 12 ⟨1803, 1807, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_51 :
    ltS61_boxOk 12 ⟨1807, 1811, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_52 :
    ltS61_boxOk 12 ⟨1811, 1815, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_53 :
    ltS61_boxOk 12 ⟨1815, 1823, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_54 :
    ltS61_boxOk 12 ⟨1823, 1831, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_55 :
    ltS61_boxOk 12 ⟨1831, 1839, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_56 :
    ltS61_boxOk 12 ⟨1839, 1847, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_57 :
    ltS61_boxOk 12 ⟨1847, 1855, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_58 :
    ltS61_boxOk 12 ⟨1855, 1863, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_59 :
    ltS61_boxOk 12 ⟨1863, 1871, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_60 :
    ltS61_boxOk 12 ⟨1871, 1879, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_61 :
    ltS61_boxOk 12 ⟨1879, 1887, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_62 :
    ltS61_boxOk 12 ⟨1887, 1895, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_63 :
    ltS61_boxOk 12 ⟨1895, 1903, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_64 :
    ltS61_boxOk 12 ⟨1903, 1911, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_65 :
    ltS61_boxOk 12 ⟨1911, 1919, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_66 :
    ltS61_boxOk 12 ⟨1919, 1927, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_67 :
    ltS61_boxOk 12 ⟨1927, 1935, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_68 :
    ltS61_boxOk 12 ⟨1935, 1943, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_69 :
    ltS61_boxOk 12 ⟨1943, 1951, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_70 :
    ltS61_boxOk 12 ⟨1951, 1959, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_71 :
    ltS61_boxOk 12 ⟨1959, 1967, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_72 :
    ltS61_boxOk 12 ⟨1967, 1975, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_73 :
    ltS61_boxOk 12 ⟨1975, 1991, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_74 :
    ltS61_boxOk 12 ⟨1991, 2007, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_75 :
    ltS61_boxOk 12 ⟨2007, 2023, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_76 :
    ltS61_boxOk 12 ⟨2023, 2039, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_77 :
    ltS61_boxOk 12 ⟨2039, 2055, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_78 :
    ltS61_boxOk 12 ⟨2055, 2071, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_79 :
    ltS61_boxOk 12 ⟨2071, 2087, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_80 :
    ltS61_boxOk 12 ⟨2087, 2103, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_81 :
    ltS61_boxOk 12 ⟨2103, 2119, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_82 :
    ltS61_boxOk 12 ⟨2119, 2135, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_83 :
    ltS61_boxOk 12 ⟨2135, 2151, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_84 :
    ltS61_boxOk 12 ⟨2151, 2167, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_85 :
    ltS61_boxOk 12 ⟨2167, 2183, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_86 :
    ltS61_boxOk 12 ⟨2183, 2199, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_87 :
    ltS61_boxOk 12 ⟨2199, 2215, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_88 :
    ltS61_boxOk 12 ⟨2215, 2231, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_89 :
    ltS61_boxOk 12 ⟨2231, 2263, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_90 :
    ltS61_boxOk 12 ⟨2263, 2295, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_91 :
    ltS61_boxOk 12 ⟨2295, 2327, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_92 :
    ltS61_boxOk 12 ⟨2327, 2359, 128, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_93 :
    ltS61_boxOk 12 ⟨2359, 2391, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_94 :
    ltS61_boxOk 12 ⟨2391, 2423, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_95 :
    ltS61_boxOk 12 ⟨2423, 2455, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_96 :
    ltS61_boxOk 12 ⟨2455, 2487, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_97 :
    ltS61_boxOk 12 ⟨2487, 2519, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_98 :
    ltS61_boxOk 12 ⟨2519, 2551, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_99 :
    ltS61_boxOk 12 ⟨2551, 2583, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_100 :
    ltS61_boxOk 12 ⟨2583, 2615, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_101 :
    ltS61_boxOk 12 ⟨2615, 2647, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_102 :
    ltS61_boxOk 12 ⟨2647, 2679, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_103 :
    ltS61_boxOk 12 ⟨2679, 2743, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_104 :
    ltS61_boxOk 12 ⟨2743, 2807, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_105 :
    ltS61_boxOk 12 ⟨2807, 2871, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_106 :
    ltS61_boxOk 12 ⟨2871, 2935, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_107 :
    ltS61_boxOk 12 ⟨2935, 2999, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_108 :
    ltS61_boxOk 12 ⟨2999, 3063, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_109 :
    ltS61_boxOk 12 ⟨3063, 3127, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_110 :
    ltS61_boxOk 12 ⟨3127, 3191, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_111 :
    ltS61_boxOk 12 ⟨3191, 3255, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_112 :
    ltS61_boxOk 12 ⟨3255, 3319, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_113 :
    ltS61_boxOk 12 ⟨3319, 3383, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_114 :
    ltS61_boxOk 12 ⟨3383, 3447, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_115 :
    ltS61_boxOk 12 ⟨3447, 3511, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_116 :
    ltS61_boxOk 12 ⟨3511, 3575, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_117 :
    ltS61_boxOk 12 ⟨3575, 3703, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_118 :
    ltS61_boxOk 12 ⟨3703, 3831, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_119 :
    ltS61_boxOk 12 ⟨3831, 3959, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_120 :
    ltS61_boxOk 12 ⟨3959, 4087, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_121 :
    ltS61_boxOk 12 ⟨4087, 4215, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_122 :
    ltS61_boxOk 12 ⟨4215, 4343, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_123 :
    ltS61_boxOk 12 ⟨4343, 4471, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_124 :
    ltS61_boxOk 12 ⟨4471, 4599, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_125 :
    ltS61_boxOk 12 ⟨4599, 4727, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_126 :
    ltS61_boxOk 12 ⟨4727, 4855, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_127 :
    ltS61_boxOk 12 ⟨4855, 4983, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_128 :
    ltS61_boxOk 12 ⟨4983, 5111, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_129 :
    ltS61_boxOk 12 ⟨5111, 5239, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_130 :
    ltS61_boxOk 12 ⟨5239, 5495, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_131 :
    ltS61_boxOk 12 ⟨5495, 5751, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_132 :
    ltS61_boxOk 12 ⟨5751, 6007, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_133 :
    ltS61_boxOk 12 ⟨6007, 6263, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_134 :
    ltS61_boxOk 12 ⟨6263, 6519, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_135 :
    ltS61_boxOk 12 ⟨6519, 6775, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_136 :
    ltS61_boxOk 12 ⟨6775, 7031, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_137 :
    ltS61_boxOk 12 ⟨7031, 7287, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_138 :
    ltS61_boxOk 12 ⟨7287, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp12_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      12 60 1
      1871 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      12 60 1
      13 1 (ltS61_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_59 <|
  hr
private theorem ltS61_sp12_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      12 60 1
      3959 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      12 60 1
      1871 128 (ltS61_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_119 <|
  hr
private theorem ltS61_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      12 60 1
      3959 128 ltS61_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp12_138 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS61_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      12 60 1
      13 1 ltS61_sp12_boxes = true :=
  ltS61_sp12_ok_s0 <|
  ltS61_sp12_ok_s1 <|
  ltS61_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
