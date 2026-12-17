/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0Core

/-!
# Single-Correlator Spinning Continuum Chunk 5 for `[0.5170, 0.5177] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `top_0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0_sp12_0 :
    top_0_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_1 :
    top_0_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_2 :
    top_0_boxOk 12 ⟨1666, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_3 :
    top_0_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_4 :
    top_0_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_5 :
    top_0_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_6 :
    top_0_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_7 :
    top_0_boxOk 12 ⟨1671, 1673, 128, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_8 :
    top_0_boxOk 12 ⟨1673, 1675, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_9 :
    top_0_boxOk 12 ⟨1675, 1677, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_10 :
    top_0_boxOk 12 ⟨1677, 1679, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_11 :
    top_0_boxOk 12 ⟨1679, 1681, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_12 :
    top_0_boxOk 12 ⟨1681, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_13 :
    top_0_boxOk 12 ⟨1683, 1685, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_14 :
    top_0_boxOk 12 ⟨1685, 1687, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_15 :
    top_0_boxOk 12 ⟨1687, 1689, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_16 :
    top_0_boxOk 12 ⟨1689, 1691, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_17 :
    top_0_boxOk 12 ⟨1691, 1693, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_18 :
    top_0_boxOk 12 ⟨1693, 1695, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_19 :
    top_0_boxOk 12 ⟨1695, 1697, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_20 :
    top_0_boxOk 12 ⟨1697, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_21 :
    top_0_boxOk 12 ⟨1699, 1701, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_22 :
    top_0_boxOk 12 ⟨1701, 1703, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_23 :
    top_0_boxOk 12 ⟨1703, 1705, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_24 :
    top_0_boxOk 12 ⟨1705, 1707, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_25 :
    top_0_boxOk 12 ⟨1707, 1709, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_26 :
    top_0_boxOk 12 ⟨1709, 1711, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_27 :
    top_0_boxOk 12 ⟨1711, 1713, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_28 :
    top_0_boxOk 12 ⟨1713, 1717, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_29 :
    top_0_boxOk 12 ⟨1717, 1721, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_30 :
    top_0_boxOk 12 ⟨1721, 1725, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_31 :
    top_0_boxOk 12 ⟨1725, 1729, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_32 :
    top_0_boxOk 12 ⟨1729, 1733, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_33 :
    top_0_boxOk 12 ⟨1733, 1737, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_34 :
    top_0_boxOk 12 ⟨1737, 1741, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_35 :
    top_0_boxOk 12 ⟨1741, 1745, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_36 :
    top_0_boxOk 12 ⟨1745, 1749, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_37 :
    top_0_boxOk 12 ⟨1749, 1753, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_38 :
    top_0_boxOk 12 ⟨1753, 1757, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_39 :
    top_0_boxOk 12 ⟨1757, 1761, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_40 :
    top_0_boxOk 12 ⟨1761, 1765, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_41 :
    top_0_boxOk 12 ⟨1765, 1769, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_42 :
    top_0_boxOk 12 ⟨1769, 1773, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_43 :
    top_0_boxOk 12 ⟨1773, 1777, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_44 :
    top_0_boxOk 12 ⟨1777, 1781, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_45 :
    top_0_boxOk 12 ⟨1781, 1785, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_46 :
    top_0_boxOk 12 ⟨1785, 1789, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_47 :
    top_0_boxOk 12 ⟨1789, 1793, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_48 :
    top_0_boxOk 12 ⟨1793, 1797, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_49 :
    top_0_boxOk 12 ⟨1797, 1801, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_50 :
    top_0_boxOk 12 ⟨1801, 1805, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_51 :
    top_0_boxOk 12 ⟨1805, 1809, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_52 :
    top_0_boxOk 12 ⟨1809, 1813, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_53 :
    top_0_boxOk 12 ⟨1813, 1817, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_54 :
    top_0_boxOk 12 ⟨1817, 1821, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_55 :
    top_0_boxOk 12 ⟨1821, 1825, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_56 :
    top_0_boxOk 12 ⟨1825, 1829, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_57 :
    top_0_boxOk 12 ⟨1829, 1837, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_58 :
    top_0_boxOk 12 ⟨1837, 1845, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_59 :
    top_0_boxOk 12 ⟨1845, 1853, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_60 :
    top_0_boxOk 12 ⟨1853, 1861, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_61 :
    top_0_boxOk 12 ⟨1861, 1869, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_62 :
    top_0_boxOk 12 ⟨1869, 1877, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_63 :
    top_0_boxOk 12 ⟨1877, 1885, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_64 :
    top_0_boxOk 12 ⟨1885, 1893, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_65 :
    top_0_boxOk 12 ⟨1893, 1901, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_66 :
    top_0_boxOk 12 ⟨1901, 1909, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_67 :
    top_0_boxOk 12 ⟨1909, 1917, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_68 :
    top_0_boxOk 12 ⟨1917, 1925, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_69 :
    top_0_boxOk 12 ⟨1925, 1933, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_70 :
    top_0_boxOk 12 ⟨1933, 1941, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_71 :
    top_0_boxOk 12 ⟨1941, 1949, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_72 :
    top_0_boxOk 12 ⟨1949, 1957, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_73 :
    top_0_boxOk 12 ⟨1957, 1965, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_74 :
    top_0_boxOk 12 ⟨1965, 1973, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_75 :
    top_0_boxOk 12 ⟨1973, 1981, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_76 :
    top_0_boxOk 12 ⟨1981, 1997, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_77 :
    top_0_boxOk 12 ⟨1997, 2013, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_78 :
    top_0_boxOk 12 ⟨2013, 2029, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_79 :
    top_0_boxOk 12 ⟨2029, 2045, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_80 :
    top_0_boxOk 12 ⟨2045, 2061, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_81 :
    top_0_boxOk 12 ⟨2061, 2077, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_82 :
    top_0_boxOk 12 ⟨2077, 2093, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_83 :
    top_0_boxOk 12 ⟨2093, 2109, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_84 :
    top_0_boxOk 12 ⟨2109, 2125, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_85 :
    top_0_boxOk 12 ⟨2125, 2141, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_86 :
    top_0_boxOk 12 ⟨2141, 2157, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_87 :
    top_0_boxOk 12 ⟨2157, 2173, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_88 :
    top_0_boxOk 12 ⟨2173, 2189, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_89 :
    top_0_boxOk 12 ⟨2189, 2205, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_90 :
    top_0_boxOk 12 ⟨2205, 2237, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_91 :
    top_0_boxOk 12 ⟨2237, 2269, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_92 :
    top_0_boxOk 12 ⟨2269, 2301, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_93 :
    top_0_boxOk 12 ⟨2301, 2333, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_94 :
    top_0_boxOk 12 ⟨2333, 2365, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_95 :
    top_0_boxOk 12 ⟨2365, 2397, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_96 :
    top_0_boxOk 12 ⟨2397, 2429, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_97 :
    top_0_boxOk 12 ⟨2429, 2461, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_98 :
    top_0_boxOk 12 ⟨2461, 2493, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_99 :
    top_0_boxOk 12 ⟨2493, 2525, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_100 :
    top_0_boxOk 12 ⟨2525, 2557, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_101 :
    top_0_boxOk 12 ⟨2557, 2589, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_102 :
    top_0_boxOk 12 ⟨2589, 2621, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_103 :
    top_0_boxOk 12 ⟨2621, 2685, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_104 :
    top_0_boxOk 12 ⟨2685, 2749, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_105 :
    top_0_boxOk 12 ⟨2749, 2813, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_106 :
    top_0_boxOk 12 ⟨2813, 2877, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_107 :
    top_0_boxOk 12 ⟨2877, 2941, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_108 :
    top_0_boxOk 12 ⟨2941, 3005, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_109 :
    top_0_boxOk 12 ⟨3005, 3069, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_110 :
    top_0_boxOk 12 ⟨3069, 3133, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_111 :
    top_0_boxOk 12 ⟨3133, 3197, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_112 :
    top_0_boxOk 12 ⟨3197, 3261, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_113 :
    top_0_boxOk 12 ⟨3261, 3325, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_114 :
    top_0_boxOk 12 ⟨3325, 3389, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_115 :
    top_0_boxOk 12 ⟨3389, 3517, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp12_116 :
    top_0_boxOk 12 ⟨3517, 3645, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_117 :
    top_0_boxOk 12 ⟨3645, 3773, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_118 :
    top_0_boxOk 12 ⟨3773, 3901, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_119 :
    top_0_boxOk 12 ⟨3901, 4029, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_120 :
    top_0_boxOk 12 ⟨4029, 4157, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_121 :
    top_0_boxOk 12 ⟨4157, 4285, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_122 :
    top_0_boxOk 12 ⟨4285, 4413, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_123 :
    top_0_boxOk 12 ⟨4413, 4541, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_124 :
    top_0_boxOk 12 ⟨4541, 4669, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_125 :
    top_0_boxOk 12 ⟨4669, 4797, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_126 :
    top_0_boxOk 12 ⟨4797, 4925, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_127 :
    top_0_boxOk 12 ⟨4925, 5181, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_128 :
    top_0_boxOk 12 ⟨5181, 5437, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_129 :
    top_0_boxOk 12 ⟨5437, 5693, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_130 :
    top_0_boxOk 12 ⟨5693, 5949, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_131 :
    top_0_boxOk 12 ⟨5949, 6205, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_132 :
    top_0_boxOk 12 ⟨6205, 6461, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_133 :
    top_0_boxOk 12 ⟨6461, 6717, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_134 :
    top_0_boxOk 12 ⟨6717, 6973, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_135 :
    top_0_boxOk 12 ⟨6973, 7229, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_136 :
    top_0_boxOk 12 ⟨7229, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      12 60 1
      1853 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      12 60 1
      13 1 (top_0_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_59 <|
  hr
private theorem top_0_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      12 60 1
      4029 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      12 60 1
      1853 128 (top_0_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_119 <|
  hr
private theorem top_0_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      12 60 1
      4029 128 top_0_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp12_136 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      12 60 1
      13 1 top_0_sp12_boxes = true :=
  top_0_sp12_ok_s0 <|
  top_0_sp12_ok_s1 <|
  top_0_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
