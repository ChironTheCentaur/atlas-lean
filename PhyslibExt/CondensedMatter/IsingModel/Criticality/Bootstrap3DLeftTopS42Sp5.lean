/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS42Core

/-!
# Single Spin Chunk 5 for `[0.51050, 0.51125] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS42` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS42_sp12_0 :
    ltS42_boxOk 12 ⟨1664, 1665, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_1 :
    ltS42_boxOk 12 ⟨1665, 1666, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_2 :
    ltS42_boxOk 12 ⟨1666, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_3 :
    ltS42_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_4 :
    ltS42_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_5 :
    ltS42_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_6 :
    ltS42_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_7 :
    ltS42_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_8 :
    ltS42_boxOk 12 ⟨1672, 1673, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_9 :
    ltS42_boxOk 12 ⟨1673, 1674, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_10 :
    ltS42_boxOk 12 ⟨1674, 1675, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_11 :
    ltS42_boxOk 12 ⟨1675, 1676, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_12 :
    ltS42_boxOk 12 ⟨1676, 1677, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_13 :
    ltS42_boxOk 12 ⟨1677, 1678, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_14 :
    ltS42_boxOk 12 ⟨1678, 1679, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_15 :
    ltS42_boxOk 12 ⟨1679, 1680, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_16 :
    ltS42_boxOk 12 ⟨1680, 1681, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_17 :
    ltS42_boxOk 12 ⟨1681, 1682, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_18 :
    ltS42_boxOk 12 ⟨1682, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_19 :
    ltS42_boxOk 12 ⟨1683, 1684, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_20 :
    ltS42_boxOk 12 ⟨1684, 1685, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_21 :
    ltS42_boxOk 12 ⟨1685, 1687, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_22 :
    ltS42_boxOk 12 ⟨1687, 1689, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_23 :
    ltS42_boxOk 12 ⟨1689, 1691, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_24 :
    ltS42_boxOk 12 ⟨1691, 1693, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_25 :
    ltS42_boxOk 12 ⟨1693, 1695, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_26 :
    ltS42_boxOk 12 ⟨1695, 1697, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_27 :
    ltS42_boxOk 12 ⟨1697, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_28 :
    ltS42_boxOk 12 ⟨1699, 1701, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_29 :
    ltS42_boxOk 12 ⟨1701, 1703, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_30 :
    ltS42_boxOk 12 ⟨1703, 1705, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_31 :
    ltS42_boxOk 12 ⟨1705, 1707, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_32 :
    ltS42_boxOk 12 ⟨1707, 1709, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_33 :
    ltS42_boxOk 12 ⟨1709, 1711, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_34 :
    ltS42_boxOk 12 ⟨1711, 1713, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_35 :
    ltS42_boxOk 12 ⟨1713, 1715, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_36 :
    ltS42_boxOk 12 ⟨1715, 1717, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_37 :
    ltS42_boxOk 12 ⟨1717, 1719, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_38 :
    ltS42_boxOk 12 ⟨1719, 1721, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_39 :
    ltS42_boxOk 12 ⟨1721, 1723, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_40 :
    ltS42_boxOk 12 ⟨1723, 1725, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_41 :
    ltS42_boxOk 12 ⟨1725, 1727, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_42 :
    ltS42_boxOk 12 ⟨1727, 1729, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_43 :
    ltS42_boxOk 12 ⟨1729, 1733, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_44 :
    ltS42_boxOk 12 ⟨1733, 1737, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_45 :
    ltS42_boxOk 12 ⟨1737, 1741, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_46 :
    ltS42_boxOk 12 ⟨1741, 1745, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_47 :
    ltS42_boxOk 12 ⟨1745, 1749, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_48 :
    ltS42_boxOk 12 ⟨1749, 1753, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_49 :
    ltS42_boxOk 12 ⟨1753, 1757, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_50 :
    ltS42_boxOk 12 ⟨1757, 1761, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_51 :
    ltS42_boxOk 12 ⟨1761, 1765, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_52 :
    ltS42_boxOk 12 ⟨1765, 1769, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_53 :
    ltS42_boxOk 12 ⟨1769, 1773, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_54 :
    ltS42_boxOk 12 ⟨1773, 1777, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_55 :
    ltS42_boxOk 12 ⟨1777, 1781, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_56 :
    ltS42_boxOk 12 ⟨1781, 1785, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_57 :
    ltS42_boxOk 12 ⟨1785, 1789, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_58 :
    ltS42_boxOk 12 ⟨1789, 1793, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_59 :
    ltS42_boxOk 12 ⟨1793, 1801, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_60 :
    ltS42_boxOk 12 ⟨1801, 1809, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_61 :
    ltS42_boxOk 12 ⟨1809, 1817, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_62 :
    ltS42_boxOk 12 ⟨1817, 1825, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_63 :
    ltS42_boxOk 12 ⟨1825, 1833, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_64 :
    ltS42_boxOk 12 ⟨1833, 1841, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_65 :
    ltS42_boxOk 12 ⟨1841, 1849, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_66 :
    ltS42_boxOk 12 ⟨1849, 1857, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_67 :
    ltS42_boxOk 12 ⟨1857, 1865, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_68 :
    ltS42_boxOk 12 ⟨1865, 1873, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_69 :
    ltS42_boxOk 12 ⟨1873, 1881, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_70 :
    ltS42_boxOk 12 ⟨1881, 1889, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_71 :
    ltS42_boxOk 12 ⟨1889, 1897, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_72 :
    ltS42_boxOk 12 ⟨1897, 1905, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_73 :
    ltS42_boxOk 12 ⟨1905, 1913, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_74 :
    ltS42_boxOk 12 ⟨1913, 1929, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_75 :
    ltS42_boxOk 12 ⟨1929, 1945, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_76 :
    ltS42_boxOk 12 ⟨1945, 1961, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_77 :
    ltS42_boxOk 12 ⟨1961, 1977, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_78 :
    ltS42_boxOk 12 ⟨1977, 1993, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_79 :
    ltS42_boxOk 12 ⟨1993, 2009, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_80 :
    ltS42_boxOk 12 ⟨2009, 2025, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_81 :
    ltS42_boxOk 12 ⟨2025, 2041, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_82 :
    ltS42_boxOk 12 ⟨2041, 2057, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_83 :
    ltS42_boxOk 12 ⟨2057, 2073, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_84 :
    ltS42_boxOk 12 ⟨2073, 2089, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_85 :
    ltS42_boxOk 12 ⟨2089, 2105, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_86 :
    ltS42_boxOk 12 ⟨2105, 2121, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_87 :
    ltS42_boxOk 12 ⟨2121, 2137, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_88 :
    ltS42_boxOk 12 ⟨2137, 2153, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_89 :
    ltS42_boxOk 12 ⟨2153, 2185, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_90 :
    ltS42_boxOk 12 ⟨2185, 2217, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_91 :
    ltS42_boxOk 12 ⟨2217, 2249, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_92 :
    ltS42_boxOk 12 ⟨2249, 2281, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_93 :
    ltS42_boxOk 12 ⟨2281, 2313, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_94 :
    ltS42_boxOk 12 ⟨2313, 2345, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_95 :
    ltS42_boxOk 12 ⟨2345, 2377, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_96 :
    ltS42_boxOk 12 ⟨2377, 2409, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_97 :
    ltS42_boxOk 12 ⟨2409, 2441, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_98 :
    ltS42_boxOk 12 ⟨2441, 2473, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_99 :
    ltS42_boxOk 12 ⟨2473, 2505, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_100 :
    ltS42_boxOk 12 ⟨2505, 2537, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_101 :
    ltS42_boxOk 12 ⟨2537, 2569, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_102 :
    ltS42_boxOk 12 ⟨2569, 2633, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_103 :
    ltS42_boxOk 12 ⟨2633, 2697, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_104 :
    ltS42_boxOk 12 ⟨2697, 2761, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_105 :
    ltS42_boxOk 12 ⟨2761, 2825, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_106 :
    ltS42_boxOk 12 ⟨2825, 2889, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_107 :
    ltS42_boxOk 12 ⟨2889, 2953, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_108 :
    ltS42_boxOk 12 ⟨2953, 3017, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_109 :
    ltS42_boxOk 12 ⟨3017, 3081, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_110 :
    ltS42_boxOk 12 ⟨3081, 3145, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_111 :
    ltS42_boxOk 12 ⟨3145, 3209, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_112 :
    ltS42_boxOk 12 ⟨3209, 3273, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_113 :
    ltS42_boxOk 12 ⟨3273, 3337, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_114 :
    ltS42_boxOk 12 ⟨3337, 3465, 128, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_115 :
    ltS42_boxOk 12 ⟨3465, 3593, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_116 :
    ltS42_boxOk 12 ⟨3593, 3721, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_117 :
    ltS42_boxOk 12 ⟨3721, 3849, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_118 :
    ltS42_boxOk 12 ⟨3849, 3977, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_119 :
    ltS42_boxOk 12 ⟨3977, 4105, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_120 :
    ltS42_boxOk 12 ⟨4105, 4233, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_121 :
    ltS42_boxOk 12 ⟨4233, 4361, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_122 :
    ltS42_boxOk 12 ⟨4361, 4489, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_123 :
    ltS42_boxOk 12 ⟨4489, 4617, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_124 :
    ltS42_boxOk 12 ⟨4617, 4745, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_125 :
    ltS42_boxOk 12 ⟨4745, 5001, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_126 :
    ltS42_boxOk 12 ⟨5001, 5257, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_127 :
    ltS42_boxOk 12 ⟨5257, 5513, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_128 :
    ltS42_boxOk 12 ⟨5513, 5769, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_129 :
    ltS42_boxOk 12 ⟨5769, 6025, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_130 :
    ltS42_boxOk 12 ⟨6025, 6281, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_131 :
    ltS42_boxOk 12 ⟨6281, 6537, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_132 :
    ltS42_boxOk 12 ⟨6537, 6793, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_133 :
    ltS42_boxOk 12 ⟨6793, 7049, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_134 :
    ltS42_boxOk 12 ⟨7049, 7305, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_135 :
    ltS42_boxOk 12 ⟨7305, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      12 60 1
      1801 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      12 60 1
      13 1 (ltS42_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_59 <|
  hr
private theorem ltS42_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      12 60 1
      4105 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      12 60 1
      1801 128 (ltS42_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_119 <|
  hr
private theorem ltS42_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      12 60 1
      4105 128 ltS42_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp12_135 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS42_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      12 60 1
      13 1 ltS42_sp12_boxes = true :=
  ltS42_sp12_ok_s0 <|
  ltS42_sp12_ok_s1 <|
  ltS42_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
