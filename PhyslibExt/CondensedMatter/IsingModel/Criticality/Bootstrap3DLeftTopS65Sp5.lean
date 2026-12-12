/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 5 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp12_0 :
    ltS65_boxOk 12 ⟨3328, 3329, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_1 :
    ltS65_boxOk 12 ⟨3329, 3330, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_2 :
    ltS65_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_3 :
    ltS65_boxOk 12 ⟨1666, 1667, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_4 :
    ltS65_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_5 :
    ltS65_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_6 :
    ltS65_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_7 :
    ltS65_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_8 :
    ltS65_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_9 :
    ltS65_boxOk 12 ⟨1672, 1673, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_10 :
    ltS65_boxOk 12 ⟨1673, 1675, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_11 :
    ltS65_boxOk 12 ⟨1675, 1677, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_12 :
    ltS65_boxOk 12 ⟨1677, 1679, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_13 :
    ltS65_boxOk 12 ⟨1679, 1681, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_14 :
    ltS65_boxOk 12 ⟨1681, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_15 :
    ltS65_boxOk 12 ⟨1683, 1685, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_16 :
    ltS65_boxOk 12 ⟨1685, 1687, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_17 :
    ltS65_boxOk 12 ⟨1687, 1689, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_18 :
    ltS65_boxOk 12 ⟨1689, 1691, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_19 :
    ltS65_boxOk 12 ⟨1691, 1693, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_20 :
    ltS65_boxOk 12 ⟨1693, 1695, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_21 :
    ltS65_boxOk 12 ⟨1695, 1697, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_22 :
    ltS65_boxOk 12 ⟨1697, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_23 :
    ltS65_boxOk 12 ⟨1699, 1701, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_24 :
    ltS65_boxOk 12 ⟨1701, 1703, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_25 :
    ltS65_boxOk 12 ⟨1703, 1705, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_26 :
    ltS65_boxOk 12 ⟨1705, 1707, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_27 :
    ltS65_boxOk 12 ⟨1707, 1709, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_28 :
    ltS65_boxOk 12 ⟨1709, 1711, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_29 :
    ltS65_boxOk 12 ⟨1711, 1713, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_30 :
    ltS65_boxOk 12 ⟨1713, 1717, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_31 :
    ltS65_boxOk 12 ⟨1717, 1721, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_32 :
    ltS65_boxOk 12 ⟨1721, 1725, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_33 :
    ltS65_boxOk 12 ⟨1725, 1729, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_34 :
    ltS65_boxOk 12 ⟨1729, 1733, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_35 :
    ltS65_boxOk 12 ⟨1733, 1737, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_36 :
    ltS65_boxOk 12 ⟨1737, 1741, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_37 :
    ltS65_boxOk 12 ⟨1741, 1745, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_38 :
    ltS65_boxOk 12 ⟨1745, 1749, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_39 :
    ltS65_boxOk 12 ⟨1749, 1753, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_40 :
    ltS65_boxOk 12 ⟨1753, 1757, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_41 :
    ltS65_boxOk 12 ⟨1757, 1761, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_42 :
    ltS65_boxOk 12 ⟨1761, 1765, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_43 :
    ltS65_boxOk 12 ⟨1765, 1769, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_44 :
    ltS65_boxOk 12 ⟨1769, 1773, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_45 :
    ltS65_boxOk 12 ⟨1773, 1777, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_46 :
    ltS65_boxOk 12 ⟨1777, 1781, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_47 :
    ltS65_boxOk 12 ⟨1781, 1785, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_48 :
    ltS65_boxOk 12 ⟨1785, 1789, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_49 :
    ltS65_boxOk 12 ⟨1789, 1793, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_50 :
    ltS65_boxOk 12 ⟨1793, 1797, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_51 :
    ltS65_boxOk 12 ⟨1797, 1801, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_52 :
    ltS65_boxOk 12 ⟨1801, 1805, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_53 :
    ltS65_boxOk 12 ⟨1805, 1809, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_54 :
    ltS65_boxOk 12 ⟨1809, 1813, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_55 :
    ltS65_boxOk 12 ⟨1813, 1817, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_56 :
    ltS65_boxOk 12 ⟨1817, 1825, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_57 :
    ltS65_boxOk 12 ⟨1825, 1833, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_58 :
    ltS65_boxOk 12 ⟨1833, 1841, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_59 :
    ltS65_boxOk 12 ⟨1841, 1849, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_60 :
    ltS65_boxOk 12 ⟨1849, 1857, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_61 :
    ltS65_boxOk 12 ⟨1857, 1865, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_62 :
    ltS65_boxOk 12 ⟨1865, 1873, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_63 :
    ltS65_boxOk 12 ⟨1873, 1881, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_64 :
    ltS65_boxOk 12 ⟨1881, 1889, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_65 :
    ltS65_boxOk 12 ⟨1889, 1897, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_66 :
    ltS65_boxOk 12 ⟨1897, 1905, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_67 :
    ltS65_boxOk 12 ⟨1905, 1913, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_68 :
    ltS65_boxOk 12 ⟨1913, 1921, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_69 :
    ltS65_boxOk 12 ⟨1921, 1929, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_70 :
    ltS65_boxOk 12 ⟨1929, 1937, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_71 :
    ltS65_boxOk 12 ⟨1937, 1945, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_72 :
    ltS65_boxOk 12 ⟨1945, 1953, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_73 :
    ltS65_boxOk 12 ⟨1953, 1961, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_74 :
    ltS65_boxOk 12 ⟨1961, 1969, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_75 :
    ltS65_boxOk 12 ⟨1969, 1977, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_76 :
    ltS65_boxOk 12 ⟨1977, 1993, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_77 :
    ltS65_boxOk 12 ⟨1993, 2009, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_78 :
    ltS65_boxOk 12 ⟨2009, 2025, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_79 :
    ltS65_boxOk 12 ⟨2025, 2041, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_80 :
    ltS65_boxOk 12 ⟨2041, 2057, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_81 :
    ltS65_boxOk 12 ⟨2057, 2073, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_82 :
    ltS65_boxOk 12 ⟨2073, 2089, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_83 :
    ltS65_boxOk 12 ⟨2089, 2105, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_84 :
    ltS65_boxOk 12 ⟨2105, 2121, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_85 :
    ltS65_boxOk 12 ⟨2121, 2137, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_86 :
    ltS65_boxOk 12 ⟨2137, 2153, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_87 :
    ltS65_boxOk 12 ⟨2153, 2169, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_88 :
    ltS65_boxOk 12 ⟨2169, 2185, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_89 :
    ltS65_boxOk 12 ⟨2185, 2201, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_90 :
    ltS65_boxOk 12 ⟨2201, 2217, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_91 :
    ltS65_boxOk 12 ⟨2217, 2233, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_92 :
    ltS65_boxOk 12 ⟨2233, 2265, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_93 :
    ltS65_boxOk 12 ⟨2265, 2297, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_94 :
    ltS65_boxOk 12 ⟨2297, 2329, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_95 :
    ltS65_boxOk 12 ⟨2329, 2361, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_96 :
    ltS65_boxOk 12 ⟨2361, 2393, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_97 :
    ltS65_boxOk 12 ⟨2393, 2425, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_98 :
    ltS65_boxOk 12 ⟨2425, 2457, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_99 :
    ltS65_boxOk 12 ⟨2457, 2489, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_100 :
    ltS65_boxOk 12 ⟨2489, 2521, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_101 :
    ltS65_boxOk 12 ⟨2521, 2553, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_102 :
    ltS65_boxOk 12 ⟨2553, 2585, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_103 :
    ltS65_boxOk 12 ⟨2585, 2617, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_104 :
    ltS65_boxOk 12 ⟨2617, 2649, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_105 :
    ltS65_boxOk 12 ⟨2649, 2681, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_106 :
    ltS65_boxOk 12 ⟨2681, 2745, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_107 :
    ltS65_boxOk 12 ⟨2745, 2809, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_108 :
    ltS65_boxOk 12 ⟨2809, 2873, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_109 :
    ltS65_boxOk 12 ⟨2873, 2937, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_110 :
    ltS65_boxOk 12 ⟨2937, 3001, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_111 :
    ltS65_boxOk 12 ⟨3001, 3065, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_112 :
    ltS65_boxOk 12 ⟨3065, 3129, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_113 :
    ltS65_boxOk 12 ⟨3129, 3193, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_114 :
    ltS65_boxOk 12 ⟨3193, 3257, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_115 :
    ltS65_boxOk 12 ⟨3257, 3321, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_116 :
    ltS65_boxOk 12 ⟨3321, 3385, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_117 :
    ltS65_boxOk 12 ⟨3385, 3449, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_118 :
    ltS65_boxOk 12 ⟨3449, 3513, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_119 :
    ltS65_boxOk 12 ⟨3513, 3577, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_120 :
    ltS65_boxOk 12 ⟨3577, 3705, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_121 :
    ltS65_boxOk 12 ⟨3705, 3833, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_122 :
    ltS65_boxOk 12 ⟨3833, 3961, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_123 :
    ltS65_boxOk 12 ⟨3961, 4089, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_124 :
    ltS65_boxOk 12 ⟨4089, 4217, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_125 :
    ltS65_boxOk 12 ⟨4217, 4345, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_126 :
    ltS65_boxOk 12 ⟨4345, 4473, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_127 :
    ltS65_boxOk 12 ⟨4473, 4601, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_128 :
    ltS65_boxOk 12 ⟨4601, 4729, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_129 :
    ltS65_boxOk 12 ⟨4729, 4857, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_130 :
    ltS65_boxOk 12 ⟨4857, 4985, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_131 :
    ltS65_boxOk 12 ⟨4985, 5113, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_132 :
    ltS65_boxOk 12 ⟨5113, 5241, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_133 :
    ltS65_boxOk 12 ⟨5241, 5497, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_134 :
    ltS65_boxOk 12 ⟨5497, 5753, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_135 :
    ltS65_boxOk 12 ⟨5753, 6009, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_136 :
    ltS65_boxOk 12 ⟨6009, 6265, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_137 :
    ltS65_boxOk 12 ⟨6265, 6521, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_138 :
    ltS65_boxOk 12 ⟨6521, 6777, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_139 :
    ltS65_boxOk 12 ⟨6777, 7033, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_140 :
    ltS65_boxOk 12 ⟨7033, 7289, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_141 :
    ltS65_boxOk 12 ⟨7289, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp12_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      12 60 1
      1849 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      12 60 1
      13 1 (ltS65_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_59 <|
  hr
private theorem ltS65_sp12_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      12 60 1
      3577 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      12 60 1
      1849 128 (ltS65_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_119 <|
  hr
private theorem ltS65_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      12 60 1
      3577 128 ltS65_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp12_141 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      12 60 1
      13 1 ltS65_sp12_boxes = true :=
  ltS65_sp12_ok_s0 <|
  ltS65_sp12_ok_s1 <|
  ltS65_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
