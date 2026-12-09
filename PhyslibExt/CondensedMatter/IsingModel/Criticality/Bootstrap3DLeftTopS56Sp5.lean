/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56Core

/-!
# Single Spin Chunk 5 for `[0.51485, 0.51500] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS56` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS56_sp12_0 :
    ltS56_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_1 :
    ltS56_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_2 :
    ltS56_boxOk 12 ⟨1666, 1667, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_3 :
    ltS56_boxOk 12 ⟨1667, 1668, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_4 :
    ltS56_boxOk 12 ⟨1668, 1669, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_5 :
    ltS56_boxOk 12 ⟨1669, 1670, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_6 :
    ltS56_boxOk 12 ⟨1670, 1671, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_7 :
    ltS56_boxOk 12 ⟨1671, 1672, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_8 :
    ltS56_boxOk 12 ⟨1672, 1673, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_9 :
    ltS56_boxOk 12 ⟨1673, 1674, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_10 :
    ltS56_boxOk 12 ⟨1674, 1675, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_11 :
    ltS56_boxOk 12 ⟨1675, 1676, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_12 :
    ltS56_boxOk 12 ⟨1676, 1677, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_13 :
    ltS56_boxOk 12 ⟨1677, 1678, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_14 :
    ltS56_boxOk 12 ⟨1678, 1679, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_15 :
    ltS56_boxOk 12 ⟨1679, 1680, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_16 :
    ltS56_boxOk 12 ⟨1680, 1681, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_17 :
    ltS56_boxOk 12 ⟨1681, 1682, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_18 :
    ltS56_boxOk 12 ⟨1682, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_19 :
    ltS56_boxOk 12 ⟨1683, 1684, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_20 :
    ltS56_boxOk 12 ⟨1684, 1685, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_21 :
    ltS56_boxOk 12 ⟨1685, 1687, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_22 :
    ltS56_boxOk 12 ⟨1687, 1689, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_23 :
    ltS56_boxOk 12 ⟨1689, 1691, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_24 :
    ltS56_boxOk 12 ⟨1691, 1693, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_25 :
    ltS56_boxOk 12 ⟨1693, 1695, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_26 :
    ltS56_boxOk 12 ⟨1695, 1697, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_27 :
    ltS56_boxOk 12 ⟨1697, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_28 :
    ltS56_boxOk 12 ⟨1699, 1701, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_29 :
    ltS56_boxOk 12 ⟨1701, 1703, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_30 :
    ltS56_boxOk 12 ⟨1703, 1705, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_31 :
    ltS56_boxOk 12 ⟨1705, 1707, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_32 :
    ltS56_boxOk 12 ⟨1707, 1709, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_33 :
    ltS56_boxOk 12 ⟨1709, 1711, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_34 :
    ltS56_boxOk 12 ⟨1711, 1713, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_35 :
    ltS56_boxOk 12 ⟨1713, 1715, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_36 :
    ltS56_boxOk 12 ⟨1715, 1717, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_37 :
    ltS56_boxOk 12 ⟨1717, 1719, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_38 :
    ltS56_boxOk 12 ⟨1719, 1721, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_39 :
    ltS56_boxOk 12 ⟨1721, 1723, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_40 :
    ltS56_boxOk 12 ⟨1723, 1727, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_41 :
    ltS56_boxOk 12 ⟨1727, 1731, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_42 :
    ltS56_boxOk 12 ⟨1731, 1735, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_43 :
    ltS56_boxOk 12 ⟨1735, 1739, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_44 :
    ltS56_boxOk 12 ⟨1739, 1743, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_45 :
    ltS56_boxOk 12 ⟨1743, 1747, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_46 :
    ltS56_boxOk 12 ⟨1747, 1751, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_47 :
    ltS56_boxOk 12 ⟨1751, 1755, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_48 :
    ltS56_boxOk 12 ⟨1755, 1759, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_49 :
    ltS56_boxOk 12 ⟨1759, 1763, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_50 :
    ltS56_boxOk 12 ⟨1763, 1767, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_51 :
    ltS56_boxOk 12 ⟨1767, 1771, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_52 :
    ltS56_boxOk 12 ⟨1771, 1775, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_53 :
    ltS56_boxOk 12 ⟨1775, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_54 :
    ltS56_boxOk 12 ⟨1779, 1783, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_55 :
    ltS56_boxOk 12 ⟨1783, 1787, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_56 :
    ltS56_boxOk 12 ⟨1787, 1791, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_57 :
    ltS56_boxOk 12 ⟨1791, 1795, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_58 :
    ltS56_boxOk 12 ⟨1795, 1803, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_59 :
    ltS56_boxOk 12 ⟨1803, 1811, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_60 :
    ltS56_boxOk 12 ⟨1811, 1819, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_61 :
    ltS56_boxOk 12 ⟨1819, 1827, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_62 :
    ltS56_boxOk 12 ⟨1827, 1835, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_63 :
    ltS56_boxOk 12 ⟨1835, 1843, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_64 :
    ltS56_boxOk 12 ⟨1843, 1851, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_65 :
    ltS56_boxOk 12 ⟨1851, 1859, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_66 :
    ltS56_boxOk 12 ⟨1859, 1867, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_67 :
    ltS56_boxOk 12 ⟨1867, 1875, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_68 :
    ltS56_boxOk 12 ⟨1875, 1883, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_69 :
    ltS56_boxOk 12 ⟨1883, 1891, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_70 :
    ltS56_boxOk 12 ⟨1891, 1899, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_71 :
    ltS56_boxOk 12 ⟨1899, 1907, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_72 :
    ltS56_boxOk 12 ⟨1907, 1915, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_73 :
    ltS56_boxOk 12 ⟨1915, 1923, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_74 :
    ltS56_boxOk 12 ⟨1923, 1931, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_75 :
    ltS56_boxOk 12 ⟨1931, 1947, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_76 :
    ltS56_boxOk 12 ⟨1947, 1963, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_77 :
    ltS56_boxOk 12 ⟨1963, 1979, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_78 :
    ltS56_boxOk 12 ⟨1979, 1995, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_79 :
    ltS56_boxOk 12 ⟨1995, 2011, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_80 :
    ltS56_boxOk 12 ⟨2011, 2027, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_81 :
    ltS56_boxOk 12 ⟨2027, 2043, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_82 :
    ltS56_boxOk 12 ⟨2043, 2059, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_83 :
    ltS56_boxOk 12 ⟨2059, 2075, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_84 :
    ltS56_boxOk 12 ⟨2075, 2091, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_85 :
    ltS56_boxOk 12 ⟨2091, 2107, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_86 :
    ltS56_boxOk 12 ⟨2107, 2123, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_87 :
    ltS56_boxOk 12 ⟨2123, 2139, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_88 :
    ltS56_boxOk 12 ⟨2139, 2155, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_89 :
    ltS56_boxOk 12 ⟨2155, 2187, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_90 :
    ltS56_boxOk 12 ⟨2187, 2219, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_91 :
    ltS56_boxOk 12 ⟨2219, 2251, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_92 :
    ltS56_boxOk 12 ⟨2251, 2283, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_93 :
    ltS56_boxOk 12 ⟨2283, 2315, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_94 :
    ltS56_boxOk 12 ⟨2315, 2347, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_95 :
    ltS56_boxOk 12 ⟨2347, 2379, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_96 :
    ltS56_boxOk 12 ⟨2379, 2411, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_97 :
    ltS56_boxOk 12 ⟨2411, 2443, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_98 :
    ltS56_boxOk 12 ⟨2443, 2475, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_99 :
    ltS56_boxOk 12 ⟨2475, 2507, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_100 :
    ltS56_boxOk 12 ⟨2507, 2539, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_101 :
    ltS56_boxOk 12 ⟨2539, 2603, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_102 :
    ltS56_boxOk 12 ⟨2603, 2667, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_103 :
    ltS56_boxOk 12 ⟨2667, 2731, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_104 :
    ltS56_boxOk 12 ⟨2731, 2795, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_105 :
    ltS56_boxOk 12 ⟨2795, 2859, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_106 :
    ltS56_boxOk 12 ⟨2859, 2923, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_107 :
    ltS56_boxOk 12 ⟨2923, 2987, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_108 :
    ltS56_boxOk 12 ⟨2987, 3051, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_109 :
    ltS56_boxOk 12 ⟨3051, 3115, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_110 :
    ltS56_boxOk 12 ⟨3115, 3179, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_111 :
    ltS56_boxOk 12 ⟨3179, 3243, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_112 :
    ltS56_boxOk 12 ⟨3243, 3307, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_113 :
    ltS56_boxOk 12 ⟨3307, 3435, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_114 :
    ltS56_boxOk 12 ⟨3435, 3563, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_115 :
    ltS56_boxOk 12 ⟨3563, 3691, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_116 :
    ltS56_boxOk 12 ⟨3691, 3819, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_117 :
    ltS56_boxOk 12 ⟨3819, 3947, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_118 :
    ltS56_boxOk 12 ⟨3947, 4075, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_119 :
    ltS56_boxOk 12 ⟨4075, 4203, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_120 :
    ltS56_boxOk 12 ⟨4203, 4331, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_121 :
    ltS56_boxOk 12 ⟨4331, 4459, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_122 :
    ltS56_boxOk 12 ⟨4459, 4587, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_123 :
    ltS56_boxOk 12 ⟨4587, 4843, 128, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_124 :
    ltS56_boxOk 12 ⟨4843, 5099, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_125 :
    ltS56_boxOk 12 ⟨5099, 5355, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_126 :
    ltS56_boxOk 12 ⟨5355, 5611, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_127 :
    ltS56_boxOk 12 ⟨5611, 5867, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_128 :
    ltS56_boxOk 12 ⟨5867, 6123, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_129 :
    ltS56_boxOk 12 ⟨6123, 6379, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_130 :
    ltS56_boxOk 12 ⟨6379, 6635, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_131 :
    ltS56_boxOk 12 ⟨6635, 6891, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_132 :
    ltS56_boxOk 12 ⟨6891, 7147, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_133 :
    ltS56_boxOk 12 ⟨7147, 7403, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_134 :
    ltS56_boxOk 12 ⟨7403, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp12_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      12 60 1
      1811 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      12 60 1
      13 1 (ltS56_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_59 <|
  hr
private theorem ltS56_sp12_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      12 60 1
      4203 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      12 60 1
      1811 128 (ltS56_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_119 <|
  hr
private theorem ltS56_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      12 60 1
      4203 128 ltS56_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp12_134 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS56_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      12 60 1
      13 1 ltS56_sp12_boxes = true :=
  ltS56_sp12_ok_s0 <|
  ltS56_sp12_ok_s1 <|
  ltS56_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
