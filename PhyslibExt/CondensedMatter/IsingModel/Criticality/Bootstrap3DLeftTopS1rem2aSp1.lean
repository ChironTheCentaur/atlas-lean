/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2aCore

/-!
# Single Spin Chunk 1 for `[0.502625, 0.5028125] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1rem2a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2a_sp4_0 :
    ltS1rem2a_boxOk 4 ⟨1280, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_1 :
    ltS1rem2a_boxOk 4 ⟨1281, 1283, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_2 :
    ltS1rem2a_boxOk 4 ⟨1283, 1287, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_3 :
    ltS1rem2a_boxOk 4 ⟨1287, 1295, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_4 :
    ltS1rem2a_boxOk 4 ⟨1295, 1311, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_5 :
    ltS1rem2a_boxOk 4 ⟨1311, 1327, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_6 :
    ltS1rem2a_boxOk 4 ⟨1327, 1343, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_7 :
    ltS1rem2a_boxOk 4 ⟨1343, 1359, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_8 :
    ltS1rem2a_boxOk 4 ⟨1359, 1375, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_9 :
    ltS1rem2a_boxOk 4 ⟨1375, 1391, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_10 :
    ltS1rem2a_boxOk 4 ⟨1391, 1407, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_11 :
    ltS1rem2a_boxOk 4 ⟨1407, 1423, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_12 :
    ltS1rem2a_boxOk 4 ⟨1423, 1439, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_13 :
    ltS1rem2a_boxOk 4 ⟨1439, 1455, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_14 :
    ltS1rem2a_boxOk 4 ⟨1455, 1471, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_15 :
    ltS1rem2a_boxOk 4 ⟨1471, 1487, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_16 :
    ltS1rem2a_boxOk 4 ⟨1487, 1503, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_17 :
    ltS1rem2a_boxOk 4 ⟨1503, 1519, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_18 :
    ltS1rem2a_boxOk 4 ⟨1519, 1535, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_19 :
    ltS1rem2a_boxOk 4 ⟨1535, 1551, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_20 :
    ltS1rem2a_boxOk 4 ⟨1551, 1567, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_21 :
    ltS1rem2a_boxOk 4 ⟨1567, 1583, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_22 :
    ltS1rem2a_boxOk 4 ⟨1583, 1599, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_23 :
    ltS1rem2a_boxOk 4 ⟨1599, 1615, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_24 :
    ltS1rem2a_boxOk 4 ⟨1615, 1631, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_25 :
    ltS1rem2a_boxOk 4 ⟨1631, 1647, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_26 :
    ltS1rem2a_boxOk 4 ⟨1647, 1663, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_27 :
    ltS1rem2a_boxOk 4 ⟨1663, 1679, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_28 :
    ltS1rem2a_boxOk 4 ⟨1679, 1695, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_29 :
    ltS1rem2a_boxOk 4 ⟨1695, 1711, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_30 :
    ltS1rem2a_boxOk 4 ⟨1711, 1719, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_31 :
    ltS1rem2a_boxOk 4 ⟨1719, 1727, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_32 :
    ltS1rem2a_boxOk 4 ⟨1727, 1735, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_33 :
    ltS1rem2a_boxOk 4 ⟨1735, 1743, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_34 :
    ltS1rem2a_boxOk 4 ⟨1743, 1751, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_35 :
    ltS1rem2a_boxOk 4 ⟨1751, 1759, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_36 :
    ltS1rem2a_boxOk 4 ⟨1759, 1767, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_37 :
    ltS1rem2a_boxOk 4 ⟨1767, 1775, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_38 :
    ltS1rem2a_boxOk 4 ⟨1775, 1783, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_39 :
    ltS1rem2a_boxOk 4 ⟨1783, 1791, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_40 :
    ltS1rem2a_boxOk 4 ⟨1791, 1795, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_41 :
    ltS1rem2a_boxOk 4 ⟨1795, 1799, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_42 :
    ltS1rem2a_boxOk 4 ⟨1799, 1803, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_43 :
    ltS1rem2a_boxOk 4 ⟨1803, 1807, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_44 :
    ltS1rem2a_boxOk 4 ⟨1807, 1811, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_45 :
    ltS1rem2a_boxOk 4 ⟨1811, 1815, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_46 :
    ltS1rem2a_boxOk 4 ⟨1815, 1819, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_47 :
    ltS1rem2a_boxOk 4 ⟨1819, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_48 :
    ltS1rem2a_boxOk 4 ⟨1823, 1827, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_49 :
    ltS1rem2a_boxOk 4 ⟨1827, 1831, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_50 :
    ltS1rem2a_boxOk 4 ⟨1831, 1835, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_51 :
    ltS1rem2a_boxOk 4 ⟨1835, 1839, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_52 :
    ltS1rem2a_boxOk 4 ⟨1839, 1843, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_53 :
    ltS1rem2a_boxOk 4 ⟨1843, 1847, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_54 :
    ltS1rem2a_boxOk 4 ⟨1847, 1851, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_55 :
    ltS1rem2a_boxOk 4 ⟨1851, 1855, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_56 :
    ltS1rem2a_boxOk 4 ⟨1855, 1863, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_57 :
    ltS1rem2a_boxOk 4 ⟨1863, 1871, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_58 :
    ltS1rem2a_boxOk 4 ⟨1871, 1879, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_59 :
    ltS1rem2a_boxOk 4 ⟨1879, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_60 :
    ltS1rem2a_boxOk 4 ⟨1887, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_61 :
    ltS1rem2a_boxOk 4 ⟨1895, 1903, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_62 :
    ltS1rem2a_boxOk 4 ⟨1903, 1911, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_63 :
    ltS1rem2a_boxOk 4 ⟨1911, 1919, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_64 :
    ltS1rem2a_boxOk 4 ⟨1919, 1927, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_65 :
    ltS1rem2a_boxOk 4 ⟨1927, 1935, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_66 :
    ltS1rem2a_boxOk 4 ⟨1935, 1951, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_67 :
    ltS1rem2a_boxOk 4 ⟨1951, 1967, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_68 :
    ltS1rem2a_boxOk 4 ⟨1967, 1983, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_69 :
    ltS1rem2a_boxOk 4 ⟨1983, 1999, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_70 :
    ltS1rem2a_boxOk 4 ⟨1999, 2015, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_71 :
    ltS1rem2a_boxOk 4 ⟨2015, 2031, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_72 :
    ltS1rem2a_boxOk 4 ⟨2031, 2047, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_73 :
    ltS1rem2a_boxOk 4 ⟨2047, 2063, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_74 :
    ltS1rem2a_boxOk 4 ⟨2063, 2079, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_75 :
    ltS1rem2a_boxOk 4 ⟨2079, 2095, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_76 :
    ltS1rem2a_boxOk 4 ⟨2095, 2111, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_77 :
    ltS1rem2a_boxOk 4 ⟨2111, 2127, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_78 :
    ltS1rem2a_boxOk 4 ⟨2127, 2159, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_79 :
    ltS1rem2a_boxOk 4 ⟨2159, 2191, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_80 :
    ltS1rem2a_boxOk 4 ⟨2191, 2223, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_81 :
    ltS1rem2a_boxOk 4 ⟨2223, 2255, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_82 :
    ltS1rem2a_boxOk 4 ⟨2255, 2287, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_83 :
    ltS1rem2a_boxOk 4 ⟨2287, 2319, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_84 :
    ltS1rem2a_boxOk 4 ⟨2319, 2351, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_85 :
    ltS1rem2a_boxOk 4 ⟨2351, 2383, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_86 :
    ltS1rem2a_boxOk 4 ⟨2383, 2415, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_87 :
    ltS1rem2a_boxOk 4 ⟨2415, 2447, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_88 :
    ltS1rem2a_boxOk 4 ⟨2447, 2479, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_89 :
    ltS1rem2a_boxOk 4 ⟨2479, 2511, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_90 :
    ltS1rem2a_boxOk 4 ⟨2511, 2543, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_91 :
    ltS1rem2a_boxOk 4 ⟨2543, 2575, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_92 :
    ltS1rem2a_boxOk 4 ⟨2575, 2607, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_93 :
    ltS1rem2a_boxOk 4 ⟨2607, 2671, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_94 :
    ltS1rem2a_boxOk 4 ⟨2671, 2735, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_95 :
    ltS1rem2a_boxOk 4 ⟨2735, 2799, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_96 :
    ltS1rem2a_boxOk 4 ⟨2799, 2863, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_97 :
    ltS1rem2a_boxOk 4 ⟨2863, 2927, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_98 :
    ltS1rem2a_boxOk 4 ⟨2927, 2991, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_99 :
    ltS1rem2a_boxOk 4 ⟨2991, 3055, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_100 :
    ltS1rem2a_boxOk 4 ⟨3055, 3119, 256, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_101 :
    ltS1rem2a_boxOk 4 ⟨3119, 3183, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_102 :
    ltS1rem2a_boxOk 4 ⟨3183, 3247, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_103 :
    ltS1rem2a_boxOk 4 ⟨3247, 3311, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_104 :
    ltS1rem2a_boxOk 4 ⟨3311, 3375, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_105 :
    ltS1rem2a_boxOk 4 ⟨3375, 3439, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_106 :
    ltS1rem2a_boxOk 4 ⟨3439, 3503, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_107 :
    ltS1rem2a_boxOk 4 ⟨3503, 3567, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_108 :
    ltS1rem2a_boxOk 4 ⟨3567, 3695, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_109 :
    ltS1rem2a_boxOk 4 ⟨3695, 3823, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_110 :
    ltS1rem2a_boxOk 4 ⟨3823, 3951, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_111 :
    ltS1rem2a_boxOk 4 ⟨3951, 4079, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_112 :
    ltS1rem2a_boxOk 4 ⟨4079, 4207, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_113 :
    ltS1rem2a_boxOk 4 ⟨4207, 4335, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_114 :
    ltS1rem2a_boxOk 4 ⟨4335, 4463, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_115 :
    ltS1rem2a_boxOk 4 ⟨4463, 4591, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_116 :
    ltS1rem2a_boxOk 4 ⟨4591, 4719, 256, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_117 :
    ltS1rem2a_boxOk 4 ⟨4719, 4847, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_118 :
    ltS1rem2a_boxOk 4 ⟨4847, 4975, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_119 :
    ltS1rem2a_boxOk 4 ⟨4975, 5103, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_120 :
    ltS1rem2a_boxOk 4 ⟨5103, 5359, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_121 :
    ltS1rem2a_boxOk 4 ⟨5359, 5615, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_122 :
    ltS1rem2a_boxOk 4 ⟨5615, 5871, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_123 :
    ltS1rem2a_boxOk 4 ⟨5871, 6127, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_124 :
    ltS1rem2a_boxOk 4 ⟨6127, 6383, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_125 :
    ltS1rem2a_boxOk 4 ⟨6383, 6639, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_126 :
    ltS1rem2a_boxOk 4 ⟨6639, 6895, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_127 :
    ltS1rem2a_boxOk 4 ⟨6895, 7151, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_128 :
    ltS1rem2a_boxOk 4 ⟨7151, 7407, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_129 :
    ltS1rem2a_boxOk 4 ⟨7407, 7663, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_130 :
    ltS1rem2a_boxOk 4 ⟨7663, 8175, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_131 :
    ltS1rem2a_boxOk 4 ⟨8175, 8687, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_132 :
    ltS1rem2a_boxOk 4 ⟨8687, 9199, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_133 :
    ltS1rem2a_boxOk 4 ⟨9199, 9711, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_134 :
    ltS1rem2a_boxOk 4 ⟨9711, 10223, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_135 :
    ltS1rem2a_boxOk 4 ⟨10223, 10735, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_136 :
    ltS1rem2a_boxOk 4 ⟨10735, 11247, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_137 :
    ltS1rem2a_boxOk 4 ⟨11247, 11759, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_138 :
    ltS1rem2a_boxOk 4 ⟨11759, 12271, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_139 :
    ltS1rem2a_boxOk 4 ⟨12271, 12783, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_140 :
    ltS1rem2a_boxOk 4 ⟨12783, 13807, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_141 :
    ltS1rem2a_boxOk 4 ⟨27614, 29167, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_142 :
    ltS1rem2a_boxOk 4 ⟨29167, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      4 60 1
      1887 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      4 60 1
      5 1 (ltS1rem2a_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_59 <|
  hr
private theorem ltS1rem2a_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      4 60 1
      5103 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      4 60 1
      1887 256 (ltS1rem2a_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_119 <|
  hr
private theorem ltS1rem2a_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      4 60 1
      5103 256 ltS1rem2a_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp4_142 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2a_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      4 60 1
      5 1 ltS1rem2a_sp4_boxes = true :=
  ltS1rem2a_sp4_ok_s0 <|
  ltS1rem2a_sp4_ok_s1 <|
  ltS1rem2a_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
