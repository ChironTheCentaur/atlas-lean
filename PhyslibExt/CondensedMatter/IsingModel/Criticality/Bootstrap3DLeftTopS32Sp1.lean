/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 1 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp4_0 :
    ltS32_boxOk 4 ⟨2560, 2561, 512, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_1 :
    ltS32_boxOk 4 ⟨2561, 2562, 512, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_2 :
    ltS32_boxOk 4 ⟨2562, 2563, 512, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_3 :
    ltS32_boxOk 4 ⟨2563, 2564, 512, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_4 :
    ltS32_boxOk 4 ⟨1282, 1283, 256, 34, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_5 :
    ltS32_boxOk 4 ⟨1283, 1284, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_6 :
    ltS32_boxOk 4 ⟨1284, 1285, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_7 :
    ltS32_boxOk 4 ⟨1285, 1287, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_8 :
    ltS32_boxOk 4 ⟨1287, 1289, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_9 :
    ltS32_boxOk 4 ⟨1289, 1291, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_10 :
    ltS32_boxOk 4 ⟨1291, 1295, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_11 :
    ltS32_boxOk 4 ⟨1295, 1299, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_12 :
    ltS32_boxOk 4 ⟨1299, 1303, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_13 :
    ltS32_boxOk 4 ⟨1303, 1307, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_14 :
    ltS32_boxOk 4 ⟨1307, 1311, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_15 :
    ltS32_boxOk 4 ⟨1311, 1319, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_16 :
    ltS32_boxOk 4 ⟨1319, 1327, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_17 :
    ltS32_boxOk 4 ⟨1327, 1335, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_18 :
    ltS32_boxOk 4 ⟨1335, 1343, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_19 :
    ltS32_boxOk 4 ⟨1343, 1351, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_20 :
    ltS32_boxOk 4 ⟨1351, 1359, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_21 :
    ltS32_boxOk 4 ⟨1359, 1367, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_22 :
    ltS32_boxOk 4 ⟨1367, 1383, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_23 :
    ltS32_boxOk 4 ⟨1383, 1399, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_24 :
    ltS32_boxOk 4 ⟨1399, 1415, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_25 :
    ltS32_boxOk 4 ⟨1415, 1431, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_26 :
    ltS32_boxOk 4 ⟨1431, 1447, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_27 :
    ltS32_boxOk 4 ⟨1447, 1463, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_28 :
    ltS32_boxOk 4 ⟨1463, 1479, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_29 :
    ltS32_boxOk 4 ⟨1479, 1495, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_30 :
    ltS32_boxOk 4 ⟨1495, 1511, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_31 :
    ltS32_boxOk 4 ⟨1511, 1527, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_32 :
    ltS32_boxOk 4 ⟨1527, 1543, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_33 :
    ltS32_boxOk 4 ⟨1543, 1559, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_34 :
    ltS32_boxOk 4 ⟨1559, 1575, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_35 :
    ltS32_boxOk 4 ⟨1575, 1591, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_36 :
    ltS32_boxOk 4 ⟨1591, 1607, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_37 :
    ltS32_boxOk 4 ⟨1607, 1623, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_38 :
    ltS32_boxOk 4 ⟨1623, 1639, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_39 :
    ltS32_boxOk 4 ⟨1639, 1655, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_40 :
    ltS32_boxOk 4 ⟨1655, 1671, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_41 :
    ltS32_boxOk 4 ⟨1671, 1687, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_42 :
    ltS32_boxOk 4 ⟨1687, 1703, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_43 :
    ltS32_boxOk 4 ⟨1703, 1719, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_44 :
    ltS32_boxOk 4 ⟨1719, 1735, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_45 :
    ltS32_boxOk 4 ⟨1735, 1751, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_46 :
    ltS32_boxOk 4 ⟨1751, 1767, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_47 :
    ltS32_boxOk 4 ⟨1767, 1783, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_48 :
    ltS32_boxOk 4 ⟨1783, 1799, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_49 :
    ltS32_boxOk 4 ⟨1799, 1807, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_50 :
    ltS32_boxOk 4 ⟨1807, 1815, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_51 :
    ltS32_boxOk 4 ⟨1815, 1823, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_52 :
    ltS32_boxOk 4 ⟨1823, 1831, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_53 :
    ltS32_boxOk 4 ⟨1831, 1839, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_54 :
    ltS32_boxOk 4 ⟨1839, 1847, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_55 :
    ltS32_boxOk 4 ⟨1847, 1855, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_56 :
    ltS32_boxOk 4 ⟨1855, 1863, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_57 :
    ltS32_boxOk 4 ⟨1863, 1871, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_58 :
    ltS32_boxOk 4 ⟨1871, 1875, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_59 :
    ltS32_boxOk 4 ⟨1875, 1879, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_60 :
    ltS32_boxOk 4 ⟨1879, 1883, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_61 :
    ltS32_boxOk 4 ⟨1883, 1887, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_62 :
    ltS32_boxOk 4 ⟨1887, 1891, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_63 :
    ltS32_boxOk 4 ⟨1891, 1895, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_64 :
    ltS32_boxOk 4 ⟨1895, 1899, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_65 :
    ltS32_boxOk 4 ⟨1899, 1901, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_66 :
    ltS32_boxOk 4 ⟨1901, 1903, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_67 :
    ltS32_boxOk 4 ⟨1903, 1905, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_68 :
    ltS32_boxOk 4 ⟨1905, 1909, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_69 :
    ltS32_boxOk 4 ⟨1909, 1913, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_70 :
    ltS32_boxOk 4 ⟨1913, 1917, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_71 :
    ltS32_boxOk 4 ⟨1917, 1921, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_72 :
    ltS32_boxOk 4 ⟨1921, 1925, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_73 :
    ltS32_boxOk 4 ⟨1925, 1929, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_74 :
    ltS32_boxOk 4 ⟨1929, 1937, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_75 :
    ltS32_boxOk 4 ⟨1937, 1945, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_76 :
    ltS32_boxOk 4 ⟨1945, 1953, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_77 :
    ltS32_boxOk 4 ⟨1953, 1961, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_78 :
    ltS32_boxOk 4 ⟨1961, 1969, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_79 :
    ltS32_boxOk 4 ⟨1969, 1977, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_80 :
    ltS32_boxOk 4 ⟨1977, 1993, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_81 :
    ltS32_boxOk 4 ⟨1993, 2009, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_82 :
    ltS32_boxOk 4 ⟨2009, 2025, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_83 :
    ltS32_boxOk 4 ⟨2025, 2041, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_84 :
    ltS32_boxOk 4 ⟨2041, 2057, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_85 :
    ltS32_boxOk 4 ⟨2057, 2073, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_86 :
    ltS32_boxOk 4 ⟨2073, 2089, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_87 :
    ltS32_boxOk 4 ⟨2089, 2105, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_88 :
    ltS32_boxOk 4 ⟨2105, 2137, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_89 :
    ltS32_boxOk 4 ⟨2137, 2169, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_90 :
    ltS32_boxOk 4 ⟨2169, 2201, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_91 :
    ltS32_boxOk 4 ⟨2201, 2233, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_92 :
    ltS32_boxOk 4 ⟨2233, 2265, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_93 :
    ltS32_boxOk 4 ⟨2265, 2297, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_94 :
    ltS32_boxOk 4 ⟨2297, 2329, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_95 :
    ltS32_boxOk 4 ⟨2329, 2361, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_96 :
    ltS32_boxOk 4 ⟨2361, 2393, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_97 :
    ltS32_boxOk 4 ⟨2393, 2457, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_98 :
    ltS32_boxOk 4 ⟨2457, 2521, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_99 :
    ltS32_boxOk 4 ⟨2521, 2585, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_100 :
    ltS32_boxOk 4 ⟨2585, 2649, 256, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_101 :
    ltS32_boxOk 4 ⟨2649, 2713, 256, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_102 :
    ltS32_boxOk 4 ⟨2713, 2777, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_103 :
    ltS32_boxOk 4 ⟨2777, 2841, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_104 :
    ltS32_boxOk 4 ⟨2841, 2905, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_105 :
    ltS32_boxOk 4 ⟨2905, 2969, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_106 :
    ltS32_boxOk 4 ⟨2969, 3033, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_107 :
    ltS32_boxOk 4 ⟨3033, 3161, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_108 :
    ltS32_boxOk 4 ⟨3161, 3289, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_109 :
    ltS32_boxOk 4 ⟨3289, 3417, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_110 :
    ltS32_boxOk 4 ⟨3417, 3545, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_111 :
    ltS32_boxOk 4 ⟨3545, 3673, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_112 :
    ltS32_boxOk 4 ⟨3673, 3801, 256, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_113 :
    ltS32_boxOk 4 ⟨3801, 3929, 256, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_114 :
    ltS32_boxOk 4 ⟨3929, 4057, 256, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_115 :
    ltS32_boxOk 4 ⟨4057, 4185, 256, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_116 :
    ltS32_boxOk 4 ⟨4185, 4313, 256, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_117 :
    ltS32_boxOk 4 ⟨4313, 4441, 256, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_118 :
    ltS32_boxOk 4 ⟨4441, 4569, 256, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_119 :
    ltS32_boxOk 4 ⟨4569, 4825, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_120 :
    ltS32_boxOk 4 ⟨4825, 5081, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_121 :
    ltS32_boxOk 4 ⟨5081, 5337, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_122 :
    ltS32_boxOk 4 ⟨5337, 5593, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_123 :
    ltS32_boxOk 4 ⟨5593, 5849, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_124 :
    ltS32_boxOk 4 ⟨5849, 6105, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_125 :
    ltS32_boxOk 4 ⟨6105, 6361, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_126 :
    ltS32_boxOk 4 ⟨6361, 6617, 256, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_127 :
    ltS32_boxOk 4 ⟨6617, 6873, 256, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_128 :
    ltS32_boxOk 4 ⟨6873, 7129, 256, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_129 :
    ltS32_boxOk 4 ⟨7129, 7385, 256, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_130 :
    ltS32_boxOk 4 ⟨7385, 7641, 256, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_131 :
    ltS32_boxOk 4 ⟨7641, 7897, 256, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_132 :
    ltS32_boxOk 4 ⟨7897, 8409, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_133 :
    ltS32_boxOk 4 ⟨8409, 8921, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_134 :
    ltS32_boxOk 4 ⟨8921, 9433, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_135 :
    ltS32_boxOk 4 ⟨9433, 9945, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_136 :
    ltS32_boxOk 4 ⟨9945, 10457, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_137 :
    ltS32_boxOk 4 ⟨10457, 10969, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_138 :
    ltS32_boxOk 4 ⟨10969, 11481, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_139 :
    ltS32_boxOk 4 ⟨11481, 11993, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_140 :
    ltS32_boxOk 4 ⟨11993, 12505, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_141 :
    ltS32_boxOk 4 ⟨12505, 13017, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_142 :
    ltS32_boxOk 4 ⟨13017, 13529, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_143 :
    ltS32_boxOk 4 ⟨13529, 14041, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_144 :
    ltS32_boxOk 4 ⟨14041, 14553, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_145 :
    ltS32_boxOk 4 ⟨14553, 15577, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_146 :
    ltS32_boxOk 4 ⟨15577, 16601, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_147 :
    ltS32_boxOk 4 ⟨33202, 35033, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_148 :
    ltS32_boxOk 4 ⟨35033, 36864, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      4 72 1
      1879 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      4 72 1
      5 1 (ltS32_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_59 <|
  hr
private theorem ltS32_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      4 72 1
      4825 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      4 72 1
      1879 256 (ltS32_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_119 <|
  hr
private theorem ltS32_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      4 72 1
      4825 256 ltS32_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp4_148 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS32_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      4 72 1
      5 1 ltS32_sp4_boxes = true :=
  ltS32_sp4_ok_s0 <|
  ltS32_sp4_ok_s1 <|
  ltS32_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
