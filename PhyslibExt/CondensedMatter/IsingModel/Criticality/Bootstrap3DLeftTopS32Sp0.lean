/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 0 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp2_0 :
    ltS32_boxOk 2 ⟨768, 769, 256, 35, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_1 :
    ltS32_boxOk 2 ⟨769, 771, 256, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_2 :
    ltS32_boxOk 2 ⟨771, 775, 256, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_3 :
    ltS32_boxOk 2 ⟨775, 783, 256, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_4 :
    ltS32_boxOk 2 ⟨783, 791, 256, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_5 :
    ltS32_boxOk 2 ⟨791, 799, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_6 :
    ltS32_boxOk 2 ⟨799, 815, 256, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_7 :
    ltS32_boxOk 2 ⟨815, 831, 256, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_8 :
    ltS32_boxOk 2 ⟨831, 847, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_9 :
    ltS32_boxOk 2 ⟨847, 863, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_10 :
    ltS32_boxOk 2 ⟨863, 879, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_11 :
    ltS32_boxOk 2 ⟨879, 895, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_12 :
    ltS32_boxOk 2 ⟨895, 911, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_13 :
    ltS32_boxOk 2 ⟨911, 927, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_14 :
    ltS32_boxOk 2 ⟨927, 943, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_15 :
    ltS32_boxOk 2 ⟨943, 959, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_16 :
    ltS32_boxOk 2 ⟨959, 975, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_17 :
    ltS32_boxOk 2 ⟨975, 991, 256, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_18 :
    ltS32_boxOk 2 ⟨991, 1007, 256, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_19 :
    ltS32_boxOk 2 ⟨1007, 1023, 256, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_20 :
    ltS32_boxOk 2 ⟨1023, 1039, 256, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_21 :
    ltS32_boxOk 2 ⟨1039, 1055, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_22 :
    ltS32_boxOk 2 ⟨1055, 1071, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_23 :
    ltS32_boxOk 2 ⟨1071, 1087, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_24 :
    ltS32_boxOk 2 ⟨1087, 1103, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_25 :
    ltS32_boxOk 2 ⟨1103, 1119, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_26 :
    ltS32_boxOk 2 ⟨1119, 1135, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_27 :
    ltS32_boxOk 2 ⟨1135, 1151, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_28 :
    ltS32_boxOk 2 ⟨1151, 1167, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_29 :
    ltS32_boxOk 2 ⟨1167, 1183, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_30 :
    ltS32_boxOk 2 ⟨1183, 1199, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_31 :
    ltS32_boxOk 2 ⟨1199, 1215, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_32 :
    ltS32_boxOk 2 ⟨1215, 1231, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_33 :
    ltS32_boxOk 2 ⟨1231, 1247, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_34 :
    ltS32_boxOk 2 ⟨1247, 1263, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_35 :
    ltS32_boxOk 2 ⟨1263, 1279, 256, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_36 :
    ltS32_boxOk 2 ⟨1279, 1295, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_37 :
    ltS32_boxOk 2 ⟨1295, 1311, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_38 :
    ltS32_boxOk 2 ⟨1311, 1327, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_39 :
    ltS32_boxOk 2 ⟨1327, 1343, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_40 :
    ltS32_boxOk 2 ⟨1343, 1359, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_41 :
    ltS32_boxOk 2 ⟨1359, 1375, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_42 :
    ltS32_boxOk 2 ⟨1375, 1391, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_43 :
    ltS32_boxOk 2 ⟨1391, 1407, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_44 :
    ltS32_boxOk 2 ⟨1407, 1415, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_45 :
    ltS32_boxOk 2 ⟨1415, 1423, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_46 :
    ltS32_boxOk 2 ⟨1423, 1431, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_47 :
    ltS32_boxOk 2 ⟨1431, 1439, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_48 :
    ltS32_boxOk 2 ⟨1439, 1447, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_49 :
    ltS32_boxOk 2 ⟨1447, 1455, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_50 :
    ltS32_boxOk 2 ⟨1455, 1463, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_51 :
    ltS32_boxOk 2 ⟨1463, 1467, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_52 :
    ltS32_boxOk 2 ⟨1467, 1471, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_53 :
    ltS32_boxOk 2 ⟨1471, 1475, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_54 :
    ltS32_boxOk 2 ⟨1475, 1479, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_55 :
    ltS32_boxOk 2 ⟨1479, 1483, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_56 :
    ltS32_boxOk 2 ⟨1483, 1487, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_57 :
    ltS32_boxOk 2 ⟨1487, 1489, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_58 :
    ltS32_boxOk 2 ⟨1489, 1491, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_59 :
    ltS32_boxOk 2 ⟨1491, 1493, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_60 :
    ltS32_boxOk 2 ⟨1493, 1495, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_61 :
    ltS32_boxOk 2 ⟨1495, 1497, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_62 :
    ltS32_boxOk 2 ⟨1497, 1499, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_63 :
    ltS32_boxOk 2 ⟨1499, 1501, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_64 :
    ltS32_boxOk 2 ⟨1501, 1505, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_65 :
    ltS32_boxOk 2 ⟨1505, 1509, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_66 :
    ltS32_boxOk 2 ⟨1509, 1513, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_67 :
    ltS32_boxOk 2 ⟨1513, 1517, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_68 :
    ltS32_boxOk 2 ⟨1517, 1521, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_69 :
    ltS32_boxOk 2 ⟨1521, 1529, 256, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_70 :
    ltS32_boxOk 2 ⟨1529, 1537, 256, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_71 :
    ltS32_boxOk 2 ⟨1537, 1545, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_72 :
    ltS32_boxOk 2 ⟨1545, 1553, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_73 :
    ltS32_boxOk 2 ⟨1553, 1561, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_74 :
    ltS32_boxOk 2 ⟨1561, 1569, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_75 :
    ltS32_boxOk 2 ⟨1569, 1585, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_76 :
    ltS32_boxOk 2 ⟨1585, 1601, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_77 :
    ltS32_boxOk 2 ⟨1601, 1617, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_78 :
    ltS32_boxOk 2 ⟨1617, 1633, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_79 :
    ltS32_boxOk 2 ⟨1633, 1649, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_80 :
    ltS32_boxOk 2 ⟨1649, 1665, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_81 :
    ltS32_boxOk 2 ⟨1665, 1681, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_82 :
    ltS32_boxOk 2 ⟨1681, 1697, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_83 :
    ltS32_boxOk 2 ⟨1697, 1729, 256, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_84 :
    ltS32_boxOk 2 ⟨1729, 1761, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_85 :
    ltS32_boxOk 2 ⟨1761, 1793, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_86 :
    ltS32_boxOk 2 ⟨1793, 1825, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_87 :
    ltS32_boxOk 2 ⟨1825, 1857, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_88 :
    ltS32_boxOk 2 ⟨1857, 1889, 256, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_89 :
    ltS32_boxOk 2 ⟨1889, 1921, 256, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_90 :
    ltS32_boxOk 2 ⟨1921, 1953, 256, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_91 :
    ltS32_boxOk 2 ⟨1953, 1985, 256, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_92 :
    ltS32_boxOk 2 ⟨1985, 2049, 256, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_93 :
    ltS32_boxOk 2 ⟨2049, 2113, 256, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_94 :
    ltS32_boxOk 2 ⟨2113, 2177, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_95 :
    ltS32_boxOk 2 ⟨2177, 2241, 256, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_96 :
    ltS32_boxOk 2 ⟨2241, 2305, 256, 32, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_97 :
    ltS32_boxOk 2 ⟨2305, 2369, 256, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_98 :
    ltS32_boxOk 2 ⟨2369, 2433, 256, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_99 :
    ltS32_boxOk 2 ⟨2433, 2497, 256, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_100 :
    ltS32_boxOk 2 ⟨2497, 2561, 256, 32, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_101 :
    ltS32_boxOk 2 ⟨2561, 2625, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_102 :
    ltS32_boxOk 2 ⟨2625, 2753, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_103 :
    ltS32_boxOk 2 ⟨2753, 2881, 256, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_104 :
    ltS32_boxOk 2 ⟨2881, 3009, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_105 :
    ltS32_boxOk 2 ⟨3009, 3137, 256, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_106 :
    ltS32_boxOk 2 ⟨3137, 3265, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_107 :
    ltS32_boxOk 2 ⟨3265, 3393, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_108 :
    ltS32_boxOk 2 ⟨3393, 3521, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_109 :
    ltS32_boxOk 2 ⟨3521, 3649, 256, 30, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_110 :
    ltS32_boxOk 2 ⟨3649, 3777, 256, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_111 :
    ltS32_boxOk 2 ⟨3777, 3905, 256, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_112 :
    ltS32_boxOk 2 ⟨3905, 4033, 256, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_113 :
    ltS32_boxOk 2 ⟨4033, 4161, 256, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_114 :
    ltS32_boxOk 2 ⟨4161, 4289, 256, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_115 :
    ltS32_boxOk 2 ⟨4289, 4545, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_116 :
    ltS32_boxOk 2 ⟨4545, 4801, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_117 :
    ltS32_boxOk 2 ⟨4801, 5057, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_118 :
    ltS32_boxOk 2 ⟨5057, 5313, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_119 :
    ltS32_boxOk 2 ⟨5313, 5569, 256, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_120 :
    ltS32_boxOk 2 ⟨5569, 5825, 256, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_121 :
    ltS32_boxOk 2 ⟨5825, 6081, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_122 :
    ltS32_boxOk 2 ⟨6081, 6337, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_123 :
    ltS32_boxOk 2 ⟨6337, 6593, 256, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_124 :
    ltS32_boxOk 2 ⟨6593, 6849, 256, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_125 :
    ltS32_boxOk 2 ⟨6849, 7105, 256, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_126 :
    ltS32_boxOk 2 ⟨7105, 7361, 256, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_127 :
    ltS32_boxOk 2 ⟨7361, 7617, 256, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_128 :
    ltS32_boxOk 2 ⟨7617, 8129, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_129 :
    ltS32_boxOk 2 ⟨8129, 8641, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_130 :
    ltS32_boxOk 2 ⟨8641, 9153, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_131 :
    ltS32_boxOk 2 ⟨9153, 9665, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_132 :
    ltS32_boxOk 2 ⟨9665, 10177, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_133 :
    ltS32_boxOk 2 ⟨10177, 10689, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_134 :
    ltS32_boxOk 2 ⟨10689, 11201, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_135 :
    ltS32_boxOk 2 ⟨11201, 11713, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_136 :
    ltS32_boxOk 2 ⟨11713, 12225, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_137 :
    ltS32_boxOk 2 ⟨12225, 12737, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_138 :
    ltS32_boxOk 2 ⟨12737, 13249, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_139 :
    ltS32_boxOk 2 ⟨13249, 13761, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_140 :
    ltS32_boxOk 2 ⟨13761, 14273, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_141 :
    ltS32_boxOk 2 ⟨14273, 15297, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_142 :
    ltS32_boxOk 2 ⟨15297, 16321, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_143 :
    ltS32_boxOk 2 ⟨16321, 17345, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_144 :
    ltS32_boxOk 2 ⟨17345, 18432, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      2 72 1
      1493 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      2 72 1
      3 1 (ltS32_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_59 <|
  hr
private theorem ltS32_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      2 72 1
      5569 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      2 72 1
      1493 256 (ltS32_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_119 <|
  hr
private theorem ltS32_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      2 72 1
      5569 256 ltS32_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp2_144 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS32_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      2 72 1
      3 1 ltS32_sp2_boxes = true :=
  ltS32_sp2_ok_s0 <|
  ltS32_sp2_ok_s1 <|
  ltS32_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
