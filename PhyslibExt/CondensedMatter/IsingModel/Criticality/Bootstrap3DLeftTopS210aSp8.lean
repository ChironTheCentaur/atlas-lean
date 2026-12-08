/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 8 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp18_0 :
    ltS210a_boxOk 18 ⟨1216, 1217, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_1 :
    ltS210a_boxOk 18 ⟨1217, 1218, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_2 :
    ltS210a_boxOk 18 ⟨1218, 1219, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_3 :
    ltS210a_boxOk 18 ⟨1219, 1220, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_4 :
    ltS210a_boxOk 18 ⟨1220, 1221, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_5 :
    ltS210a_boxOk 18 ⟨1221, 1223, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_6 :
    ltS210a_boxOk 18 ⟨1223, 1225, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_7 :
    ltS210a_boxOk 18 ⟨1225, 1227, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_8 :
    ltS210a_boxOk 18 ⟨1227, 1229, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_9 :
    ltS210a_boxOk 18 ⟨1229, 1231, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_10 :
    ltS210a_boxOk 18 ⟨1231, 1233, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_11 :
    ltS210a_boxOk 18 ⟨1233, 1235, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_12 :
    ltS210a_boxOk 18 ⟨1235, 1237, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_13 :
    ltS210a_boxOk 18 ⟨1237, 1239, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_14 :
    ltS210a_boxOk 18 ⟨1239, 1241, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_15 :
    ltS210a_boxOk 18 ⟨1241, 1243, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_16 :
    ltS210a_boxOk 18 ⟨1243, 1245, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_17 :
    ltS210a_boxOk 18 ⟨1245, 1247, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_18 :
    ltS210a_boxOk 18 ⟨1247, 1249, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_19 :
    ltS210a_boxOk 18 ⟨1249, 1251, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_20 :
    ltS210a_boxOk 18 ⟨1251, 1253, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_21 :
    ltS210a_boxOk 18 ⟨1253, 1255, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_22 :
    ltS210a_boxOk 18 ⟨1255, 1259, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_23 :
    ltS210a_boxOk 18 ⟨1259, 1263, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_24 :
    ltS210a_boxOk 18 ⟨1263, 1267, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_25 :
    ltS210a_boxOk 18 ⟨1267, 1271, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_26 :
    ltS210a_boxOk 18 ⟨1271, 1275, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_27 :
    ltS210a_boxOk 18 ⟨1275, 1279, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_28 :
    ltS210a_boxOk 18 ⟨1279, 1283, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_29 :
    ltS210a_boxOk 18 ⟨1283, 1287, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_30 :
    ltS210a_boxOk 18 ⟨1287, 1291, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_31 :
    ltS210a_boxOk 18 ⟨1291, 1295, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_32 :
    ltS210a_boxOk 18 ⟨1295, 1299, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_33 :
    ltS210a_boxOk 18 ⟨1299, 1303, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_34 :
    ltS210a_boxOk 18 ⟨1303, 1307, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_35 :
    ltS210a_boxOk 18 ⟨1307, 1311, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_36 :
    ltS210a_boxOk 18 ⟨1311, 1315, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_37 :
    ltS210a_boxOk 18 ⟨1315, 1319, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_38 :
    ltS210a_boxOk 18 ⟨1319, 1323, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_39 :
    ltS210a_boxOk 18 ⟨1323, 1327, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_40 :
    ltS210a_boxOk 18 ⟨1327, 1331, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_41 :
    ltS210a_boxOk 18 ⟨1331, 1335, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_42 :
    ltS210a_boxOk 18 ⟨1335, 1339, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_43 :
    ltS210a_boxOk 18 ⟨1339, 1343, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_44 :
    ltS210a_boxOk 18 ⟨1343, 1347, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_45 :
    ltS210a_boxOk 18 ⟨1347, 1351, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_46 :
    ltS210a_boxOk 18 ⟨1351, 1355, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_47 :
    ltS210a_boxOk 18 ⟨1355, 1359, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_48 :
    ltS210a_boxOk 18 ⟨1359, 1363, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_49 :
    ltS210a_boxOk 18 ⟨1363, 1367, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_50 :
    ltS210a_boxOk 18 ⟨1367, 1371, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_51 :
    ltS210a_boxOk 18 ⟨1371, 1375, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_52 :
    ltS210a_boxOk 18 ⟨1375, 1379, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_53 :
    ltS210a_boxOk 18 ⟨1379, 1383, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_54 :
    ltS210a_boxOk 18 ⟨1383, 1387, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_55 :
    ltS210a_boxOk 18 ⟨1387, 1391, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_56 :
    ltS210a_boxOk 18 ⟨1391, 1395, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_57 :
    ltS210a_boxOk 18 ⟨1395, 1399, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_58 :
    ltS210a_boxOk 18 ⟨1399, 1407, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_59 :
    ltS210a_boxOk 18 ⟨1407, 1415, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_60 :
    ltS210a_boxOk 18 ⟨1415, 1423, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_61 :
    ltS210a_boxOk 18 ⟨1423, 1431, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_62 :
    ltS210a_boxOk 18 ⟨1431, 1439, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_63 :
    ltS210a_boxOk 18 ⟨1439, 1447, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_64 :
    ltS210a_boxOk 18 ⟨1447, 1455, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_65 :
    ltS210a_boxOk 18 ⟨1455, 1463, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_66 :
    ltS210a_boxOk 18 ⟨1463, 1471, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_67 :
    ltS210a_boxOk 18 ⟨1471, 1479, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_68 :
    ltS210a_boxOk 18 ⟨1479, 1487, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_69 :
    ltS210a_boxOk 18 ⟨1487, 1495, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_70 :
    ltS210a_boxOk 18 ⟨1495, 1503, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_71 :
    ltS210a_boxOk 18 ⟨1503, 1511, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_72 :
    ltS210a_boxOk 18 ⟨1511, 1519, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_73 :
    ltS210a_boxOk 18 ⟨1519, 1527, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_74 :
    ltS210a_boxOk 18 ⟨1527, 1535, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_75 :
    ltS210a_boxOk 18 ⟨1535, 1543, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_76 :
    ltS210a_boxOk 18 ⟨1543, 1551, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_77 :
    ltS210a_boxOk 18 ⟨1551, 1559, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_78 :
    ltS210a_boxOk 18 ⟨1559, 1567, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_79 :
    ltS210a_boxOk 18 ⟨1567, 1575, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_80 :
    ltS210a_boxOk 18 ⟨1575, 1583, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_81 :
    ltS210a_boxOk 18 ⟨1583, 1591, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_82 :
    ltS210a_boxOk 18 ⟨1591, 1599, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_83 :
    ltS210a_boxOk 18 ⟨1599, 1607, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_84 :
    ltS210a_boxOk 18 ⟨1607, 1615, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_85 :
    ltS210a_boxOk 18 ⟨1615, 1623, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_86 :
    ltS210a_boxOk 18 ⟨1623, 1639, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_87 :
    ltS210a_boxOk 18 ⟨1639, 1655, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_88 :
    ltS210a_boxOk 18 ⟨1655, 1671, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_89 :
    ltS210a_boxOk 18 ⟨1671, 1687, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_90 :
    ltS210a_boxOk 18 ⟨1687, 1703, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_91 :
    ltS210a_boxOk 18 ⟨1703, 1719, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_92 :
    ltS210a_boxOk 18 ⟨1719, 1735, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_93 :
    ltS210a_boxOk 18 ⟨1735, 1751, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_94 :
    ltS210a_boxOk 18 ⟨1751, 1767, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_95 :
    ltS210a_boxOk 18 ⟨1767, 1783, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_96 :
    ltS210a_boxOk 18 ⟨1783, 1799, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_97 :
    ltS210a_boxOk 18 ⟨1799, 1815, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_98 :
    ltS210a_boxOk 18 ⟨1815, 1831, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_99 :
    ltS210a_boxOk 18 ⟨1831, 1847, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_100 :
    ltS210a_boxOk 18 ⟨1847, 1863, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_101 :
    ltS210a_boxOk 18 ⟨1863, 1879, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_102 :
    ltS210a_boxOk 18 ⟨1879, 1895, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_103 :
    ltS210a_boxOk 18 ⟨1895, 1911, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_104 :
    ltS210a_boxOk 18 ⟨1911, 1927, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_105 :
    ltS210a_boxOk 18 ⟨1927, 1943, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_106 :
    ltS210a_boxOk 18 ⟨1943, 1959, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_107 :
    ltS210a_boxOk 18 ⟨1959, 1975, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_108 :
    ltS210a_boxOk 18 ⟨1975, 1991, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_109 :
    ltS210a_boxOk 18 ⟨1991, 2023, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_110 :
    ltS210a_boxOk 18 ⟨2023, 2055, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_111 :
    ltS210a_boxOk 18 ⟨2055, 2087, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_112 :
    ltS210a_boxOk 18 ⟨2087, 2119, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_113 :
    ltS210a_boxOk 18 ⟨2119, 2151, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_114 :
    ltS210a_boxOk 18 ⟨2151, 2183, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_115 :
    ltS210a_boxOk 18 ⟨2183, 2215, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_116 :
    ltS210a_boxOk 18 ⟨2215, 2247, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_117 :
    ltS210a_boxOk 18 ⟨2247, 2279, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_118 :
    ltS210a_boxOk 18 ⟨2279, 2311, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_119 :
    ltS210a_boxOk 18 ⟨2311, 2343, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_120 :
    ltS210a_boxOk 18 ⟨2343, 2375, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_121 :
    ltS210a_boxOk 18 ⟨2375, 2407, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_122 :
    ltS210a_boxOk 18 ⟨2407, 2439, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_123 :
    ltS210a_boxOk 18 ⟨2439, 2471, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_124 :
    ltS210a_boxOk 18 ⟨2471, 2503, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_125 :
    ltS210a_boxOk 18 ⟨2503, 2535, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_126 :
    ltS210a_boxOk 18 ⟨2535, 2567, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_127 :
    ltS210a_boxOk 18 ⟨2567, 2599, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_128 :
    ltS210a_boxOk 18 ⟨2599, 2631, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_129 :
    ltS210a_boxOk 18 ⟨2631, 2695, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_130 :
    ltS210a_boxOk 18 ⟨2695, 2759, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_131 :
    ltS210a_boxOk 18 ⟨2759, 2823, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_132 :
    ltS210a_boxOk 18 ⟨2823, 2887, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_133 :
    ltS210a_boxOk 18 ⟨2887, 2951, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_134 :
    ltS210a_boxOk 18 ⟨2951, 3015, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_135 :
    ltS210a_boxOk 18 ⟨3015, 3079, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_136 :
    ltS210a_boxOk 18 ⟨3079, 3143, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_137 :
    ltS210a_boxOk 18 ⟨3143, 3207, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_138 :
    ltS210a_boxOk 18 ⟨3207, 3271, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_139 :
    ltS210a_boxOk 18 ⟨3271, 3335, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_140 :
    ltS210a_boxOk 18 ⟨3335, 3399, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_141 :
    ltS210a_boxOk 18 ⟨3399, 3463, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_142 :
    ltS210a_boxOk 18 ⟨3463, 3527, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_143 :
    ltS210a_boxOk 18 ⟨3527, 3591, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_144 :
    ltS210a_boxOk 18 ⟨3591, 3655, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_145 :
    ltS210a_boxOk 18 ⟨3655, 3719, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_146 :
    ltS210a_boxOk 18 ⟨7438, 7559, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_147 :
    ltS210a_boxOk 18 ⟨7559, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp18_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      18 60 1
      1415 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      18 60 1
      19 1 (ltS210a_sp18_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_59 <|
  hr
private theorem ltS210a_sp18_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      18 60 1
      2343 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      18 60 1
      1415 64 (ltS210a_sp18_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_119 <|
  hr
private theorem ltS210a_sp18_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      18 60 1
      2343 64 ltS210a_sp18_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp18_147 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      18 60 1
      19 1 ltS210a_sp18_boxes = true :=
  ltS210a_sp18_ok_s0 <|
  ltS210a_sp18_ok_s1 <|
  ltS210a_sp18_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
