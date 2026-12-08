/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1aCore

/-!
# Single-Correlator Spinning Continuum Chunk 0 for `[0.5177, 0.51805] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `top_1a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1a_sp2_0 :
    top_1a_boxOk 2 ⟨768, 769, 256, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_1 :
    top_1a_boxOk 2 ⟨769, 771, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_2 :
    top_1a_boxOk 2 ⟨771, 775, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_3 :
    top_1a_boxOk 2 ⟨775, 783, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_4 :
    top_1a_boxOk 2 ⟨783, 799, 256, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_5 :
    top_1a_boxOk 2 ⟨799, 815, 256, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_6 :
    top_1a_boxOk 2 ⟨815, 831, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_7 :
    top_1a_boxOk 2 ⟨831, 847, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_8 :
    top_1a_boxOk 2 ⟨847, 863, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_9 :
    top_1a_boxOk 2 ⟨863, 879, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_10 :
    top_1a_boxOk 2 ⟨879, 895, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_11 :
    top_1a_boxOk 2 ⟨895, 911, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_12 :
    top_1a_boxOk 2 ⟨911, 927, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_13 :
    top_1a_boxOk 2 ⟨927, 943, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_14 :
    top_1a_boxOk 2 ⟨943, 959, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_15 :
    top_1a_boxOk 2 ⟨959, 975, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_16 :
    top_1a_boxOk 2 ⟨975, 991, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_17 :
    top_1a_boxOk 2 ⟨991, 1007, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_18 :
    top_1a_boxOk 2 ⟨1007, 1023, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_19 :
    top_1a_boxOk 2 ⟨1023, 1039, 256, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_20 :
    top_1a_boxOk 2 ⟨1039, 1055, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_21 :
    top_1a_boxOk 2 ⟨1055, 1071, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_22 :
    top_1a_boxOk 2 ⟨1071, 1087, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_23 :
    top_1a_boxOk 2 ⟨1087, 1103, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_24 :
    top_1a_boxOk 2 ⟨1103, 1119, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_25 :
    top_1a_boxOk 2 ⟨1119, 1135, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_26 :
    top_1a_boxOk 2 ⟨1135, 1143, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_27 :
    top_1a_boxOk 2 ⟨1143, 1151, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_28 :
    top_1a_boxOk 2 ⟨1151, 1159, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_29 :
    top_1a_boxOk 2 ⟨1159, 1167, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_30 :
    top_1a_boxOk 2 ⟨1167, 1175, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_31 :
    top_1a_boxOk 2 ⟨1175, 1183, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_32 :
    top_1a_boxOk 2 ⟨1183, 1191, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_33 :
    top_1a_boxOk 2 ⟨1191, 1199, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_34 :
    top_1a_boxOk 2 ⟨1199, 1207, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_35 :
    top_1a_boxOk 2 ⟨1207, 1215, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_36 :
    top_1a_boxOk 2 ⟨1215, 1223, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_37 :
    top_1a_boxOk 2 ⟨1223, 1227, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_38 :
    top_1a_boxOk 2 ⟨1227, 1231, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_39 :
    top_1a_boxOk 2 ⟨1231, 1235, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_40 :
    top_1a_boxOk 2 ⟨1235, 1239, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_41 :
    top_1a_boxOk 2 ⟨1239, 1243, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_42 :
    top_1a_boxOk 2 ⟨1243, 1247, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_43 :
    top_1a_boxOk 2 ⟨1247, 1251, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_44 :
    top_1a_boxOk 2 ⟨1251, 1255, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_45 :
    top_1a_boxOk 2 ⟨1255, 1259, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_46 :
    top_1a_boxOk 2 ⟨1259, 1263, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_47 :
    top_1a_boxOk 2 ⟨1263, 1265, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_48 :
    top_1a_boxOk 2 ⟨1265, 1267, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_49 :
    top_1a_boxOk 2 ⟨1267, 1269, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_50 :
    top_1a_boxOk 2 ⟨1269, 1271, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_51 :
    top_1a_boxOk 2 ⟨1271, 1273, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_52 :
    top_1a_boxOk 2 ⟨1273, 1275, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_53 :
    top_1a_boxOk 2 ⟨1275, 1277, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_54 :
    top_1a_boxOk 2 ⟨1277, 1279, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_55 :
    top_1a_boxOk 2 ⟨1279, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_56 :
    top_1a_boxOk 2 ⟨1281, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_57 :
    top_1a_boxOk 2 ⟨1283, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_58 :
    top_1a_boxOk 2 ⟨1285, 1287, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_59 :
    top_1a_boxOk 2 ⟨1287, 1291, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_60 :
    top_1a_boxOk 2 ⟨1291, 1295, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_61 :
    top_1a_boxOk 2 ⟨1295, 1299, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_62 :
    top_1a_boxOk 2 ⟨1299, 1303, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_63 :
    top_1a_boxOk 2 ⟨1303, 1307, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_64 :
    top_1a_boxOk 2 ⟨1307, 1311, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_65 :
    top_1a_boxOk 2 ⟨1311, 1315, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_66 :
    top_1a_boxOk 2 ⟨1315, 1319, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_67 :
    top_1a_boxOk 2 ⟨1319, 1323, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_68 :
    top_1a_boxOk 2 ⟨1323, 1331, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_69 :
    top_1a_boxOk 2 ⟨1331, 1339, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_70 :
    top_1a_boxOk 2 ⟨1339, 1347, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_71 :
    top_1a_boxOk 2 ⟨1347, 1355, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_72 :
    top_1a_boxOk 2 ⟨1355, 1363, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_73 :
    top_1a_boxOk 2 ⟨1363, 1371, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_74 :
    top_1a_boxOk 2 ⟨1371, 1379, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_75 :
    top_1a_boxOk 2 ⟨1379, 1387, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_76 :
    top_1a_boxOk 2 ⟨1387, 1395, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_77 :
    top_1a_boxOk 2 ⟨1395, 1403, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_78 :
    top_1a_boxOk 2 ⟨1403, 1411, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_79 :
    top_1a_boxOk 2 ⟨1411, 1419, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_80 :
    top_1a_boxOk 2 ⟨1419, 1427, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_81 :
    top_1a_boxOk 2 ⟨1427, 1443, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_82 :
    top_1a_boxOk 2 ⟨1443, 1459, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_83 :
    top_1a_boxOk 2 ⟨1459, 1475, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_84 :
    top_1a_boxOk 2 ⟨1475, 1491, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_85 :
    top_1a_boxOk 2 ⟨1491, 1507, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_86 :
    top_1a_boxOk 2 ⟨1507, 1523, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_87 :
    top_1a_boxOk 2 ⟨1523, 1539, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_88 :
    top_1a_boxOk 2 ⟨1539, 1555, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_89 :
    top_1a_boxOk 2 ⟨1555, 1571, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_90 :
    top_1a_boxOk 2 ⟨1571, 1587, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_91 :
    top_1a_boxOk 2 ⟨1587, 1603, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_92 :
    top_1a_boxOk 2 ⟨1603, 1619, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_93 :
    top_1a_boxOk 2 ⟨1619, 1635, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_94 :
    top_1a_boxOk 2 ⟨1635, 1651, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_95 :
    top_1a_boxOk 2 ⟨1651, 1667, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_96 :
    top_1a_boxOk 2 ⟨1667, 1683, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_97 :
    top_1a_boxOk 2 ⟨1683, 1699, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_98 :
    top_1a_boxOk 2 ⟨1699, 1715, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_99 :
    top_1a_boxOk 2 ⟨1715, 1731, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_100 :
    top_1a_boxOk 2 ⟨1731, 1747, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_101 :
    top_1a_boxOk 2 ⟨1747, 1763, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_102 :
    top_1a_boxOk 2 ⟨1763, 1779, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_103 :
    top_1a_boxOk 2 ⟨1779, 1795, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_104 :
    top_1a_boxOk 2 ⟨1795, 1811, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_105 :
    top_1a_boxOk 2 ⟨1811, 1827, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_106 :
    top_1a_boxOk 2 ⟨1827, 1843, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_107 :
    top_1a_boxOk 2 ⟨1843, 1875, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_108 :
    top_1a_boxOk 2 ⟨1875, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_109 :
    top_1a_boxOk 2 ⟨1907, 1939, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_110 :
    top_1a_boxOk 2 ⟨1939, 1971, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_111 :
    top_1a_boxOk 2 ⟨1971, 2003, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_112 :
    top_1a_boxOk 2 ⟨2003, 2035, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_113 :
    top_1a_boxOk 2 ⟨2035, 2067, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_114 :
    top_1a_boxOk 2 ⟨2067, 2099, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_115 :
    top_1a_boxOk 2 ⟨2099, 2131, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_116 :
    top_1a_boxOk 2 ⟨2131, 2163, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_117 :
    top_1a_boxOk 2 ⟨2163, 2195, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_118 :
    top_1a_boxOk 2 ⟨2195, 2227, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_119 :
    top_1a_boxOk 2 ⟨2227, 2259, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_120 :
    top_1a_boxOk 2 ⟨2259, 2291, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_121 :
    top_1a_boxOk 2 ⟨2291, 2323, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_122 :
    top_1a_boxOk 2 ⟨2323, 2355, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_123 :
    top_1a_boxOk 2 ⟨2355, 2387, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_124 :
    top_1a_boxOk 2 ⟨2387, 2419, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_125 :
    top_1a_boxOk 2 ⟨2419, 2451, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_126 :
    top_1a_boxOk 2 ⟨2451, 2483, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_127 :
    top_1a_boxOk 2 ⟨2483, 2515, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_128 :
    top_1a_boxOk 2 ⟨2515, 2547, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_129 :
    top_1a_boxOk 2 ⟨2547, 2579, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_130 :
    top_1a_boxOk 2 ⟨2579, 2611, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_131 :
    top_1a_boxOk 2 ⟨2611, 2643, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_132 :
    top_1a_boxOk 2 ⟨2643, 2675, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_133 :
    top_1a_boxOk 2 ⟨2675, 2739, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_134 :
    top_1a_boxOk 2 ⟨2739, 2803, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_135 :
    top_1a_boxOk 2 ⟨2803, 2867, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_136 :
    top_1a_boxOk 2 ⟨2867, 2931, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_137 :
    top_1a_boxOk 2 ⟨2931, 2995, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_138 :
    top_1a_boxOk 2 ⟨2995, 3059, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_139 :
    top_1a_boxOk 2 ⟨3059, 3123, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_140 :
    top_1a_boxOk 2 ⟨3123, 3187, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_141 :
    top_1a_boxOk 2 ⟨3187, 3251, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_142 :
    top_1a_boxOk 2 ⟨3251, 3315, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_143 :
    top_1a_boxOk 2 ⟨3315, 3379, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_144 :
    top_1a_boxOk 2 ⟨3379, 3443, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_145 :
    top_1a_boxOk 2 ⟨3443, 3507, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_146 :
    top_1a_boxOk 2 ⟨3507, 3571, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_147 :
    top_1a_boxOk 2 ⟨3571, 3635, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_148 :
    top_1a_boxOk 2 ⟨3635, 3699, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_149 :
    top_1a_boxOk 2 ⟨3699, 3763, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_150 :
    top_1a_boxOk 2 ⟨3763, 3891, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_151 :
    top_1a_boxOk 2 ⟨3891, 4019, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_152 :
    top_1a_boxOk 2 ⟨4019, 4147, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_153 :
    top_1a_boxOk 2 ⟨4147, 4275, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_154 :
    top_1a_boxOk 2 ⟨4275, 4403, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_155 :
    top_1a_boxOk 2 ⟨4403, 4531, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_156 :
    top_1a_boxOk 2 ⟨4531, 4659, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_157 :
    top_1a_boxOk 2 ⟨4659, 4787, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_158 :
    top_1a_boxOk 2 ⟨4787, 4915, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_159 :
    top_1a_boxOk 2 ⟨4915, 5043, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_160 :
    top_1a_boxOk 2 ⟨5043, 5171, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_161 :
    top_1a_boxOk 2 ⟨5171, 5299, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_162 :
    top_1a_boxOk 2 ⟨5299, 5427, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_163 :
    top_1a_boxOk 2 ⟨5427, 5555, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_164 :
    top_1a_boxOk 2 ⟨5555, 5683, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_165 :
    top_1a_boxOk 2 ⟨5683, 5939, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_166 :
    top_1a_boxOk 2 ⟨5939, 6195, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_167 :
    top_1a_boxOk 2 ⟨6195, 6451, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_168 :
    top_1a_boxOk 2 ⟨6451, 6707, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_169 :
    top_1a_boxOk 2 ⟨6707, 6963, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_170 :
    top_1a_boxOk 2 ⟨6963, 7219, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_171 :
    top_1a_boxOk 2 ⟨7219, 7475, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_172 :
    top_1a_boxOk 2 ⟨7475, 7731, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_173 :
    top_1a_boxOk 2 ⟨7731, 7987, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_174 :
    top_1a_boxOk 2 ⟨7987, 8243, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_175 :
    top_1a_boxOk 2 ⟨8243, 8499, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_176 :
    top_1a_boxOk 2 ⟨8499, 8755, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_177 :
    top_1a_boxOk 2 ⟨8755, 9011, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_178 :
    top_1a_boxOk 2 ⟨9011, 9523, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_179 :
    top_1a_boxOk 2 ⟨9523, 10035, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_180 :
    top_1a_boxOk 2 ⟨10035, 10547, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_181 :
    top_1a_boxOk 2 ⟨10547, 11059, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_182 :
    top_1a_boxOk 2 ⟨11059, 11571, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_183 :
    top_1a_boxOk 2 ⟨11571, 12083, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_184 :
    top_1a_boxOk 2 ⟨12083, 12595, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_185 :
    top_1a_boxOk 2 ⟨12595, 13107, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_186 :
    top_1a_boxOk 2 ⟨13107, 13619, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_187 :
    top_1a_boxOk 2 ⟨13619, 14131, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_188 :
    top_1a_boxOk 2 ⟨14131, 14643, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_189 :
    top_1a_boxOk 2 ⟨14643, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      1291 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      3 1 (top_1a_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_59 <|
  hr
private theorem top_1a_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      2259 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      1291 256 (top_1a_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_119 <|
  hr
private theorem top_1a_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      10035 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      2259 256 (top_1a_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_179 <|
  hr
private theorem top_1a_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      10035 256 top_1a_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp2_189 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1a_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      2 60 1
      3 1 top_1a_sp2_boxes = true :=
  top_1a_sp2_ok_s0 <|
  top_1a_sp2_ok_s1 <|
  top_1a_sp2_ok_s2 <|
  top_1a_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
