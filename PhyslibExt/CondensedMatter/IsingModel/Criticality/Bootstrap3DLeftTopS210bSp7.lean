/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 7 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp16_0 :
    ltS210b_boxOk 16 ⟨2176, 2177, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_1 :
    ltS210b_boxOk 16 ⟨2177, 2178, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_2 :
    ltS210b_boxOk 16 ⟨1089, 1090, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_3 :
    ltS210b_boxOk 16 ⟨1090, 1091, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_4 :
    ltS210b_boxOk 16 ⟨1091, 1092, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_5 :
    ltS210b_boxOk 16 ⟨1092, 1093, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_6 :
    ltS210b_boxOk 16 ⟨1093, 1094, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_7 :
    ltS210b_boxOk 16 ⟨1094, 1095, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_8 :
    ltS210b_boxOk 16 ⟨1095, 1097, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_9 :
    ltS210b_boxOk 16 ⟨1097, 1099, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_10 :
    ltS210b_boxOk 16 ⟨1099, 1101, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_11 :
    ltS210b_boxOk 16 ⟨1101, 1103, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_12 :
    ltS210b_boxOk 16 ⟨1103, 1105, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_13 :
    ltS210b_boxOk 16 ⟨1105, 1107, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_14 :
    ltS210b_boxOk 16 ⟨1107, 1109, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_15 :
    ltS210b_boxOk 16 ⟨1109, 1111, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_16 :
    ltS210b_boxOk 16 ⟨1111, 1113, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_17 :
    ltS210b_boxOk 16 ⟨1113, 1115, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_18 :
    ltS210b_boxOk 16 ⟨1115, 1117, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_19 :
    ltS210b_boxOk 16 ⟨1117, 1119, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_20 :
    ltS210b_boxOk 16 ⟨1119, 1121, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_21 :
    ltS210b_boxOk 16 ⟨1121, 1123, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_22 :
    ltS210b_boxOk 16 ⟨1123, 1125, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_23 :
    ltS210b_boxOk 16 ⟨1125, 1127, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_24 :
    ltS210b_boxOk 16 ⟨1127, 1129, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_25 :
    ltS210b_boxOk 16 ⟨1129, 1131, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_26 :
    ltS210b_boxOk 16 ⟨1131, 1133, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_27 :
    ltS210b_boxOk 16 ⟨1133, 1135, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_28 :
    ltS210b_boxOk 16 ⟨1135, 1137, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_29 :
    ltS210b_boxOk 16 ⟨1137, 1139, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_30 :
    ltS210b_boxOk 16 ⟨1139, 1141, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_31 :
    ltS210b_boxOk 16 ⟨1141, 1143, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_32 :
    ltS210b_boxOk 16 ⟨1143, 1145, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_33 :
    ltS210b_boxOk 16 ⟨1145, 1149, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_34 :
    ltS210b_boxOk 16 ⟨1149, 1153, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_35 :
    ltS210b_boxOk 16 ⟨1153, 1157, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_36 :
    ltS210b_boxOk 16 ⟨1157, 1161, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_37 :
    ltS210b_boxOk 16 ⟨1161, 1165, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_38 :
    ltS210b_boxOk 16 ⟨1165, 1169, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_39 :
    ltS210b_boxOk 16 ⟨1169, 1173, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_40 :
    ltS210b_boxOk 16 ⟨1173, 1177, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_41 :
    ltS210b_boxOk 16 ⟨1177, 1181, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_42 :
    ltS210b_boxOk 16 ⟨1181, 1185, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_43 :
    ltS210b_boxOk 16 ⟨1185, 1189, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_44 :
    ltS210b_boxOk 16 ⟨1189, 1193, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_45 :
    ltS210b_boxOk 16 ⟨1193, 1197, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_46 :
    ltS210b_boxOk 16 ⟨1197, 1201, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_47 :
    ltS210b_boxOk 16 ⟨1201, 1205, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_48 :
    ltS210b_boxOk 16 ⟨1205, 1209, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_49 :
    ltS210b_boxOk 16 ⟨1209, 1213, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_50 :
    ltS210b_boxOk 16 ⟨1213, 1217, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_51 :
    ltS210b_boxOk 16 ⟨1217, 1221, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_52 :
    ltS210b_boxOk 16 ⟨1221, 1225, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_53 :
    ltS210b_boxOk 16 ⟨1225, 1229, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_54 :
    ltS210b_boxOk 16 ⟨1229, 1233, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_55 :
    ltS210b_boxOk 16 ⟨1233, 1237, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_56 :
    ltS210b_boxOk 16 ⟨1237, 1241, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_57 :
    ltS210b_boxOk 16 ⟨1241, 1245, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_58 :
    ltS210b_boxOk 16 ⟨1245, 1249, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_59 :
    ltS210b_boxOk 16 ⟨1249, 1253, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_60 :
    ltS210b_boxOk 16 ⟨1253, 1257, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_61 :
    ltS210b_boxOk 16 ⟨1257, 1261, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_62 :
    ltS210b_boxOk 16 ⟨1261, 1265, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_63 :
    ltS210b_boxOk 16 ⟨1265, 1269, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_64 :
    ltS210b_boxOk 16 ⟨1269, 1273, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_65 :
    ltS210b_boxOk 16 ⟨1273, 1277, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_66 :
    ltS210b_boxOk 16 ⟨1277, 1281, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_67 :
    ltS210b_boxOk 16 ⟨1281, 1285, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_68 :
    ltS210b_boxOk 16 ⟨1285, 1289, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_69 :
    ltS210b_boxOk 16 ⟨1289, 1293, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_70 :
    ltS210b_boxOk 16 ⟨1293, 1297, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_71 :
    ltS210b_boxOk 16 ⟨1297, 1305, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_72 :
    ltS210b_boxOk 16 ⟨1305, 1313, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_73 :
    ltS210b_boxOk 16 ⟨1313, 1321, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_74 :
    ltS210b_boxOk 16 ⟨1321, 1329, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_75 :
    ltS210b_boxOk 16 ⟨1329, 1337, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_76 :
    ltS210b_boxOk 16 ⟨1337, 1345, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_77 :
    ltS210b_boxOk 16 ⟨1345, 1353, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_78 :
    ltS210b_boxOk 16 ⟨1353, 1361, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_79 :
    ltS210b_boxOk 16 ⟨1361, 1369, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_80 :
    ltS210b_boxOk 16 ⟨1369, 1377, 64, 20, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_81 :
    ltS210b_boxOk 16 ⟨1377, 1385, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_82 :
    ltS210b_boxOk 16 ⟨1385, 1393, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_83 :
    ltS210b_boxOk 16 ⟨1393, 1401, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_84 :
    ltS210b_boxOk 16 ⟨1401, 1409, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_85 :
    ltS210b_boxOk 16 ⟨1409, 1417, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_86 :
    ltS210b_boxOk 16 ⟨1417, 1425, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_87 :
    ltS210b_boxOk 16 ⟨1425, 1433, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_88 :
    ltS210b_boxOk 16 ⟨1433, 1441, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_89 :
    ltS210b_boxOk 16 ⟨1441, 1449, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_90 :
    ltS210b_boxOk 16 ⟨1449, 1457, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_91 :
    ltS210b_boxOk 16 ⟨1457, 1465, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_92 :
    ltS210b_boxOk 16 ⟨1465, 1473, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_93 :
    ltS210b_boxOk 16 ⟨1473, 1481, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_94 :
    ltS210b_boxOk 16 ⟨1481, 1489, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_95 :
    ltS210b_boxOk 16 ⟨1489, 1497, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_96 :
    ltS210b_boxOk 16 ⟨1497, 1505, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_97 :
    ltS210b_boxOk 16 ⟨1505, 1513, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_98 :
    ltS210b_boxOk 16 ⟨1513, 1521, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_99 :
    ltS210b_boxOk 16 ⟨1521, 1537, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_100 :
    ltS210b_boxOk 16 ⟨1537, 1553, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_101 :
    ltS210b_boxOk 16 ⟨1553, 1569, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_102 :
    ltS210b_boxOk 16 ⟨1569, 1585, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_103 :
    ltS210b_boxOk 16 ⟨1585, 1601, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_104 :
    ltS210b_boxOk 16 ⟨1601, 1617, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_105 :
    ltS210b_boxOk 16 ⟨1617, 1633, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_106 :
    ltS210b_boxOk 16 ⟨1633, 1649, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_107 :
    ltS210b_boxOk 16 ⟨1649, 1665, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_108 :
    ltS210b_boxOk 16 ⟨1665, 1681, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_109 :
    ltS210b_boxOk 16 ⟨1681, 1697, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_110 :
    ltS210b_boxOk 16 ⟨1697, 1713, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_111 :
    ltS210b_boxOk 16 ⟨1713, 1729, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_112 :
    ltS210b_boxOk 16 ⟨1729, 1745, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_113 :
    ltS210b_boxOk 16 ⟨1745, 1761, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_114 :
    ltS210b_boxOk 16 ⟨1761, 1777, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_115 :
    ltS210b_boxOk 16 ⟨1777, 1793, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_116 :
    ltS210b_boxOk 16 ⟨1793, 1809, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_117 :
    ltS210b_boxOk 16 ⟨1809, 1825, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_118 :
    ltS210b_boxOk 16 ⟨1825, 1841, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_119 :
    ltS210b_boxOk 16 ⟨1841, 1857, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_120 :
    ltS210b_boxOk 16 ⟨1857, 1873, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_121 :
    ltS210b_boxOk 16 ⟨1873, 1889, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_122 :
    ltS210b_boxOk 16 ⟨1889, 1921, 64, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_123 :
    ltS210b_boxOk 16 ⟨1921, 1953, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_124 :
    ltS210b_boxOk 16 ⟨1953, 1985, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_125 :
    ltS210b_boxOk 16 ⟨1985, 2017, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_126 :
    ltS210b_boxOk 16 ⟨2017, 2049, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_127 :
    ltS210b_boxOk 16 ⟨2049, 2081, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_128 :
    ltS210b_boxOk 16 ⟨2081, 2113, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_129 :
    ltS210b_boxOk 16 ⟨2113, 2145, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_130 :
    ltS210b_boxOk 16 ⟨2145, 2177, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_131 :
    ltS210b_boxOk 16 ⟨2177, 2209, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_132 :
    ltS210b_boxOk 16 ⟨2209, 2241, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_133 :
    ltS210b_boxOk 16 ⟨2241, 2273, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_134 :
    ltS210b_boxOk 16 ⟨2273, 2305, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_135 :
    ltS210b_boxOk 16 ⟨2305, 2337, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_136 :
    ltS210b_boxOk 16 ⟨2337, 2369, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_137 :
    ltS210b_boxOk 16 ⟨2369, 2401, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_138 :
    ltS210b_boxOk 16 ⟨2401, 2433, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_139 :
    ltS210b_boxOk 16 ⟨2433, 2465, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_140 :
    ltS210b_boxOk 16 ⟨2465, 2497, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_141 :
    ltS210b_boxOk 16 ⟨2497, 2529, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_142 :
    ltS210b_boxOk 16 ⟨2529, 2593, 64, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_143 :
    ltS210b_boxOk 16 ⟨2593, 2657, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_144 :
    ltS210b_boxOk 16 ⟨2657, 2721, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_145 :
    ltS210b_boxOk 16 ⟨2721, 2785, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_146 :
    ltS210b_boxOk 16 ⟨2785, 2849, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_147 :
    ltS210b_boxOk 16 ⟨2849, 2913, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_148 :
    ltS210b_boxOk 16 ⟨2913, 2977, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_149 :
    ltS210b_boxOk 16 ⟨2977, 3041, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_150 :
    ltS210b_boxOk 16 ⟨3041, 3105, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_151 :
    ltS210b_boxOk 16 ⟨3105, 3169, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_152 :
    ltS210b_boxOk 16 ⟨3169, 3233, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_153 :
    ltS210b_boxOk 16 ⟨3233, 3297, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_154 :
    ltS210b_boxOk 16 ⟨3297, 3361, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_155 :
    ltS210b_boxOk 16 ⟨3361, 3425, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_156 :
    ltS210b_boxOk 16 ⟨3425, 3489, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_157 :
    ltS210b_boxOk 16 ⟨3489, 3553, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_158 :
    ltS210b_boxOk 16 ⟨3553, 3617, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_159 :
    ltS210b_boxOk 16 ⟨3617, 3681, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_160 :
    ltS210b_boxOk 16 ⟨3681, 3745, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_161 :
    ltS210b_boxOk 16 ⟨3745, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp16_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      16 60 1
      1253 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      16 60 1
      17 1 (ltS210b_sp16_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_59 <|
  hr
private theorem ltS210b_sp16_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      16 60 1
      1857 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      16 60 1
      1253 64 (ltS210b_sp16_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_119 <|
  hr
private theorem ltS210b_sp16_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      16 60 1
      1857 64 ltS210b_sp16_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp16_161 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      16 60 1
      17 1 ltS210b_sp16_boxes = true :=
  ltS210b_sp16_ok_s0 <|
  ltS210b_sp16_ok_s1 <|
  ltS210b_sp16_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
