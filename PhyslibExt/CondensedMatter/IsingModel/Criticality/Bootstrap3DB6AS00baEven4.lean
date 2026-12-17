/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00baCore

/-!
# Mixed Even Chunk 4 for `[0.51805,0.518225]x[1.392,1.3925]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6as_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00ba_ev8_0 :
    b6as_00ba_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_1 :
    b6as_00ba_evBoxOk 8 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_2 :
    b6as_00ba_evBoxOk 8 ⟨578, 579, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_3 :
    b6as_00ba_evBoxOk 8 ⟨1158, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_4 :
    b6as_00ba_evBoxOk 8 ⟨1159, 1160, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_5 :
    b6as_00ba_evBoxOk 8 ⟨1160, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_6 :
    b6as_00ba_evBoxOk 8 ⟨1161, 1162, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_7 :
    b6as_00ba_evBoxOk 8 ⟨1162, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_8 :
    b6as_00ba_evBoxOk 8 ⟨1163, 1165, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_9 :
    b6as_00ba_evBoxOk 8 ⟨1165, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_10 :
    b6as_00ba_evBoxOk 8 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_11 :
    b6as_00ba_evBoxOk 8 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_12 :
    b6as_00ba_evBoxOk 8 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_13 :
    b6as_00ba_evBoxOk 8 ⟨1173, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_14 :
    b6as_00ba_evBoxOk 8 ⟨1175, 1179, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_15 :
    b6as_00ba_evBoxOk 8 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_16 :
    b6as_00ba_evBoxOk 8 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_17 :
    b6as_00ba_evBoxOk 8 ⟨1187, 1191, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_18 :
    b6as_00ba_evBoxOk 8 ⟨1191, 1195, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_19 :
    b6as_00ba_evBoxOk 8 ⟨1195, 1199, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_20 :
    b6as_00ba_evBoxOk 8 ⟨1199, 1203, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_21 :
    b6as_00ba_evBoxOk 8 ⟨1203, 1207, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_22 :
    b6as_00ba_evBoxOk 8 ⟨1207, 1211, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_23 :
    b6as_00ba_evBoxOk 8 ⟨1211, 1215, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_24 :
    b6as_00ba_evBoxOk 8 ⟨1215, 1219, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_25 :
    b6as_00ba_evBoxOk 8 ⟨1219, 1223, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_26 :
    b6as_00ba_evBoxOk 8 ⟨1223, 1227, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_27 :
    b6as_00ba_evBoxOk 8 ⟨1227, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_28 :
    b6as_00ba_evBoxOk 8 ⟨1235, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_29 :
    b6as_00ba_evBoxOk 8 ⟨1243, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_30 :
    b6as_00ba_evBoxOk 8 ⟨1251, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_31 :
    b6as_00ba_evBoxOk 8 ⟨1259, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_32 :
    b6as_00ba_evBoxOk 8 ⟨1267, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_33 :
    b6as_00ba_evBoxOk 8 ⟨1275, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_34 :
    b6as_00ba_evBoxOk 8 ⟨1283, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_35 :
    b6as_00ba_evBoxOk 8 ⟨1291, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_36 :
    b6as_00ba_evBoxOk 8 ⟨1299, 1303, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_37 :
    b6as_00ba_evBoxOk 8 ⟨1303, 1307, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_38 :
    b6as_00ba_evBoxOk 8 ⟨1307, 1311, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_39 :
    b6as_00ba_evBoxOk 8 ⟨1311, 1315, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_40 :
    b6as_00ba_evBoxOk 8 ⟨1315, 1319, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_41 :
    b6as_00ba_evBoxOk 8 ⟨1319, 1323, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_42 :
    b6as_00ba_evBoxOk 8 ⟨1323, 1327, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_43 :
    b6as_00ba_evBoxOk 8 ⟨1327, 1331, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_44 :
    b6as_00ba_evBoxOk 8 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_45 :
    b6as_00ba_evBoxOk 8 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_46 :
    b6as_00ba_evBoxOk 8 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_47 :
    b6as_00ba_evBoxOk 8 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_48 :
    b6as_00ba_evBoxOk 8 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_49 :
    b6as_00ba_evBoxOk 8 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_50 :
    b6as_00ba_evBoxOk 8 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_51 :
    b6as_00ba_evBoxOk 8 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_52 :
    b6as_00ba_evBoxOk 8 ⟨1363, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_53 :
    b6as_00ba_evBoxOk 8 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_54 :
    b6as_00ba_evBoxOk 8 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_55 :
    b6as_00ba_evBoxOk 8 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_56 :
    b6as_00ba_evBoxOk 8 ⟨1373, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_57 :
    b6as_00ba_evBoxOk 8 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_58 :
    b6as_00ba_evBoxOk 8 ⟨1377, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_59 :
    b6as_00ba_evBoxOk 8 ⟨1379, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_60 :
    b6as_00ba_evBoxOk 8 ⟨1381, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_61 :
    b6as_00ba_evBoxOk 8 ⟨1383, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_62 :
    b6as_00ba_evBoxOk 8 ⟨1385, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_63 :
    b6as_00ba_evBoxOk 8 ⟨1387, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_64 :
    b6as_00ba_evBoxOk 8 ⟨1389, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_65 :
    b6as_00ba_evBoxOk 8 ⟨1391, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_66 :
    b6as_00ba_evBoxOk 8 ⟨1393, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_67 :
    b6as_00ba_evBoxOk 8 ⟨1395, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_68 :
    b6as_00ba_evBoxOk 8 ⟨1397, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_69 :
    b6as_00ba_evBoxOk 8 ⟨1399, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_70 :
    b6as_00ba_evBoxOk 8 ⟨1401, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_71 :
    b6as_00ba_evBoxOk 8 ⟨1403, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_72 :
    b6as_00ba_evBoxOk 8 ⟨1405, 1409, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_73 :
    b6as_00ba_evBoxOk 8 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_74 :
    b6as_00ba_evBoxOk 8 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_75 :
    b6as_00ba_evBoxOk 8 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_76 :
    b6as_00ba_evBoxOk 8 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_77 :
    b6as_00ba_evBoxOk 8 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_78 :
    b6as_00ba_evBoxOk 8 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_79 :
    b6as_00ba_evBoxOk 8 ⟨1433, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_80 :
    b6as_00ba_evBoxOk 8 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_81 :
    b6as_00ba_evBoxOk 8 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_82 :
    b6as_00ba_evBoxOk 8 ⟨1445, 1449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_83 :
    b6as_00ba_evBoxOk 8 ⟨1449, 1453, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_84 :
    b6as_00ba_evBoxOk 8 ⟨1453, 1457, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_85 :
    b6as_00ba_evBoxOk 8 ⟨1457, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_86 :
    b6as_00ba_evBoxOk 8 ⟨1465, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_87 :
    b6as_00ba_evBoxOk 8 ⟨1473, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_88 :
    b6as_00ba_evBoxOk 8 ⟨1481, 1489, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_89 :
    b6as_00ba_evBoxOk 8 ⟨1489, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_90 :
    b6as_00ba_evBoxOk 8 ⟨1497, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_91 :
    b6as_00ba_evBoxOk 8 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_92 :
    b6as_00ba_evBoxOk 8 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_93 :
    b6as_00ba_evBoxOk 8 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_94 :
    b6as_00ba_evBoxOk 8 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_95 :
    b6as_00ba_evBoxOk 8 ⟨1537, 1545, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_96 :
    b6as_00ba_evBoxOk 8 ⟨1545, 1553, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_97 :
    b6as_00ba_evBoxOk 8 ⟨1553, 1561, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_98 :
    b6as_00ba_evBoxOk 8 ⟨1561, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_99 :
    b6as_00ba_evBoxOk 8 ⟨1569, 1577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_100 :
    b6as_00ba_evBoxOk 8 ⟨1577, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_101 :
    b6as_00ba_evBoxOk 8 ⟨1585, 1601, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_102 :
    b6as_00ba_evBoxOk 8 ⟨1601, 1617, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_103 :
    b6as_00ba_evBoxOk 8 ⟨1617, 1633, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_104 :
    b6as_00ba_evBoxOk 8 ⟨1633, 1649, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_105 :
    b6as_00ba_evBoxOk 8 ⟨1649, 1665, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_106 :
    b6as_00ba_evBoxOk 8 ⟨1665, 1681, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_107 :
    b6as_00ba_evBoxOk 8 ⟨1681, 1697, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_108 :
    b6as_00ba_evBoxOk 8 ⟨1697, 1713, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_109 :
    b6as_00ba_evBoxOk 8 ⟨1713, 1729, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_110 :
    b6as_00ba_evBoxOk 8 ⟨1729, 1745, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_111 :
    b6as_00ba_evBoxOk 8 ⟨1745, 1761, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_112 :
    b6as_00ba_evBoxOk 8 ⟨1761, 1777, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_113 :
    b6as_00ba_evBoxOk 8 ⟨1777, 1793, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_114 :
    b6as_00ba_evBoxOk 8 ⟨1793, 1809, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_115 :
    b6as_00ba_evBoxOk 8 ⟨1809, 1825, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_116 :
    b6as_00ba_evBoxOk 8 ⟨1825, 1841, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_117 :
    b6as_00ba_evBoxOk 8 ⟨1841, 1857, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_118 :
    b6as_00ba_evBoxOk 8 ⟨1857, 1873, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_119 :
    b6as_00ba_evBoxOk 8 ⟨1873, 1889, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_120 :
    b6as_00ba_evBoxOk 8 ⟨1889, 1905, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_121 :
    b6as_00ba_evBoxOk 8 ⟨1905, 1921, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_122 :
    b6as_00ba_evBoxOk 8 ⟨1921, 1937, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_123 :
    b6as_00ba_evBoxOk 8 ⟨1937, 1953, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_124 :
    b6as_00ba_evBoxOk 8 ⟨1953, 1969, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_125 :
    b6as_00ba_evBoxOk 8 ⟨1969, 1985, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_126 :
    b6as_00ba_evBoxOk 8 ⟨1985, 2001, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_127 :
    b6as_00ba_evBoxOk 8 ⟨2001, 2017, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_128 :
    b6as_00ba_evBoxOk 8 ⟨2017, 2033, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_129 :
    b6as_00ba_evBoxOk 8 ⟨2033, 2049, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_130 :
    b6as_00ba_evBoxOk 8 ⟨2049, 2065, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_131 :
    b6as_00ba_evBoxOk 8 ⟨2065, 2081, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_132 :
    b6as_00ba_evBoxOk 8 ⟨2081, 2097, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_133 :
    b6as_00ba_evBoxOk 8 ⟨2097, 2129, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_134 :
    b6as_00ba_evBoxOk 8 ⟨2129, 2161, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_135 :
    b6as_00ba_evBoxOk 8 ⟨2161, 2193, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_136 :
    b6as_00ba_evBoxOk 8 ⟨2193, 2225, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_137 :
    b6as_00ba_evBoxOk 8 ⟨2225, 2257, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_138 :
    b6as_00ba_evBoxOk 8 ⟨2257, 2289, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_139 :
    b6as_00ba_evBoxOk 8 ⟨2289, 2321, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_140 :
    b6as_00ba_evBoxOk 8 ⟨2321, 2353, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_141 :
    b6as_00ba_evBoxOk 8 ⟨2353, 2385, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_142 :
    b6as_00ba_evBoxOk 8 ⟨2385, 2417, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_143 :
    b6as_00ba_evBoxOk 8 ⟨2417, 2449, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_144 :
    b6as_00ba_evBoxOk 8 ⟨2449, 2481, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_145 :
    b6as_00ba_evBoxOk 8 ⟨2481, 2513, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_146 :
    b6as_00ba_evBoxOk 8 ⟨2513, 2545, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_147 :
    b6as_00ba_evBoxOk 8 ⟨2545, 2577, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_148 :
    b6as_00ba_evBoxOk 8 ⟨2577, 2609, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_149 :
    b6as_00ba_evBoxOk 8 ⟨2609, 2641, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_150 :
    b6as_00ba_evBoxOk 8 ⟨2641, 2673, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_151 :
    b6as_00ba_evBoxOk 8 ⟨2673, 2705, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_152 :
    b6as_00ba_evBoxOk 8 ⟨2705, 2737, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_153 :
    b6as_00ba_evBoxOk 8 ⟨2737, 2769, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_154 :
    b6as_00ba_evBoxOk 8 ⟨2769, 2833, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_155 :
    b6as_00ba_evBoxOk 8 ⟨2833, 2897, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_156 :
    b6as_00ba_evBoxOk 8 ⟨2897, 2961, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_157 :
    b6as_00ba_evBoxOk 8 ⟨2961, 3025, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_158 :
    b6as_00ba_evBoxOk 8 ⟨3025, 3089, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_159 :
    b6as_00ba_evBoxOk 8 ⟨3089, 3153, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_160 :
    b6as_00ba_evBoxOk 8 ⟨3153, 3217, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_161 :
    b6as_00ba_evBoxOk 8 ⟨3217, 3281, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_162 :
    b6as_00ba_evBoxOk 8 ⟨3281, 3345, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_163 :
    b6as_00ba_evBoxOk 8 ⟨3345, 3409, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_164 :
    b6as_00ba_evBoxOk 8 ⟨3409, 3473, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_165 :
    b6as_00ba_evBoxOk 8 ⟨3473, 3537, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_166 :
    b6as_00ba_evBoxOk 8 ⟨3537, 3601, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_167 :
    b6as_00ba_evBoxOk 8 ⟨3601, 3665, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_168 :
    b6as_00ba_evBoxOk 8 ⟨3665, 3729, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_169 :
    b6as_00ba_evBoxOk 8 ⟨3729, 3793, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_170 :
    b6as_00ba_evBoxOk 8 ⟨3793, 3857, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_171 :
    b6as_00ba_evBoxOk 8 ⟨3857, 3921, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_172 :
    b6as_00ba_evBoxOk 8 ⟨3921, 4049, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_173 :
    b6as_00ba_evBoxOk 8 ⟨4049, 4177, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_174 :
    b6as_00ba_evBoxOk 8 ⟨4177, 4305, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_175 :
    b6as_00ba_evBoxOk 8 ⟨4305, 4433, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_176 :
    b6as_00ba_evBoxOk 8 ⟨4433, 4561, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_177 :
    b6as_00ba_evBoxOk 8 ⟨4561, 4689, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_178 :
    b6as_00ba_evBoxOk 8 ⟨4689, 4817, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_179 :
    b6as_00ba_evBoxOk 8 ⟨4817, 4945, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_180 :
    b6as_00ba_evBoxOk 8 ⟨4945, 5073, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_181 :
    b6as_00ba_evBoxOk 8 ⟨5073, 5201, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_182 :
    b6as_00ba_evBoxOk 8 ⟨5201, 5329, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_183 :
    b6as_00ba_evBoxOk 8 ⟨5329, 5457, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_184 :
    b6as_00ba_evBoxOk 8 ⟨5457, 5585, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_185 :
    b6as_00ba_evBoxOk 8 ⟨5585, 5713, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_186 :
    b6as_00ba_evBoxOk 8 ⟨5713, 5841, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_187 :
    b6as_00ba_evBoxOk 8 ⟨5841, 5969, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_188 :
    b6as_00ba_evBoxOk 8 ⟨5969, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      1381 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      9 1 (b6as_00ba_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_59 <|
  hr
private theorem b6as_00ba_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      1889 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      1381 128 (b6as_00ba_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_119 <|
  hr
private theorem b6as_00ba_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      4945 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      1889 128 (b6as_00ba_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_179 <|
  hr
private theorem b6as_00ba_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      4945 128 b6as_00ba_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev8_188 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6as_00ba_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      8 48 1
      9 1 b6as_00ba_ev8_boxes = true :=
  b6as_00ba_ev8_ok_s0 <|
  b6as_00ba_ev8_ok_s1 <|
  b6as_00ba_ev8_ok_s2 <|
  b6as_00ba_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
