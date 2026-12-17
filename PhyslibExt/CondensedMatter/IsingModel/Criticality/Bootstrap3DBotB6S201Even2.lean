/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S201Core

/-!
# Mixed Even Chunk 2 for `[0.517,0.5177]x[1.3945,1.395]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6s2_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_01_ev4_0 :
    b6s2_01_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_1 :
    b6s2_01_evBoxOk 4 ⟨1281, 1283, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_2 :
    b6s2_01_evBoxOk 4 ⟨1283, 1285, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_3 :
    b6s2_01_evBoxOk 4 ⟨1285, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_4 :
    b6s2_01_evBoxOk 4 ⟨1287, 1291, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_5 :
    b6s2_01_evBoxOk 4 ⟨1291, 1293, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_6 :
    b6s2_01_evBoxOk 4 ⟨1293, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_7 :
    b6s2_01_evBoxOk 4 ⟨1295, 1297, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_8 :
    b6s2_01_evBoxOk 4 ⟨1297, 1299, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_9 :
    b6s2_01_evBoxOk 4 ⟨1299, 1301, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_10 :
    b6s2_01_evBoxOk 4 ⟨1301, 1303, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_11 :
    b6s2_01_evBoxOk 4 ⟨1303, 1305, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_12 :
    b6s2_01_evBoxOk 4 ⟨1305, 1307, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_13 :
    b6s2_01_evBoxOk 4 ⟨1307, 1309, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_14 :
    b6s2_01_evBoxOk 4 ⟨1309, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_15 :
    b6s2_01_evBoxOk 4 ⟨1311, 1313, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_16 :
    b6s2_01_evBoxOk 4 ⟨1313, 1315, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_17 :
    b6s2_01_evBoxOk 4 ⟨1315, 1317, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_18 :
    b6s2_01_evBoxOk 4 ⟨1317, 1319, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_19 :
    b6s2_01_evBoxOk 4 ⟨1319, 1321, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_20 :
    b6s2_01_evBoxOk 4 ⟨1321, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_21 :
    b6s2_01_evBoxOk 4 ⟨1323, 1325, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_22 :
    b6s2_01_evBoxOk 4 ⟨1325, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_23 :
    b6s2_01_evBoxOk 4 ⟨1327, 1329, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_24 :
    b6s2_01_evBoxOk 4 ⟨1329, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_25 :
    b6s2_01_evBoxOk 4 ⟨1331, 1335, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_26 :
    b6s2_01_evBoxOk 4 ⟨1335, 1339, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_27 :
    b6s2_01_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_28 :
    b6s2_01_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_29 :
    b6s2_01_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_30 :
    b6s2_01_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_31 :
    b6s2_01_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_32 :
    b6s2_01_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_33 :
    b6s2_01_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_34 :
    b6s2_01_evBoxOk 4 ⟨1367, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_35 :
    b6s2_01_evBoxOk 4 ⟨1371, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_36 :
    b6s2_01_evBoxOk 4 ⟨1375, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_37 :
    b6s2_01_evBoxOk 4 ⟨1379, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_38 :
    b6s2_01_evBoxOk 4 ⟨1383, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_39 :
    b6s2_01_evBoxOk 4 ⟨1387, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_40 :
    b6s2_01_evBoxOk 4 ⟨1391, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_41 :
    b6s2_01_evBoxOk 4 ⟨1395, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_42 :
    b6s2_01_evBoxOk 4 ⟨1399, 1403, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_43 :
    b6s2_01_evBoxOk 4 ⟨1403, 1407, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_44 :
    b6s2_01_evBoxOk 4 ⟨1407, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_45 :
    b6s2_01_evBoxOk 4 ⟨1409, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_46 :
    b6s2_01_evBoxOk 4 ⟨1411, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_47 :
    b6s2_01_evBoxOk 4 ⟨1413, 1415, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_48 :
    b6s2_01_evBoxOk 4 ⟨1415, 1417, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_49 :
    b6s2_01_evBoxOk 4 ⟨1417, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_50 :
    b6s2_01_evBoxOk 4 ⟨1419, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_51 :
    b6s2_01_evBoxOk 4 ⟨1421, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_52 :
    b6s2_01_evBoxOk 4 ⟨1423, 1425, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_53 :
    b6s2_01_evBoxOk 4 ⟨1425, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_54 :
    b6s2_01_evBoxOk 4 ⟨1427, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_55 :
    b6s2_01_evBoxOk 4 ⟨1429, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_56 :
    b6s2_01_evBoxOk 4 ⟨1431, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_57 :
    b6s2_01_evBoxOk 4 ⟨1433, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_58 :
    b6s2_01_evBoxOk 4 ⟨1435, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_59 :
    b6s2_01_evBoxOk 4 ⟨1437, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_60 :
    b6s2_01_evBoxOk 4 ⟨1439, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_61 :
    b6s2_01_evBoxOk 4 ⟨1441, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_62 :
    b6s2_01_evBoxOk 4 ⟨1443, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_63 :
    b6s2_01_evBoxOk 4 ⟨1445, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_64 :
    b6s2_01_evBoxOk 4 ⟨1447, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_65 :
    b6s2_01_evBoxOk 4 ⟨1449, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_66 :
    b6s2_01_evBoxOk 4 ⟨1451, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_67 :
    b6s2_01_evBoxOk 4 ⟨1453, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_68 :
    b6s2_01_evBoxOk 4 ⟨1455, 1457, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_69 :
    b6s2_01_evBoxOk 4 ⟨1457, 1459, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_70 :
    b6s2_01_evBoxOk 4 ⟨1459, 1461, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_71 :
    b6s2_01_evBoxOk 4 ⟨1461, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_72 :
    b6s2_01_evBoxOk 4 ⟨1463, 1465, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_73 :
    b6s2_01_evBoxOk 4 ⟨1465, 1467, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_74 :
    b6s2_01_evBoxOk 4 ⟨1467, 1469, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_75 :
    b6s2_01_evBoxOk 4 ⟨1469, 1471, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_76 :
    b6s2_01_evBoxOk 4 ⟨1471, 1473, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_77 :
    b6s2_01_evBoxOk 4 ⟨1473, 1475, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_78 :
    b6s2_01_evBoxOk 4 ⟨1475, 1477, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_79 :
    b6s2_01_evBoxOk 4 ⟨1477, 1479, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_80 :
    b6s2_01_evBoxOk 4 ⟨1479, 1483, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_81 :
    b6s2_01_evBoxOk 4 ⟨1483, 1487, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_82 :
    b6s2_01_evBoxOk 4 ⟨1487, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_83 :
    b6s2_01_evBoxOk 4 ⟨1491, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_84 :
    b6s2_01_evBoxOk 4 ⟨1495, 1499, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_85 :
    b6s2_01_evBoxOk 4 ⟨1499, 1503, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_86 :
    b6s2_01_evBoxOk 4 ⟨1503, 1507, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_87 :
    b6s2_01_evBoxOk 4 ⟨1507, 1511, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_88 :
    b6s2_01_evBoxOk 4 ⟨1511, 1515, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_89 :
    b6s2_01_evBoxOk 4 ⟨1515, 1519, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_90 :
    b6s2_01_evBoxOk 4 ⟨1519, 1523, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_91 :
    b6s2_01_evBoxOk 4 ⟨1523, 1527, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_92 :
    b6s2_01_evBoxOk 4 ⟨1527, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_93 :
    b6s2_01_evBoxOk 4 ⟨1531, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_94 :
    b6s2_01_evBoxOk 4 ⟨1535, 1539, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_95 :
    b6s2_01_evBoxOk 4 ⟨1539, 1543, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_96 :
    b6s2_01_evBoxOk 4 ⟨1543, 1547, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_97 :
    b6s2_01_evBoxOk 4 ⟨1547, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_98 :
    b6s2_01_evBoxOk 4 ⟨1551, 1555, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_99 :
    b6s2_01_evBoxOk 4 ⟨1555, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_100 :
    b6s2_01_evBoxOk 4 ⟨1559, 1563, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_101 :
    b6s2_01_evBoxOk 4 ⟨1563, 1567, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_102 :
    b6s2_01_evBoxOk 4 ⟨1567, 1571, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_103 :
    b6s2_01_evBoxOk 4 ⟨1571, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_104 :
    b6s2_01_evBoxOk 4 ⟨1575, 1579, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_105 :
    b6s2_01_evBoxOk 4 ⟨1579, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_106 :
    b6s2_01_evBoxOk 4 ⟨1583, 1587, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_107 :
    b6s2_01_evBoxOk 4 ⟨1587, 1591, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_108 :
    b6s2_01_evBoxOk 4 ⟨1591, 1595, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_109 :
    b6s2_01_evBoxOk 4 ⟨1595, 1599, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_110 :
    b6s2_01_evBoxOk 4 ⟨1599, 1603, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_111 :
    b6s2_01_evBoxOk 4 ⟨1603, 1607, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_112 :
    b6s2_01_evBoxOk 4 ⟨1607, 1611, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_113 :
    b6s2_01_evBoxOk 4 ⟨1611, 1615, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_114 :
    b6s2_01_evBoxOk 4 ⟨1615, 1619, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_115 :
    b6s2_01_evBoxOk 4 ⟨1619, 1623, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_116 :
    b6s2_01_evBoxOk 4 ⟨1623, 1631, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_117 :
    b6s2_01_evBoxOk 4 ⟨1631, 1639, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_118 :
    b6s2_01_evBoxOk 4 ⟨1639, 1647, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_119 :
    b6s2_01_evBoxOk 4 ⟨1647, 1655, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_120 :
    b6s2_01_evBoxOk 4 ⟨1655, 1663, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_121 :
    b6s2_01_evBoxOk 4 ⟨1663, 1671, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_122 :
    b6s2_01_evBoxOk 4 ⟨1671, 1679, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_123 :
    b6s2_01_evBoxOk 4 ⟨1679, 1687, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_124 :
    b6s2_01_evBoxOk 4 ⟨1687, 1695, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_125 :
    b6s2_01_evBoxOk 4 ⟨1695, 1703, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_126 :
    b6s2_01_evBoxOk 4 ⟨1703, 1711, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_127 :
    b6s2_01_evBoxOk 4 ⟨1711, 1719, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_128 :
    b6s2_01_evBoxOk 4 ⟨1719, 1727, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_129 :
    b6s2_01_evBoxOk 4 ⟨1727, 1735, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_130 :
    b6s2_01_evBoxOk 4 ⟨1735, 1743, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_131 :
    b6s2_01_evBoxOk 4 ⟨1743, 1751, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_132 :
    b6s2_01_evBoxOk 4 ⟨1751, 1759, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_133 :
    b6s2_01_evBoxOk 4 ⟨1759, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_134 :
    b6s2_01_evBoxOk 4 ⟨1767, 1775, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_135 :
    b6s2_01_evBoxOk 4 ⟨1775, 1779, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_136 :
    b6s2_01_evBoxOk 4 ⟨1779, 1783, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_137 :
    b6s2_01_evBoxOk 4 ⟨1783, 1787, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_138 :
    b6s2_01_evBoxOk 4 ⟨1787, 1791, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_139 :
    b6s2_01_evBoxOk 4 ⟨1791, 1795, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_140 :
    b6s2_01_evBoxOk 4 ⟨1795, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_141 :
    b6s2_01_evBoxOk 4 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_142 :
    b6s2_01_evBoxOk 4 ⟨1803, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_143 :
    b6s2_01_evBoxOk 4 ⟨1807, 1811, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_144 :
    b6s2_01_evBoxOk 4 ⟨1811, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_145 :
    b6s2_01_evBoxOk 4 ⟨1815, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_146 :
    b6s2_01_evBoxOk 4 ⟨1819, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_147 :
    b6s2_01_evBoxOk 4 ⟨1823, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_148 :
    b6s2_01_evBoxOk 4 ⟨1827, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_149 :
    b6s2_01_evBoxOk 4 ⟨1831, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_150 :
    b6s2_01_evBoxOk 4 ⟨1835, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_151 :
    b6s2_01_evBoxOk 4 ⟨1839, 1843, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_152 :
    b6s2_01_evBoxOk 4 ⟨1843, 1847, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_153 :
    b6s2_01_evBoxOk 4 ⟨1847, 1851, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_154 :
    b6s2_01_evBoxOk 4 ⟨1851, 1855, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_155 :
    b6s2_01_evBoxOk 4 ⟨1855, 1859, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_156 :
    b6s2_01_evBoxOk 4 ⟨1859, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_157 :
    b6s2_01_evBoxOk 4 ⟨1863, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_158 :
    b6s2_01_evBoxOk 4 ⟨1867, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_159 :
    b6s2_01_evBoxOk 4 ⟨1871, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_160 :
    b6s2_01_evBoxOk 4 ⟨1875, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_161 :
    b6s2_01_evBoxOk 4 ⟨1879, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_162 :
    b6s2_01_evBoxOk 4 ⟨1883, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_163 :
    b6s2_01_evBoxOk 4 ⟨1887, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_164 :
    b6s2_01_evBoxOk 4 ⟨1891, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_165 :
    b6s2_01_evBoxOk 4 ⟨1895, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_166 :
    b6s2_01_evBoxOk 4 ⟨1899, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_167 :
    b6s2_01_evBoxOk 4 ⟨1903, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_168 :
    b6s2_01_evBoxOk 4 ⟨1907, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_169 :
    b6s2_01_evBoxOk 4 ⟨1911, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_170 :
    b6s2_01_evBoxOk 4 ⟨1915, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_171 :
    b6s2_01_evBoxOk 4 ⟨1919, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_172 :
    b6s2_01_evBoxOk 4 ⟨1923, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_173 :
    b6s2_01_evBoxOk 4 ⟨1927, 1931, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_174 :
    b6s2_01_evBoxOk 4 ⟨1931, 1935, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_175 :
    b6s2_01_evBoxOk 4 ⟨1935, 1939, 256, 21, 9, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_176 :
    b6s2_01_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_177 :
    b6s2_01_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_178 :
    b6s2_01_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_179 :
    b6s2_01_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_180 :
    b6s2_01_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_181 :
    b6s2_01_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_182 :
    b6s2_01_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_183 :
    b6s2_01_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_184 :
    b6s2_01_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_185 :
    b6s2_01_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_186 :
    b6s2_01_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_187 :
    b6s2_01_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_188 :
    b6s2_01_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_189 :
    b6s2_01_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_190 :
    b6s2_01_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_191 :
    b6s2_01_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_192 :
    b6s2_01_evBoxOk 4 ⟨1971, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_193 :
    b6s2_01_evBoxOk 4 ⟨1973, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_194 :
    b6s2_01_evBoxOk 4 ⟨1975, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_195 :
    b6s2_01_evBoxOk 4 ⟨1977, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_196 :
    b6s2_01_evBoxOk 4 ⟨1979, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_197 :
    b6s2_01_evBoxOk 4 ⟨1981, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_198 :
    b6s2_01_evBoxOk 4 ⟨1983, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_199 :
    b6s2_01_evBoxOk 4 ⟨1985, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_200 :
    b6s2_01_evBoxOk 4 ⟨1987, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_201 :
    b6s2_01_evBoxOk 4 ⟨1989, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_202 :
    b6s2_01_evBoxOk 4 ⟨1991, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_203 :
    b6s2_01_evBoxOk 4 ⟨1993, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_204 :
    b6s2_01_evBoxOk 4 ⟨1995, 1997, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_205 :
    b6s2_01_evBoxOk 4 ⟨1997, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_206 :
    b6s2_01_evBoxOk 4 ⟨1999, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_207 :
    b6s2_01_evBoxOk 4 ⟨2001, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_208 :
    b6s2_01_evBoxOk 4 ⟨2003, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_209 :
    b6s2_01_evBoxOk 4 ⟨2005, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_210 :
    b6s2_01_evBoxOk 4 ⟨2007, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_211 :
    b6s2_01_evBoxOk 4 ⟨2009, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_212 :
    b6s2_01_evBoxOk 4 ⟨2011, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_213 :
    b6s2_01_evBoxOk 4 ⟨2013, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_214 :
    b6s2_01_evBoxOk 4 ⟨2015, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_215 :
    b6s2_01_evBoxOk 4 ⟨2017, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_216 :
    b6s2_01_evBoxOk 4 ⟨2019, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_217 :
    b6s2_01_evBoxOk 4 ⟨2021, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_218 :
    b6s2_01_evBoxOk 4 ⟨2023, 2027, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_219 :
    b6s2_01_evBoxOk 4 ⟨2027, 2031, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_220 :
    b6s2_01_evBoxOk 4 ⟨2031, 2035, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_221 :
    b6s2_01_evBoxOk 4 ⟨2035, 2039, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_222 :
    b6s2_01_evBoxOk 4 ⟨2039, 2043, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_223 :
    b6s2_01_evBoxOk 4 ⟨2043, 2047, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_224 :
    b6s2_01_evBoxOk 4 ⟨2047, 2051, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_225 :
    b6s2_01_evBoxOk 4 ⟨2051, 2055, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_226 :
    b6s2_01_evBoxOk 4 ⟨2055, 2059, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_227 :
    b6s2_01_evBoxOk 4 ⟨2059, 2063, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_228 :
    b6s2_01_evBoxOk 4 ⟨2063, 2067, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_229 :
    b6s2_01_evBoxOk 4 ⟨2067, 2071, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_230 :
    b6s2_01_evBoxOk 4 ⟨2071, 2075, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_231 :
    b6s2_01_evBoxOk 4 ⟨2075, 2079, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_232 :
    b6s2_01_evBoxOk 4 ⟨2079, 2083, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_233 :
    b6s2_01_evBoxOk 4 ⟨2083, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_234 :
    b6s2_01_evBoxOk 4 ⟨2087, 2091, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_235 :
    b6s2_01_evBoxOk 4 ⟨2091, 2095, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_236 :
    b6s2_01_evBoxOk 4 ⟨2095, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_237 :
    b6s2_01_evBoxOk 4 ⟨2099, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_238 :
    b6s2_01_evBoxOk 4 ⟨2103, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_239 :
    b6s2_01_evBoxOk 4 ⟨2107, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_240 :
    b6s2_01_evBoxOk 4 ⟨2111, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_241 :
    b6s2_01_evBoxOk 4 ⟨2115, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_242 :
    b6s2_01_evBoxOk 4 ⟨2119, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_243 :
    b6s2_01_evBoxOk 4 ⟨2123, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_244 :
    b6s2_01_evBoxOk 4 ⟨2127, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_245 :
    b6s2_01_evBoxOk 4 ⟨2131, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_246 :
    b6s2_01_evBoxOk 4 ⟨2135, 2139, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_247 :
    b6s2_01_evBoxOk 4 ⟨2139, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_248 :
    b6s2_01_evBoxOk 4 ⟨2143, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_249 :
    b6s2_01_evBoxOk 4 ⟨2147, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_250 :
    b6s2_01_evBoxOk 4 ⟨2151, 2155, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_251 :
    b6s2_01_evBoxOk 4 ⟨2155, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_252 :
    b6s2_01_evBoxOk 4 ⟨2159, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_253 :
    b6s2_01_evBoxOk 4 ⟨2163, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_254 :
    b6s2_01_evBoxOk 4 ⟨2167, 2175, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_255 :
    b6s2_01_evBoxOk 4 ⟨2175, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_256 :
    b6s2_01_evBoxOk 4 ⟨2183, 2191, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_257 :
    b6s2_01_evBoxOk 4 ⟨2191, 2199, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_258 :
    b6s2_01_evBoxOk 4 ⟨2199, 2207, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_259 :
    b6s2_01_evBoxOk 4 ⟨2207, 2215, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_260 :
    b6s2_01_evBoxOk 4 ⟨2215, 2223, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_261 :
    b6s2_01_evBoxOk 4 ⟨2223, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_262 :
    b6s2_01_evBoxOk 4 ⟨2231, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_263 :
    b6s2_01_evBoxOk 4 ⟨2239, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_264 :
    b6s2_01_evBoxOk 4 ⟨2247, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_265 :
    b6s2_01_evBoxOk 4 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_266 :
    b6s2_01_evBoxOk 4 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_267 :
    b6s2_01_evBoxOk 4 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_268 :
    b6s2_01_evBoxOk 4 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_269 :
    b6s2_01_evBoxOk 4 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_270 :
    b6s2_01_evBoxOk 4 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_271 :
    b6s2_01_evBoxOk 4 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_272 :
    b6s2_01_evBoxOk 4 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_273 :
    b6s2_01_evBoxOk 4 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_274 :
    b6s2_01_evBoxOk 4 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_275 :
    b6s2_01_evBoxOk 4 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_276 :
    b6s2_01_evBoxOk 4 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_277 :
    b6s2_01_evBoxOk 4 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_278 :
    b6s2_01_evBoxOk 4 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_279 :
    b6s2_01_evBoxOk 4 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_280 :
    b6s2_01_evBoxOk 4 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_281 :
    b6s2_01_evBoxOk 4 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_282 :
    b6s2_01_evBoxOk 4 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_283 :
    b6s2_01_evBoxOk 4 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_284 :
    b6s2_01_evBoxOk 4 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_285 :
    b6s2_01_evBoxOk 4 ⟨2415, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_286 :
    b6s2_01_evBoxOk 4 ⟨2423, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_287 :
    b6s2_01_evBoxOk 4 ⟨2431, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_288 :
    b6s2_01_evBoxOk 4 ⟨2439, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_289 :
    b6s2_01_evBoxOk 4 ⟨2447, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_290 :
    b6s2_01_evBoxOk 4 ⟨2455, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_291 :
    b6s2_01_evBoxOk 4 ⟨2463, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_292 :
    b6s2_01_evBoxOk 4 ⟨2471, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_293 :
    b6s2_01_evBoxOk 4 ⟨2479, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_294 :
    b6s2_01_evBoxOk 4 ⟨2487, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_295 :
    b6s2_01_evBoxOk 4 ⟨2495, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_296 :
    b6s2_01_evBoxOk 4 ⟨2503, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_297 :
    b6s2_01_evBoxOk 4 ⟨2511, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_298 :
    b6s2_01_evBoxOk 4 ⟨2519, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_299 :
    b6s2_01_evBoxOk 4 ⟨2527, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_300 :
    b6s2_01_evBoxOk 4 ⟨2535, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_301 :
    b6s2_01_evBoxOk 4 ⟨2543, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_302 :
    b6s2_01_evBoxOk 4 ⟨2551, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_303 :
    b6s2_01_evBoxOk 4 ⟨2559, 2567, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_304 :
    b6s2_01_evBoxOk 4 ⟨2567, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_305 :
    b6s2_01_evBoxOk 4 ⟨2575, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_306 :
    b6s2_01_evBoxOk 4 ⟨2583, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_307 :
    b6s2_01_evBoxOk 4 ⟨2591, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_308 :
    b6s2_01_evBoxOk 4 ⟨2599, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_309 :
    b6s2_01_evBoxOk 4 ⟨2607, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_310 :
    b6s2_01_evBoxOk 4 ⟨2615, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_311 :
    b6s2_01_evBoxOk 4 ⟨2623, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_312 :
    b6s2_01_evBoxOk 4 ⟨2631, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_313 :
    b6s2_01_evBoxOk 4 ⟨2639, 2647, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_314 :
    b6s2_01_evBoxOk 4 ⟨2647, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_315 :
    b6s2_01_evBoxOk 4 ⟨2655, 2663, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_316 :
    b6s2_01_evBoxOk 4 ⟨2663, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_317 :
    b6s2_01_evBoxOk 4 ⟨2671, 2679, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_318 :
    b6s2_01_evBoxOk 4 ⟨2679, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_319 :
    b6s2_01_evBoxOk 4 ⟨2687, 2695, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_320 :
    b6s2_01_evBoxOk 4 ⟨2695, 2703, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_321 :
    b6s2_01_evBoxOk 4 ⟨2703, 2711, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_322 :
    b6s2_01_evBoxOk 4 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_323 :
    b6s2_01_evBoxOk 4 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_324 :
    b6s2_01_evBoxOk 4 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_325 :
    b6s2_01_evBoxOk 4 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_326 :
    b6s2_01_evBoxOk 4 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_327 :
    b6s2_01_evBoxOk 4 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_328 :
    b6s2_01_evBoxOk 4 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_329 :
    b6s2_01_evBoxOk 4 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_330 :
    b6s2_01_evBoxOk 4 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_331 :
    b6s2_01_evBoxOk 4 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_332 :
    b6s2_01_evBoxOk 4 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_333 :
    b6s2_01_evBoxOk 4 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_334 :
    b6s2_01_evBoxOk 4 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_335 :
    b6s2_01_evBoxOk 4 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_336 :
    b6s2_01_evBoxOk 4 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_337 :
    b6s2_01_evBoxOk 4 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_338 :
    b6s2_01_evBoxOk 4 ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_339 :
    b6s2_01_evBoxOk 4 ⟨2847, 2855, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_340 :
    b6s2_01_evBoxOk 4 ⟨2855, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_341 :
    b6s2_01_evBoxOk 4 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_342 :
    b6s2_01_evBoxOk 4 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_343 :
    b6s2_01_evBoxOk 4 ⟨2879, 2895, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_344 :
    b6s2_01_evBoxOk 4 ⟨2895, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_345 :
    b6s2_01_evBoxOk 4 ⟨2911, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_346 :
    b6s2_01_evBoxOk 4 ⟨2927, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_347 :
    b6s2_01_evBoxOk 4 ⟨2943, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_348 :
    b6s2_01_evBoxOk 4 ⟨2959, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_349 :
    b6s2_01_evBoxOk 4 ⟨2975, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_350 :
    b6s2_01_evBoxOk 4 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_351 :
    b6s2_01_evBoxOk 4 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_352 :
    b6s2_01_evBoxOk 4 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_353 :
    b6s2_01_evBoxOk 4 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_354 :
    b6s2_01_evBoxOk 4 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_355 :
    b6s2_01_evBoxOk 4 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_356 :
    b6s2_01_evBoxOk 4 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_357 :
    b6s2_01_evBoxOk 4 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_358 :
    b6s2_01_evBoxOk 4 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_359 :
    b6s2_01_evBoxOk 4 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_360 :
    b6s2_01_evBoxOk 4 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_361 :
    b6s2_01_evBoxOk 4 ⟨3167, 3199, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_362 :
    b6s2_01_evBoxOk 4 ⟨3199, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_363 :
    b6s2_01_evBoxOk 4 ⟨3231, 3263, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_364 :
    b6s2_01_evBoxOk 4 ⟨3263, 3295, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_365 :
    b6s2_01_evBoxOk 4 ⟨3295, 3327, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_366 :
    b6s2_01_evBoxOk 4 ⟨3327, 3359, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_367 :
    b6s2_01_evBoxOk 4 ⟨3359, 3391, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_368 :
    b6s2_01_evBoxOk 4 ⟨3391, 3423, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_369 :
    b6s2_01_evBoxOk 4 ⟨3423, 3455, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_370 :
    b6s2_01_evBoxOk 4 ⟨3455, 3487, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_371 :
    b6s2_01_evBoxOk 4 ⟨3487, 3519, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_372 :
    b6s2_01_evBoxOk 4 ⟨3519, 3551, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_373 :
    b6s2_01_evBoxOk 4 ⟨3551, 3583, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_374 :
    b6s2_01_evBoxOk 4 ⟨3583, 3615, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_375 :
    b6s2_01_evBoxOk 4 ⟨3615, 3647, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_376 :
    b6s2_01_evBoxOk 4 ⟨3647, 3679, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_377 :
    b6s2_01_evBoxOk 4 ⟨3679, 3711, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_378 :
    b6s2_01_evBoxOk 4 ⟨3711, 3775, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_379 :
    b6s2_01_evBoxOk 4 ⟨3775, 3839, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_380 :
    b6s2_01_evBoxOk 4 ⟨3839, 3903, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_381 :
    b6s2_01_evBoxOk 4 ⟨3903, 3967, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_382 :
    b6s2_01_evBoxOk 4 ⟨3967, 4031, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_383 :
    b6s2_01_evBoxOk 4 ⟨4031, 4095, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_384 :
    b6s2_01_evBoxOk 4 ⟨4095, 4159, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_385 :
    b6s2_01_evBoxOk 4 ⟨4159, 4223, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_386 :
    b6s2_01_evBoxOk 4 ⟨4223, 4287, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_387 :
    b6s2_01_evBoxOk 4 ⟨4287, 4351, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_388 :
    b6s2_01_evBoxOk 4 ⟨4351, 4415, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_389 :
    b6s2_01_evBoxOk 4 ⟨4415, 4479, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_390 :
    b6s2_01_evBoxOk 4 ⟨4479, 4543, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_391 :
    b6s2_01_evBoxOk 4 ⟨4543, 4607, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_392 :
    b6s2_01_evBoxOk 4 ⟨4607, 4671, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_393 :
    b6s2_01_evBoxOk 4 ⟨4671, 4735, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_394 :
    b6s2_01_evBoxOk 4 ⟨4735, 4799, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_395 :
    b6s2_01_evBoxOk 4 ⟨4799, 4927, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_396 :
    b6s2_01_evBoxOk 4 ⟨4927, 5055, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_397 :
    b6s2_01_evBoxOk 4 ⟨5055, 5183, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_398 :
    b6s2_01_evBoxOk 4 ⟨5183, 5311, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_399 :
    b6s2_01_evBoxOk 4 ⟨5311, 5439, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_400 :
    b6s2_01_evBoxOk 4 ⟨5439, 5567, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_401 :
    b6s2_01_evBoxOk 4 ⟨5567, 5695, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_402 :
    b6s2_01_evBoxOk 4 ⟨5695, 5823, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_403 :
    b6s2_01_evBoxOk 4 ⟨5823, 5951, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_404 :
    b6s2_01_evBoxOk 4 ⟨5951, 6079, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_405 :
    b6s2_01_evBoxOk 4 ⟨6079, 6207, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_406 :
    b6s2_01_evBoxOk 4 ⟨6207, 6335, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_407 :
    b6s2_01_evBoxOk 4 ⟨6335, 6463, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_408 :
    b6s2_01_evBoxOk 4 ⟨6463, 6591, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_409 :
    b6s2_01_evBoxOk 4 ⟨6591, 6719, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_410 :
    b6s2_01_evBoxOk 4 ⟨6719, 6847, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_411 :
    b6s2_01_evBoxOk 4 ⟨6847, 6975, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_412 :
    b6s2_01_evBoxOk 4 ⟨6975, 7103, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_413 :
    b6s2_01_evBoxOk 4 ⟨7103, 7231, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_414 :
    b6s2_01_evBoxOk 4 ⟨7231, 7487, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_415 :
    b6s2_01_evBoxOk 4 ⟨7487, 7743, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_416 :
    b6s2_01_evBoxOk 4 ⟨7743, 7999, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_417 :
    b6s2_01_evBoxOk 4 ⟨7999, 8255, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_418 :
    b6s2_01_evBoxOk 4 ⟨8255, 8511, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_419 :
    b6s2_01_evBoxOk 4 ⟨8511, 8767, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_420 :
    b6s2_01_evBoxOk 4 ⟨8767, 9023, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_421 :
    b6s2_01_evBoxOk 4 ⟨9023, 9279, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_422 :
    b6s2_01_evBoxOk 4 ⟨9279, 9535, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_423 :
    b6s2_01_evBoxOk 4 ⟨9535, 9791, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_424 :
    b6s2_01_evBoxOk 4 ⟨9791, 10047, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_425 :
    b6s2_01_evBoxOk 4 ⟨10047, 10303, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_426 :
    b6s2_01_evBoxOk 4 ⟨10303, 10559, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_427 :
    b6s2_01_evBoxOk 4 ⟨10559, 10815, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_428 :
    b6s2_01_evBoxOk 4 ⟨10815, 11071, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_429 :
    b6s2_01_evBoxOk 4 ⟨11071, 11327, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_430 :
    b6s2_01_evBoxOk 4 ⟨11327, 11583, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_431 :
    b6s2_01_evBoxOk 4 ⟨11583, 11839, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_432 :
    b6s2_01_evBoxOk 4 ⟨11839, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2_01_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      1439 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      5 1 (b6s2_01_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_59 <|
  hr
private theorem b6s2_01_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      1655 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      1439 256 (b6s2_01_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_119 <|
  hr
private theorem b6s2_01_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      1947 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      1655 256 (b6s2_01_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_179 <|
  hr
private theorem b6s2_01_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      2111 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      1947 256 (b6s2_01_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_239 <|
  hr
private theorem b6s2_01_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      2535 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      2111 256 (b6s2_01_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_299 <|
  hr
private theorem b6s2_01_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      3151 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      2535 256 (b6s2_01_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_359 <|
  hr
private theorem b6s2_01_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      8767 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      3151 256 (b6s2_01_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_419 <|
  hr
private theorem b6s2_01_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      8767 256 b6s2_01_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_01_ev4_432 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6s2_01_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_m11 b6s2_01_m12 b6s2_01_m22
      b6s2_01_m11Col b6s2_01_m12Col b6s2_01_m22Col
      b6s2_01_hsI b6s2_01_hσI b6s2_01_heI
      4 48 1
      5 1 b6s2_01_ev4_boxes = true :=
  b6s2_01_ev4_ok_s0 <|
  b6s2_01_ev4_ok_s1 <|
  b6s2_01_ev4_ok_s2 <|
  b6s2_01_ev4_ok_s3 <|
  b6s2_01_ev4_ok_s4 <|
  b6s2_01_ev4_ok_s5 <|
  b6s2_01_ev4_ok_s6 <|
  b6s2_01_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
