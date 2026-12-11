/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC09bCore

/-!
# Mixed Even Chunk 2 for `[0.5165,0.517]x[1.3785,1.379]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9sc_09b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_09b_ev4_0 :
    m9sc_09b_evBoxOk 4 ⟨1280, 1281, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_1 :
    m9sc_09b_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_2 :
    m9sc_09b_evBoxOk 4 ⟨1283, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_3 :
    m9sc_09b_evBoxOk 4 ⟨1287, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_4 :
    m9sc_09b_evBoxOk 4 ⟨1291, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_5 :
    m9sc_09b_evBoxOk 4 ⟨1295, 1303, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_6 :
    m9sc_09b_evBoxOk 4 ⟨1303, 1307, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_7 :
    m9sc_09b_evBoxOk 4 ⟨1307, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_8 :
    m9sc_09b_evBoxOk 4 ⟨1311, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_9 :
    m9sc_09b_evBoxOk 4 ⟨1315, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_10 :
    m9sc_09b_evBoxOk 4 ⟨1319, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_11 :
    m9sc_09b_evBoxOk 4 ⟨1323, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_12 :
    m9sc_09b_evBoxOk 4 ⟨1327, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_13 :
    m9sc_09b_evBoxOk 4 ⟨1331, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_14 :
    m9sc_09b_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_15 :
    m9sc_09b_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_16 :
    m9sc_09b_evBoxOk 4 ⟨1343, 1347, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_17 :
    m9sc_09b_evBoxOk 4 ⟨1347, 1351, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_18 :
    m9sc_09b_evBoxOk 4 ⟨1351, 1353, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_19 :
    m9sc_09b_evBoxOk 4 ⟨1353, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_20 :
    m9sc_09b_evBoxOk 4 ⟨1355, 1357, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_21 :
    m9sc_09b_evBoxOk 4 ⟨1357, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_22 :
    m9sc_09b_evBoxOk 4 ⟨1359, 1361, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_23 :
    m9sc_09b_evBoxOk 4 ⟨1361, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_24 :
    m9sc_09b_evBoxOk 4 ⟨1363, 1365, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_25 :
    m9sc_09b_evBoxOk 4 ⟨1365, 1367, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_26 :
    m9sc_09b_evBoxOk 4 ⟨1367, 1369, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_27 :
    m9sc_09b_evBoxOk 4 ⟨1369, 1371, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_28 :
    m9sc_09b_evBoxOk 4 ⟨1371, 1373, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_29 :
    m9sc_09b_evBoxOk 4 ⟨1373, 1375, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_30 :
    m9sc_09b_evBoxOk 4 ⟨1375, 1377, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_31 :
    m9sc_09b_evBoxOk 4 ⟨1377, 1379, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_32 :
    m9sc_09b_evBoxOk 4 ⟨1379, 1381, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_33 :
    m9sc_09b_evBoxOk 4 ⟨1381, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_34 :
    m9sc_09b_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_35 :
    m9sc_09b_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_36 :
    m9sc_09b_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_37 :
    m9sc_09b_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_38 :
    m9sc_09b_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_39 :
    m9sc_09b_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_40 :
    m9sc_09b_evBoxOk 4 ⟨1395, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_41 :
    m9sc_09b_evBoxOk 4 ⟨1397, 1401, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_42 :
    m9sc_09b_evBoxOk 4 ⟨1401, 1405, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_43 :
    m9sc_09b_evBoxOk 4 ⟨1405, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_44 :
    m9sc_09b_evBoxOk 4 ⟨1409, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_45 :
    m9sc_09b_evBoxOk 4 ⟨1413, 1417, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_46 :
    m9sc_09b_evBoxOk 4 ⟨1417, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_47 :
    m9sc_09b_evBoxOk 4 ⟨1421, 1425, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_48 :
    m9sc_09b_evBoxOk 4 ⟨1425, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_49 :
    m9sc_09b_evBoxOk 4 ⟨1429, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_50 :
    m9sc_09b_evBoxOk 4 ⟨1433, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_51 :
    m9sc_09b_evBoxOk 4 ⟨1437, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_52 :
    m9sc_09b_evBoxOk 4 ⟨1441, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_53 :
    m9sc_09b_evBoxOk 4 ⟨1445, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_54 :
    m9sc_09b_evBoxOk 4 ⟨1449, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_55 :
    m9sc_09b_evBoxOk 4 ⟨1453, 1457, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_56 :
    m9sc_09b_evBoxOk 4 ⟨1457, 1461, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_57 :
    m9sc_09b_evBoxOk 4 ⟨1461, 1465, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_58 :
    m9sc_09b_evBoxOk 4 ⟨1465, 1469, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_59 :
    m9sc_09b_evBoxOk 4 ⟨1469, 1473, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_60 :
    m9sc_09b_evBoxOk 4 ⟨1473, 1477, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_61 :
    m9sc_09b_evBoxOk 4 ⟨1477, 1481, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_62 :
    m9sc_09b_evBoxOk 4 ⟨1481, 1485, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_63 :
    m9sc_09b_evBoxOk 4 ⟨1485, 1489, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_64 :
    m9sc_09b_evBoxOk 4 ⟨1489, 1493, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_65 :
    m9sc_09b_evBoxOk 4 ⟨1493, 1497, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_66 :
    m9sc_09b_evBoxOk 4 ⟨1497, 1501, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_67 :
    m9sc_09b_evBoxOk 4 ⟨1501, 1505, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_68 :
    m9sc_09b_evBoxOk 4 ⟨1505, 1509, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_69 :
    m9sc_09b_evBoxOk 4 ⟨1509, 1513, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_70 :
    m9sc_09b_evBoxOk 4 ⟨1513, 1517, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_71 :
    m9sc_09b_evBoxOk 4 ⟨1517, 1521, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_72 :
    m9sc_09b_evBoxOk 4 ⟨1521, 1525, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_73 :
    m9sc_09b_evBoxOk 4 ⟨1525, 1529, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_74 :
    m9sc_09b_evBoxOk 4 ⟨1529, 1533, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_75 :
    m9sc_09b_evBoxOk 4 ⟨1533, 1537, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_76 :
    m9sc_09b_evBoxOk 4 ⟨1537, 1541, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_77 :
    m9sc_09b_evBoxOk 4 ⟨1541, 1545, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_78 :
    m9sc_09b_evBoxOk 4 ⟨1545, 1549, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_79 :
    m9sc_09b_evBoxOk 4 ⟨1549, 1553, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_80 :
    m9sc_09b_evBoxOk 4 ⟨1553, 1557, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_81 :
    m9sc_09b_evBoxOk 4 ⟨1557, 1561, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_82 :
    m9sc_09b_evBoxOk 4 ⟨1561, 1565, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_83 :
    m9sc_09b_evBoxOk 4 ⟨1565, 1569, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_84 :
    m9sc_09b_evBoxOk 4 ⟨1569, 1573, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_85 :
    m9sc_09b_evBoxOk 4 ⟨1573, 1577, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_86 :
    m9sc_09b_evBoxOk 4 ⟨1577, 1581, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_87 :
    m9sc_09b_evBoxOk 4 ⟨1581, 1585, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_88 :
    m9sc_09b_evBoxOk 4 ⟨1585, 1589, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_89 :
    m9sc_09b_evBoxOk 4 ⟨1589, 1593, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_90 :
    m9sc_09b_evBoxOk 4 ⟨1593, 1597, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_91 :
    m9sc_09b_evBoxOk 4 ⟨1597, 1601, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_92 :
    m9sc_09b_evBoxOk 4 ⟨1601, 1605, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_93 :
    m9sc_09b_evBoxOk 4 ⟨1605, 1609, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_94 :
    m9sc_09b_evBoxOk 4 ⟨1609, 1613, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_95 :
    m9sc_09b_evBoxOk 4 ⟨1613, 1617, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_96 :
    m9sc_09b_evBoxOk 4 ⟨1617, 1621, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_97 :
    m9sc_09b_evBoxOk 4 ⟨1621, 1625, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_98 :
    m9sc_09b_evBoxOk 4 ⟨1625, 1629, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_99 :
    m9sc_09b_evBoxOk 4 ⟨1629, 1633, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_100 :
    m9sc_09b_evBoxOk 4 ⟨1633, 1637, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_101 :
    m9sc_09b_evBoxOk 4 ⟨1637, 1641, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_102 :
    m9sc_09b_evBoxOk 4 ⟨1641, 1645, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_103 :
    m9sc_09b_evBoxOk 4 ⟨1645, 1649, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_104 :
    m9sc_09b_evBoxOk 4 ⟨1649, 1653, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_105 :
    m9sc_09b_evBoxOk 4 ⟨1653, 1657, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_106 :
    m9sc_09b_evBoxOk 4 ⟨1657, 1665, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_107 :
    m9sc_09b_evBoxOk 4 ⟨1665, 1673, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_108 :
    m9sc_09b_evBoxOk 4 ⟨1673, 1681, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_109 :
    m9sc_09b_evBoxOk 4 ⟨1681, 1689, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_110 :
    m9sc_09b_evBoxOk 4 ⟨1689, 1697, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_111 :
    m9sc_09b_evBoxOk 4 ⟨1697, 1705, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_112 :
    m9sc_09b_evBoxOk 4 ⟨1705, 1713, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_113 :
    m9sc_09b_evBoxOk 4 ⟨1713, 1721, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_114 :
    m9sc_09b_evBoxOk 4 ⟨1721, 1729, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_115 :
    m9sc_09b_evBoxOk 4 ⟨1729, 1737, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_116 :
    m9sc_09b_evBoxOk 4 ⟨1737, 1745, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_117 :
    m9sc_09b_evBoxOk 4 ⟨1745, 1749, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_118 :
    m9sc_09b_evBoxOk 4 ⟨1749, 1753, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_119 :
    m9sc_09b_evBoxOk 4 ⟨1753, 1757, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_120 :
    m9sc_09b_evBoxOk 4 ⟨1757, 1761, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_121 :
    m9sc_09b_evBoxOk 4 ⟨1761, 1765, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_122 :
    m9sc_09b_evBoxOk 4 ⟨1765, 1769, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_123 :
    m9sc_09b_evBoxOk 4 ⟨1769, 1773, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_124 :
    m9sc_09b_evBoxOk 4 ⟨1773, 1777, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_125 :
    m9sc_09b_evBoxOk 4 ⟨1777, 1781, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_126 :
    m9sc_09b_evBoxOk 4 ⟨1781, 1785, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_127 :
    m9sc_09b_evBoxOk 4 ⟨1785, 1789, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_128 :
    m9sc_09b_evBoxOk 4 ⟨1789, 1793, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_129 :
    m9sc_09b_evBoxOk 4 ⟨1793, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_130 :
    m9sc_09b_evBoxOk 4 ⟨1797, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_131 :
    m9sc_09b_evBoxOk 4 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_132 :
    m9sc_09b_evBoxOk 4 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_133 :
    m9sc_09b_evBoxOk 4 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_134 :
    m9sc_09b_evBoxOk 4 ⟨1813, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_135 :
    m9sc_09b_evBoxOk 4 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_136 :
    m9sc_09b_evBoxOk 4 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_137 :
    m9sc_09b_evBoxOk 4 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_138 :
    m9sc_09b_evBoxOk 4 ⟨1829, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_139 :
    m9sc_09b_evBoxOk 4 ⟨1833, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_140 :
    m9sc_09b_evBoxOk 4 ⟨1837, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_141 :
    m9sc_09b_evBoxOk 4 ⟨1841, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_142 :
    m9sc_09b_evBoxOk 4 ⟨1845, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_143 :
    m9sc_09b_evBoxOk 4 ⟨1849, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_144 :
    m9sc_09b_evBoxOk 4 ⟨1853, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_145 :
    m9sc_09b_evBoxOk 4 ⟨1857, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_146 :
    m9sc_09b_evBoxOk 4 ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_147 :
    m9sc_09b_evBoxOk 4 ⟨1865, 1869, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_148 :
    m9sc_09b_evBoxOk 4 ⟨1869, 1873, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_149 :
    m9sc_09b_evBoxOk 4 ⟨1873, 1877, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_150 :
    m9sc_09b_evBoxOk 4 ⟨1877, 1881, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_151 :
    m9sc_09b_evBoxOk 4 ⟨1881, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_152 :
    m9sc_09b_evBoxOk 4 ⟨1883, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_153 :
    m9sc_09b_evBoxOk 4 ⟨1885, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_154 :
    m9sc_09b_evBoxOk 4 ⟨1887, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_155 :
    m9sc_09b_evBoxOk 4 ⟨1889, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_156 :
    m9sc_09b_evBoxOk 4 ⟨1891, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_157 :
    m9sc_09b_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_158 :
    m9sc_09b_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_159 :
    m9sc_09b_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_160 :
    m9sc_09b_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_161 :
    m9sc_09b_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_162 :
    m9sc_09b_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_163 :
    m9sc_09b_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_164 :
    m9sc_09b_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_165 :
    m9sc_09b_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_166 :
    m9sc_09b_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_167 :
    m9sc_09b_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_168 :
    m9sc_09b_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_169 :
    m9sc_09b_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_170 :
    m9sc_09b_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_171 :
    m9sc_09b_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_172 :
    m9sc_09b_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_173 :
    m9sc_09b_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_174 :
    m9sc_09b_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_175 :
    m9sc_09b_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_176 :
    m9sc_09b_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_177 :
    m9sc_09b_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_178 :
    m9sc_09b_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_179 :
    m9sc_09b_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_180 :
    m9sc_09b_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_181 :
    m9sc_09b_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_182 :
    m9sc_09b_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_183 :
    m9sc_09b_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_184 :
    m9sc_09b_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_185 :
    m9sc_09b_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_186 :
    m9sc_09b_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_187 :
    m9sc_09b_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_188 :
    m9sc_09b_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_189 :
    m9sc_09b_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_190 :
    m9sc_09b_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_191 :
    m9sc_09b_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_192 :
    m9sc_09b_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_193 :
    m9sc_09b_evBoxOk 4 ⟨1965, 1969, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_194 :
    m9sc_09b_evBoxOk 4 ⟨1969, 1973, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_195 :
    m9sc_09b_evBoxOk 4 ⟨1973, 1977, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_196 :
    m9sc_09b_evBoxOk 4 ⟨1977, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_197 :
    m9sc_09b_evBoxOk 4 ⟨1981, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_198 :
    m9sc_09b_evBoxOk 4 ⟨1985, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_199 :
    m9sc_09b_evBoxOk 4 ⟨1989, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_200 :
    m9sc_09b_evBoxOk 4 ⟨1993, 1997, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_201 :
    m9sc_09b_evBoxOk 4 ⟨1997, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_202 :
    m9sc_09b_evBoxOk 4 ⟨2001, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_203 :
    m9sc_09b_evBoxOk 4 ⟨2005, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_204 :
    m9sc_09b_evBoxOk 4 ⟨2009, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_205 :
    m9sc_09b_evBoxOk 4 ⟨2013, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_206 :
    m9sc_09b_evBoxOk 4 ⟨2017, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_207 :
    m9sc_09b_evBoxOk 4 ⟨2021, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_208 :
    m9sc_09b_evBoxOk 4 ⟨2025, 2029, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_209 :
    m9sc_09b_evBoxOk 4 ⟨2029, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_210 :
    m9sc_09b_evBoxOk 4 ⟨2033, 2037, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_211 :
    m9sc_09b_evBoxOk 4 ⟨2037, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_212 :
    m9sc_09b_evBoxOk 4 ⟨2041, 2045, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_213 :
    m9sc_09b_evBoxOk 4 ⟨2045, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_214 :
    m9sc_09b_evBoxOk 4 ⟨2049, 2053, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_215 :
    m9sc_09b_evBoxOk 4 ⟨2053, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_216 :
    m9sc_09b_evBoxOk 4 ⟨2057, 2061, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_217 :
    m9sc_09b_evBoxOk 4 ⟨2061, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_218 :
    m9sc_09b_evBoxOk 4 ⟨2065, 2069, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_219 :
    m9sc_09b_evBoxOk 4 ⟨2069, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_220 :
    m9sc_09b_evBoxOk 4 ⟨2073, 2077, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_221 :
    m9sc_09b_evBoxOk 4 ⟨2077, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_222 :
    m9sc_09b_evBoxOk 4 ⟨2081, 2085, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_223 :
    m9sc_09b_evBoxOk 4 ⟨2085, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_224 :
    m9sc_09b_evBoxOk 4 ⟨2089, 2093, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_225 :
    m9sc_09b_evBoxOk 4 ⟨2093, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_226 :
    m9sc_09b_evBoxOk 4 ⟨2097, 2101, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_227 :
    m9sc_09b_evBoxOk 4 ⟨2101, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_228 :
    m9sc_09b_evBoxOk 4 ⟨2105, 2109, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_229 :
    m9sc_09b_evBoxOk 4 ⟨2109, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_230 :
    m9sc_09b_evBoxOk 4 ⟨2113, 2117, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_231 :
    m9sc_09b_evBoxOk 4 ⟨2117, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_232 :
    m9sc_09b_evBoxOk 4 ⟨2121, 2125, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_233 :
    m9sc_09b_evBoxOk 4 ⟨2125, 2133, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_234 :
    m9sc_09b_evBoxOk 4 ⟨2133, 2141, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_235 :
    m9sc_09b_evBoxOk 4 ⟨2141, 2149, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_236 :
    m9sc_09b_evBoxOk 4 ⟨2149, 2157, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_237 :
    m9sc_09b_evBoxOk 4 ⟨2157, 2165, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_238 :
    m9sc_09b_evBoxOk 4 ⟨2165, 2173, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_239 :
    m9sc_09b_evBoxOk 4 ⟨2173, 2181, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_240 :
    m9sc_09b_evBoxOk 4 ⟨2181, 2189, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_241 :
    m9sc_09b_evBoxOk 4 ⟨2189, 2197, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_242 :
    m9sc_09b_evBoxOk 4 ⟨2197, 2205, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_243 :
    m9sc_09b_evBoxOk 4 ⟨2205, 2213, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_244 :
    m9sc_09b_evBoxOk 4 ⟨2213, 2221, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_245 :
    m9sc_09b_evBoxOk 4 ⟨2221, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_246 :
    m9sc_09b_evBoxOk 4 ⟨2229, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_247 :
    m9sc_09b_evBoxOk 4 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_248 :
    m9sc_09b_evBoxOk 4 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_249 :
    m9sc_09b_evBoxOk 4 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_250 :
    m9sc_09b_evBoxOk 4 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_251 :
    m9sc_09b_evBoxOk 4 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_252 :
    m9sc_09b_evBoxOk 4 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_253 :
    m9sc_09b_evBoxOk 4 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_254 :
    m9sc_09b_evBoxOk 4 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_255 :
    m9sc_09b_evBoxOk 4 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_256 :
    m9sc_09b_evBoxOk 4 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_257 :
    m9sc_09b_evBoxOk 4 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_258 :
    m9sc_09b_evBoxOk 4 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_259 :
    m9sc_09b_evBoxOk 4 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_260 :
    m9sc_09b_evBoxOk 4 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_261 :
    m9sc_09b_evBoxOk 4 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_262 :
    m9sc_09b_evBoxOk 4 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_263 :
    m9sc_09b_evBoxOk 4 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_264 :
    m9sc_09b_evBoxOk 4 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_265 :
    m9sc_09b_evBoxOk 4 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_266 :
    m9sc_09b_evBoxOk 4 ⟨2389, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_267 :
    m9sc_09b_evBoxOk 4 ⟨2397, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_268 :
    m9sc_09b_evBoxOk 4 ⟨2405, 2413, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_269 :
    m9sc_09b_evBoxOk 4 ⟨2413, 2421, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_270 :
    m9sc_09b_evBoxOk 4 ⟨2421, 2429, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_271 :
    m9sc_09b_evBoxOk 4 ⟨2429, 2437, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_272 :
    m9sc_09b_evBoxOk 4 ⟨2437, 2445, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_273 :
    m9sc_09b_evBoxOk 4 ⟨2445, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_274 :
    m9sc_09b_evBoxOk 4 ⟨2453, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_275 :
    m9sc_09b_evBoxOk 4 ⟨2461, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_276 :
    m9sc_09b_evBoxOk 4 ⟨2469, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_277 :
    m9sc_09b_evBoxOk 4 ⟨2477, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_278 :
    m9sc_09b_evBoxOk 4 ⟨2485, 2493, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_279 :
    m9sc_09b_evBoxOk 4 ⟨2493, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_280 :
    m9sc_09b_evBoxOk 4 ⟨2497, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_281 :
    m9sc_09b_evBoxOk 4 ⟨2501, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_282 :
    m9sc_09b_evBoxOk 4 ⟨2505, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_283 :
    m9sc_09b_evBoxOk 4 ⟨2509, 2513, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_284 :
    m9sc_09b_evBoxOk 4 ⟨2513, 2517, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_285 :
    m9sc_09b_evBoxOk 4 ⟨2517, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_286 :
    m9sc_09b_evBoxOk 4 ⟨2521, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_287 :
    m9sc_09b_evBoxOk 4 ⟨2525, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_288 :
    m9sc_09b_evBoxOk 4 ⟨2529, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_289 :
    m9sc_09b_evBoxOk 4 ⟨2533, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_290 :
    m9sc_09b_evBoxOk 4 ⟨2537, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_291 :
    m9sc_09b_evBoxOk 4 ⟨2541, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_292 :
    m9sc_09b_evBoxOk 4 ⟨2545, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_293 :
    m9sc_09b_evBoxOk 4 ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_294 :
    m9sc_09b_evBoxOk 4 ⟨2553, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_295 :
    m9sc_09b_evBoxOk 4 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_296 :
    m9sc_09b_evBoxOk 4 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_297 :
    m9sc_09b_evBoxOk 4 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_298 :
    m9sc_09b_evBoxOk 4 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_299 :
    m9sc_09b_evBoxOk 4 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_300 :
    m9sc_09b_evBoxOk 4 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_301 :
    m9sc_09b_evBoxOk 4 ⟨2581, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_302 :
    m9sc_09b_evBoxOk 4 ⟨2585, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_303 :
    m9sc_09b_evBoxOk 4 ⟨2589, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_304 :
    m9sc_09b_evBoxOk 4 ⟨2593, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_305 :
    m9sc_09b_evBoxOk 4 ⟨2597, 2601, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_306 :
    m9sc_09b_evBoxOk 4 ⟨2601, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_307 :
    m9sc_09b_evBoxOk 4 ⟨2605, 2609, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_308 :
    m9sc_09b_evBoxOk 4 ⟨2609, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_309 :
    m9sc_09b_evBoxOk 4 ⟨2613, 2617, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_310 :
    m9sc_09b_evBoxOk 4 ⟨2617, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_311 :
    m9sc_09b_evBoxOk 4 ⟨2621, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_312 :
    m9sc_09b_evBoxOk 4 ⟨2625, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_313 :
    m9sc_09b_evBoxOk 4 ⟨2629, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_314 :
    m9sc_09b_evBoxOk 4 ⟨2633, 2637, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_315 :
    m9sc_09b_evBoxOk 4 ⟨2637, 2641, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_316 :
    m9sc_09b_evBoxOk 4 ⟨2641, 2645, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_317 :
    m9sc_09b_evBoxOk 4 ⟨2645, 2649, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_318 :
    m9sc_09b_evBoxOk 4 ⟨2649, 2653, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_319 :
    m9sc_09b_evBoxOk 4 ⟨2653, 2657, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_320 :
    m9sc_09b_evBoxOk 4 ⟨2657, 2661, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_321 :
    m9sc_09b_evBoxOk 4 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_322 :
    m9sc_09b_evBoxOk 4 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_323 :
    m9sc_09b_evBoxOk 4 ⟨2669, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_324 :
    m9sc_09b_evBoxOk 4 ⟨2673, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_325 :
    m9sc_09b_evBoxOk 4 ⟨2677, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_326 :
    m9sc_09b_evBoxOk 4 ⟨2681, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_327 :
    m9sc_09b_evBoxOk 4 ⟨2685, 2689, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_328 :
    m9sc_09b_evBoxOk 4 ⟨2689, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_329 :
    m9sc_09b_evBoxOk 4 ⟨2693, 2697, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_330 :
    m9sc_09b_evBoxOk 4 ⟨2697, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_331 :
    m9sc_09b_evBoxOk 4 ⟨2701, 2705, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_332 :
    m9sc_09b_evBoxOk 4 ⟨2705, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_333 :
    m9sc_09b_evBoxOk 4 ⟨2709, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_334 :
    m9sc_09b_evBoxOk 4 ⟨2713, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_335 :
    m9sc_09b_evBoxOk 4 ⟨2717, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_336 :
    m9sc_09b_evBoxOk 4 ⟨2721, 2729, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_337 :
    m9sc_09b_evBoxOk 4 ⟨2729, 2737, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_338 :
    m9sc_09b_evBoxOk 4 ⟨2737, 2745, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_339 :
    m9sc_09b_evBoxOk 4 ⟨2745, 2753, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_340 :
    m9sc_09b_evBoxOk 4 ⟨2753, 2761, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_341 :
    m9sc_09b_evBoxOk 4 ⟨2761, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_342 :
    m9sc_09b_evBoxOk 4 ⟨2769, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_343 :
    m9sc_09b_evBoxOk 4 ⟨2777, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_344 :
    m9sc_09b_evBoxOk 4 ⟨2785, 2793, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_345 :
    m9sc_09b_evBoxOk 4 ⟨2793, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_346 :
    m9sc_09b_evBoxOk 4 ⟨2801, 2809, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_347 :
    m9sc_09b_evBoxOk 4 ⟨2809, 2817, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_348 :
    m9sc_09b_evBoxOk 4 ⟨2817, 2825, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_349 :
    m9sc_09b_evBoxOk 4 ⟨2825, 2833, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_350 :
    m9sc_09b_evBoxOk 4 ⟨2833, 2841, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_351 :
    m9sc_09b_evBoxOk 4 ⟨2841, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_352 :
    m9sc_09b_evBoxOk 4 ⟨2849, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_353 :
    m9sc_09b_evBoxOk 4 ⟨2857, 2865, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_354 :
    m9sc_09b_evBoxOk 4 ⟨2865, 2873, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_355 :
    m9sc_09b_evBoxOk 4 ⟨2873, 2881, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_356 :
    m9sc_09b_evBoxOk 4 ⟨2881, 2889, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_357 :
    m9sc_09b_evBoxOk 4 ⟨2889, 2905, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_358 :
    m9sc_09b_evBoxOk 4 ⟨2905, 2921, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_359 :
    m9sc_09b_evBoxOk 4 ⟨2921, 2937, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_360 :
    m9sc_09b_evBoxOk 4 ⟨2937, 2953, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_361 :
    m9sc_09b_evBoxOk 4 ⟨2953, 2969, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_362 :
    m9sc_09b_evBoxOk 4 ⟨2969, 2985, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_363 :
    m9sc_09b_evBoxOk 4 ⟨2985, 3001, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_364 :
    m9sc_09b_evBoxOk 4 ⟨3001, 3017, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_365 :
    m9sc_09b_evBoxOk 4 ⟨3017, 3033, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_366 :
    m9sc_09b_evBoxOk 4 ⟨3033, 3049, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_367 :
    m9sc_09b_evBoxOk 4 ⟨3049, 3065, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_368 :
    m9sc_09b_evBoxOk 4 ⟨3065, 3081, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_369 :
    m9sc_09b_evBoxOk 4 ⟨3081, 3097, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_370 :
    m9sc_09b_evBoxOk 4 ⟨3097, 3113, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_371 :
    m9sc_09b_evBoxOk 4 ⟨3113, 3129, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_372 :
    m9sc_09b_evBoxOk 4 ⟨3129, 3145, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_373 :
    m9sc_09b_evBoxOk 4 ⟨3145, 3161, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_374 :
    m9sc_09b_evBoxOk 4 ⟨3161, 3177, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_375 :
    m9sc_09b_evBoxOk 4 ⟨3177, 3193, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_376 :
    m9sc_09b_evBoxOk 4 ⟨3193, 3209, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_377 :
    m9sc_09b_evBoxOk 4 ⟨3209, 3241, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_378 :
    m9sc_09b_evBoxOk 4 ⟨3241, 3273, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_379 :
    m9sc_09b_evBoxOk 4 ⟨3273, 3305, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_380 :
    m9sc_09b_evBoxOk 4 ⟨3305, 3337, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_381 :
    m9sc_09b_evBoxOk 4 ⟨3337, 3369, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_382 :
    m9sc_09b_evBoxOk 4 ⟨3369, 3401, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_383 :
    m9sc_09b_evBoxOk 4 ⟨3401, 3433, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_384 :
    m9sc_09b_evBoxOk 4 ⟨3433, 3465, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_385 :
    m9sc_09b_evBoxOk 4 ⟨3465, 3497, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_386 :
    m9sc_09b_evBoxOk 4 ⟨3497, 3529, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_387 :
    m9sc_09b_evBoxOk 4 ⟨3529, 3561, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_388 :
    m9sc_09b_evBoxOk 4 ⟨3561, 3593, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_389 :
    m9sc_09b_evBoxOk 4 ⟨3593, 3625, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_390 :
    m9sc_09b_evBoxOk 4 ⟨3625, 3657, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_391 :
    m9sc_09b_evBoxOk 4 ⟨3657, 3689, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_392 :
    m9sc_09b_evBoxOk 4 ⟨3689, 3721, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_393 :
    m9sc_09b_evBoxOk 4 ⟨3721, 3753, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_394 :
    m9sc_09b_evBoxOk 4 ⟨3753, 3785, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_395 :
    m9sc_09b_evBoxOk 4 ⟨3785, 3817, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_396 :
    m9sc_09b_evBoxOk 4 ⟨3817, 3849, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_397 :
    m9sc_09b_evBoxOk 4 ⟨3849, 3881, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_398 :
    m9sc_09b_evBoxOk 4 ⟨3881, 3945, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_399 :
    m9sc_09b_evBoxOk 4 ⟨3945, 4009, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_400 :
    m9sc_09b_evBoxOk 4 ⟨4009, 4073, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_401 :
    m9sc_09b_evBoxOk 4 ⟨4073, 4137, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_402 :
    m9sc_09b_evBoxOk 4 ⟨4137, 4201, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_403 :
    m9sc_09b_evBoxOk 4 ⟨4201, 4265, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_404 :
    m9sc_09b_evBoxOk 4 ⟨4265, 4329, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_405 :
    m9sc_09b_evBoxOk 4 ⟨4329, 4393, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_406 :
    m9sc_09b_evBoxOk 4 ⟨4393, 4457, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_407 :
    m9sc_09b_evBoxOk 4 ⟨4457, 4521, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_408 :
    m9sc_09b_evBoxOk 4 ⟨4521, 4585, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_409 :
    m9sc_09b_evBoxOk 4 ⟨4585, 4649, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_410 :
    m9sc_09b_evBoxOk 4 ⟨4649, 4713, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_411 :
    m9sc_09b_evBoxOk 4 ⟨4713, 4777, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_412 :
    m9sc_09b_evBoxOk 4 ⟨4777, 4841, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_413 :
    m9sc_09b_evBoxOk 4 ⟨4841, 4905, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_414 :
    m9sc_09b_evBoxOk 4 ⟨4905, 4969, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_415 :
    m9sc_09b_evBoxOk 4 ⟨4969, 5033, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_416 :
    m9sc_09b_evBoxOk 4 ⟨5033, 5097, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_417 :
    m9sc_09b_evBoxOk 4 ⟨5097, 5161, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_418 :
    m9sc_09b_evBoxOk 4 ⟨5161, 5225, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_419 :
    m9sc_09b_evBoxOk 4 ⟨5225, 5289, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_420 :
    m9sc_09b_evBoxOk 4 ⟨5289, 5417, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_421 :
    m9sc_09b_evBoxOk 4 ⟨5417, 5545, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_422 :
    m9sc_09b_evBoxOk 4 ⟨5545, 5673, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_423 :
    m9sc_09b_evBoxOk 4 ⟨5673, 5801, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_424 :
    m9sc_09b_evBoxOk 4 ⟨5801, 5929, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_425 :
    m9sc_09b_evBoxOk 4 ⟨5929, 6057, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_426 :
    m9sc_09b_evBoxOk 4 ⟨6057, 6185, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_427 :
    m9sc_09b_evBoxOk 4 ⟨6185, 6313, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_428 :
    m9sc_09b_evBoxOk 4 ⟨6313, 6441, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_429 :
    m9sc_09b_evBoxOk 4 ⟨6441, 6569, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_430 :
    m9sc_09b_evBoxOk 4 ⟨6569, 6697, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_431 :
    m9sc_09b_evBoxOk 4 ⟨6697, 6825, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_432 :
    m9sc_09b_evBoxOk 4 ⟨6825, 6953, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_433 :
    m9sc_09b_evBoxOk 4 ⟨6953, 7081, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_434 :
    m9sc_09b_evBoxOk 4 ⟨7081, 7209, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_435 :
    m9sc_09b_evBoxOk 4 ⟨7209, 7337, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_436 :
    m9sc_09b_evBoxOk 4 ⟨7337, 7465, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_437 :
    m9sc_09b_evBoxOk 4 ⟨7465, 7593, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_438 :
    m9sc_09b_evBoxOk 4 ⟨7593, 7721, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_439 :
    m9sc_09b_evBoxOk 4 ⟨7721, 7849, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_440 :
    m9sc_09b_evBoxOk 4 ⟨7849, 7977, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_441 :
    m9sc_09b_evBoxOk 4 ⟨7977, 8105, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_442 :
    m9sc_09b_evBoxOk 4 ⟨8105, 8233, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_443 :
    m9sc_09b_evBoxOk 4 ⟨8233, 8489, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_444 :
    m9sc_09b_evBoxOk 4 ⟨8489, 8745, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_445 :
    m9sc_09b_evBoxOk 4 ⟨8745, 9001, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_446 :
    m9sc_09b_evBoxOk 4 ⟨9001, 9257, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_447 :
    m9sc_09b_evBoxOk 4 ⟨9257, 9513, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_448 :
    m9sc_09b_evBoxOk 4 ⟨9513, 9769, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_449 :
    m9sc_09b_evBoxOk 4 ⟨9769, 10025, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_450 :
    m9sc_09b_evBoxOk 4 ⟨10025, 10281, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_451 :
    m9sc_09b_evBoxOk 4 ⟨10281, 10537, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_452 :
    m9sc_09b_evBoxOk 4 ⟨10537, 10793, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_453 :
    m9sc_09b_evBoxOk 4 ⟨10793, 11049, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_454 :
    m9sc_09b_evBoxOk 4 ⟨11049, 11305, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_455 :
    m9sc_09b_evBoxOk 4 ⟨11305, 11561, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_456 :
    m9sc_09b_evBoxOk 4 ⟨11561, 11817, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_457 :
    m9sc_09b_evBoxOk 4 ⟨23634, 24105, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_458 :
    m9sc_09b_evBoxOk 4 ⟨24105, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_09b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      1473 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      5 1 (m9sc_09b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_59 <|
  hr
private theorem m9sc_09b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      1757 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      1473 256 (m9sc_09b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_119 <|
  hr
private theorem m9sc_09b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      1939 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      1757 256 (m9sc_09b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_179 <|
  hr
private theorem m9sc_09b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      2181 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      1939 256 (m9sc_09b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_239 <|
  hr
private theorem m9sc_09b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      2577 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      2181 256 (m9sc_09b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_299 <|
  hr
private theorem m9sc_09b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      2937 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      2577 256 (m9sc_09b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_359 <|
  hr
private theorem m9sc_09b_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      5289 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      2937 256 (m9sc_09b_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_419 <|
  hr
private theorem m9sc_09b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      5289 256 m9sc_09b_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_ev4_458 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sc_09b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_m11 m9sc_09b_m12 m9sc_09b_m22
      m9sc_09b_m11Col m9sc_09b_m12Col m9sc_09b_m22Col
      m9sc_09b_hsI m9sc_09b_hσI m9sc_09b_heI
      4 48 1
      5 1 m9sc_09b_ev4_boxes = true :=
  m9sc_09b_ev4_ok_s0 <|
  m9sc_09b_ev4_ok_s1 <|
  m9sc_09b_ev4_ok_s2 <|
  m9sc_09b_ev4_ok_s3 <|
  m9sc_09b_ev4_ok_s4 <|
  m9sc_09b_ev4_ok_s5 <|
  m9sc_09b_ev4_ok_s6 <|
  m9sc_09b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
