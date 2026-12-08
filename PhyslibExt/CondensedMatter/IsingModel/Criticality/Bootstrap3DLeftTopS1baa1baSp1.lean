/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1baCore

/-!
# Single Spin Chunk 1 for `[0.50178125, 0.501828125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1baa1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1ba_sp4_0 :
    ltS1baa1ba_boxOk 4 ⟨2560, 2561, 512, 33, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_1 :
    ltS1baa1ba_boxOk 4 ⟨2561, 2562, 512, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_2 :
    ltS1baa1ba_boxOk 4 ⟨2562, 2563, 512, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_3 :
    ltS1baa1ba_boxOk 4 ⟨2563, 2564, 512, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_4 :
    ltS1baa1ba_boxOk 4 ⟨1282, 1283, 256, 33, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_5 :
    ltS1baa1ba_boxOk 4 ⟨1283, 1284, 256, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_6 :
    ltS1baa1ba_boxOk 4 ⟨1284, 1285, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_7 :
    ltS1baa1ba_boxOk 4 ⟨1285, 1286, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_8 :
    ltS1baa1ba_boxOk 4 ⟨1286, 1287, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_9 :
    ltS1baa1ba_boxOk 4 ⟨1287, 1288, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_10 :
    ltS1baa1ba_boxOk 4 ⟨1288, 1289, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_11 :
    ltS1baa1ba_boxOk 4 ⟨1289, 1290, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_12 :
    ltS1baa1ba_boxOk 4 ⟨1290, 1291, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_13 :
    ltS1baa1ba_boxOk 4 ⟨1291, 1292, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_14 :
    ltS1baa1ba_boxOk 4 ⟨1292, 1293, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_15 :
    ltS1baa1ba_boxOk 4 ⟨1293, 1295, 256, 33, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_16 :
    ltS1baa1ba_boxOk 4 ⟨1295, 1297, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_17 :
    ltS1baa1ba_boxOk 4 ⟨1297, 1299, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_18 :
    ltS1baa1ba_boxOk 4 ⟨1299, 1301, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_19 :
    ltS1baa1ba_boxOk 4 ⟨1301, 1303, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_20 :
    ltS1baa1ba_boxOk 4 ⟨1303, 1305, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_21 :
    ltS1baa1ba_boxOk 4 ⟨1305, 1307, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_22 :
    ltS1baa1ba_boxOk 4 ⟨1307, 1309, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_23 :
    ltS1baa1ba_boxOk 4 ⟨1309, 1311, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_24 :
    ltS1baa1ba_boxOk 4 ⟨1311, 1313, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_25 :
    ltS1baa1ba_boxOk 4 ⟨1313, 1315, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_26 :
    ltS1baa1ba_boxOk 4 ⟨1315, 1317, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_27 :
    ltS1baa1ba_boxOk 4 ⟨1317, 1319, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_28 :
    ltS1baa1ba_boxOk 4 ⟨1319, 1321, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_29 :
    ltS1baa1ba_boxOk 4 ⟨1321, 1323, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_30 :
    ltS1baa1ba_boxOk 4 ⟨1323, 1325, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_31 :
    ltS1baa1ba_boxOk 4 ⟨1325, 1327, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_32 :
    ltS1baa1ba_boxOk 4 ⟨1327, 1329, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_33 :
    ltS1baa1ba_boxOk 4 ⟨1329, 1331, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_34 :
    ltS1baa1ba_boxOk 4 ⟨1331, 1333, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_35 :
    ltS1baa1ba_boxOk 4 ⟨1333, 1335, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_36 :
    ltS1baa1ba_boxOk 4 ⟨1335, 1337, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_37 :
    ltS1baa1ba_boxOk 4 ⟨1337, 1339, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_38 :
    ltS1baa1ba_boxOk 4 ⟨1339, 1341, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_39 :
    ltS1baa1ba_boxOk 4 ⟨1341, 1345, 256, 33, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_40 :
    ltS1baa1ba_boxOk 4 ⟨1345, 1349, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_41 :
    ltS1baa1ba_boxOk 4 ⟨1349, 1353, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_42 :
    ltS1baa1ba_boxOk 4 ⟨1353, 1357, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_43 :
    ltS1baa1ba_boxOk 4 ⟨1357, 1361, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_44 :
    ltS1baa1ba_boxOk 4 ⟨1361, 1365, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_45 :
    ltS1baa1ba_boxOk 4 ⟨1365, 1369, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_46 :
    ltS1baa1ba_boxOk 4 ⟨1369, 1373, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_47 :
    ltS1baa1ba_boxOk 4 ⟨1373, 1377, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_48 :
    ltS1baa1ba_boxOk 4 ⟨1377, 1381, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_49 :
    ltS1baa1ba_boxOk 4 ⟨1381, 1385, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_50 :
    ltS1baa1ba_boxOk 4 ⟨1385, 1389, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_51 :
    ltS1baa1ba_boxOk 4 ⟨1389, 1393, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_52 :
    ltS1baa1ba_boxOk 4 ⟨1393, 1397, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_53 :
    ltS1baa1ba_boxOk 4 ⟨1397, 1401, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_54 :
    ltS1baa1ba_boxOk 4 ⟨1401, 1405, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_55 :
    ltS1baa1ba_boxOk 4 ⟨1405, 1409, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_56 :
    ltS1baa1ba_boxOk 4 ⟨1409, 1413, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_57 :
    ltS1baa1ba_boxOk 4 ⟨1413, 1417, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_58 :
    ltS1baa1ba_boxOk 4 ⟨1417, 1421, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_59 :
    ltS1baa1ba_boxOk 4 ⟨1421, 1425, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_60 :
    ltS1baa1ba_boxOk 4 ⟨1425, 1429, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_61 :
    ltS1baa1ba_boxOk 4 ⟨1429, 1433, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_62 :
    ltS1baa1ba_boxOk 4 ⟨1433, 1437, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_63 :
    ltS1baa1ba_boxOk 4 ⟨1437, 1441, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_64 :
    ltS1baa1ba_boxOk 4 ⟨1441, 1445, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_65 :
    ltS1baa1ba_boxOk 4 ⟨1445, 1449, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_66 :
    ltS1baa1ba_boxOk 4 ⟨1449, 1453, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_67 :
    ltS1baa1ba_boxOk 4 ⟨1453, 1457, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_68 :
    ltS1baa1ba_boxOk 4 ⟨1457, 1461, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_69 :
    ltS1baa1ba_boxOk 4 ⟨1461, 1465, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_70 :
    ltS1baa1ba_boxOk 4 ⟨1465, 1469, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_71 :
    ltS1baa1ba_boxOk 4 ⟨1469, 1473, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_72 :
    ltS1baa1ba_boxOk 4 ⟨1473, 1477, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_73 :
    ltS1baa1ba_boxOk 4 ⟨1477, 1481, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_74 :
    ltS1baa1ba_boxOk 4 ⟨1481, 1485, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_75 :
    ltS1baa1ba_boxOk 4 ⟨1485, 1489, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_76 :
    ltS1baa1ba_boxOk 4 ⟨1489, 1493, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_77 :
    ltS1baa1ba_boxOk 4 ⟨1493, 1497, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_78 :
    ltS1baa1ba_boxOk 4 ⟨1497, 1501, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_79 :
    ltS1baa1ba_boxOk 4 ⟨1501, 1505, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_80 :
    ltS1baa1ba_boxOk 4 ⟨1505, 1509, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_81 :
    ltS1baa1ba_boxOk 4 ⟨1509, 1513, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_82 :
    ltS1baa1ba_boxOk 4 ⟨1513, 1517, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_83 :
    ltS1baa1ba_boxOk 4 ⟨1517, 1521, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_84 :
    ltS1baa1ba_boxOk 4 ⟨1521, 1525, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_85 :
    ltS1baa1ba_boxOk 4 ⟨1525, 1529, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_86 :
    ltS1baa1ba_boxOk 4 ⟨1529, 1533, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_87 :
    ltS1baa1ba_boxOk 4 ⟨1533, 1537, 256, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_88 :
    ltS1baa1ba_boxOk 4 ⟨1537, 1541, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_89 :
    ltS1baa1ba_boxOk 4 ⟨1541, 1545, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_90 :
    ltS1baa1ba_boxOk 4 ⟨1545, 1549, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_91 :
    ltS1baa1ba_boxOk 4 ⟨1549, 1553, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_92 :
    ltS1baa1ba_boxOk 4 ⟨1553, 1557, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_93 :
    ltS1baa1ba_boxOk 4 ⟨1557, 1561, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_94 :
    ltS1baa1ba_boxOk 4 ⟨1561, 1565, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_95 :
    ltS1baa1ba_boxOk 4 ⟨1565, 1569, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_96 :
    ltS1baa1ba_boxOk 4 ⟨1569, 1573, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_97 :
    ltS1baa1ba_boxOk 4 ⟨1573, 1577, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_98 :
    ltS1baa1ba_boxOk 4 ⟨1577, 1581, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_99 :
    ltS1baa1ba_boxOk 4 ⟨1581, 1585, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_100 :
    ltS1baa1ba_boxOk 4 ⟨1585, 1589, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_101 :
    ltS1baa1ba_boxOk 4 ⟨1589, 1593, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_102 :
    ltS1baa1ba_boxOk 4 ⟨1593, 1597, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_103 :
    ltS1baa1ba_boxOk 4 ⟨1597, 1601, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_104 :
    ltS1baa1ba_boxOk 4 ⟨1601, 1605, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_105 :
    ltS1baa1ba_boxOk 4 ⟨1605, 1609, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_106 :
    ltS1baa1ba_boxOk 4 ⟨1609, 1613, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_107 :
    ltS1baa1ba_boxOk 4 ⟨1613, 1617, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_108 :
    ltS1baa1ba_boxOk 4 ⟨1617, 1621, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_109 :
    ltS1baa1ba_boxOk 4 ⟨1621, 1625, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_110 :
    ltS1baa1ba_boxOk 4 ⟨1625, 1629, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_111 :
    ltS1baa1ba_boxOk 4 ⟨1629, 1633, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_112 :
    ltS1baa1ba_boxOk 4 ⟨1633, 1637, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_113 :
    ltS1baa1ba_boxOk 4 ⟨1637, 1641, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_114 :
    ltS1baa1ba_boxOk 4 ⟨1641, 1645, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_115 :
    ltS1baa1ba_boxOk 4 ⟨1645, 1649, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_116 :
    ltS1baa1ba_boxOk 4 ⟨1649, 1653, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_117 :
    ltS1baa1ba_boxOk 4 ⟨1653, 1657, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_118 :
    ltS1baa1ba_boxOk 4 ⟨1657, 1661, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_119 :
    ltS1baa1ba_boxOk 4 ⟨1661, 1665, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_120 :
    ltS1baa1ba_boxOk 4 ⟨1665, 1669, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_121 :
    ltS1baa1ba_boxOk 4 ⟨1669, 1673, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_122 :
    ltS1baa1ba_boxOk 4 ⟨1673, 1677, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_123 :
    ltS1baa1ba_boxOk 4 ⟨1677, 1681, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_124 :
    ltS1baa1ba_boxOk 4 ⟨1681, 1685, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_125 :
    ltS1baa1ba_boxOk 4 ⟨1685, 1689, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_126 :
    ltS1baa1ba_boxOk 4 ⟨1689, 1693, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_127 :
    ltS1baa1ba_boxOk 4 ⟨1693, 1697, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_128 :
    ltS1baa1ba_boxOk 4 ⟨1697, 1701, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_129 :
    ltS1baa1ba_boxOk 4 ⟨1701, 1705, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_130 :
    ltS1baa1ba_boxOk 4 ⟨1705, 1709, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_131 :
    ltS1baa1ba_boxOk 4 ⟨1709, 1713, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_132 :
    ltS1baa1ba_boxOk 4 ⟨1713, 1715, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_133 :
    ltS1baa1ba_boxOk 4 ⟨1715, 1717, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_134 :
    ltS1baa1ba_boxOk 4 ⟨1717, 1719, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_135 :
    ltS1baa1ba_boxOk 4 ⟨1719, 1721, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_136 :
    ltS1baa1ba_boxOk 4 ⟨1721, 1723, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_137 :
    ltS1baa1ba_boxOk 4 ⟨1723, 1725, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_138 :
    ltS1baa1ba_boxOk 4 ⟨1725, 1727, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_139 :
    ltS1baa1ba_boxOk 4 ⟨1727, 1729, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_140 :
    ltS1baa1ba_boxOk 4 ⟨1729, 1731, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_141 :
    ltS1baa1ba_boxOk 4 ⟨1731, 1733, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_142 :
    ltS1baa1ba_boxOk 4 ⟨1733, 1735, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_143 :
    ltS1baa1ba_boxOk 4 ⟨1735, 1737, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_144 :
    ltS1baa1ba_boxOk 4 ⟨1737, 1739, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_145 :
    ltS1baa1ba_boxOk 4 ⟨1739, 1741, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_146 :
    ltS1baa1ba_boxOk 4 ⟨1741, 1743, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_147 :
    ltS1baa1ba_boxOk 4 ⟨1743, 1745, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_148 :
    ltS1baa1ba_boxOk 4 ⟨1745, 1747, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_149 :
    ltS1baa1ba_boxOk 4 ⟨1747, 1749, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_150 :
    ltS1baa1ba_boxOk 4 ⟨1749, 1751, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_151 :
    ltS1baa1ba_boxOk 4 ⟨1751, 1753, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_152 :
    ltS1baa1ba_boxOk 4 ⟨1753, 1755, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_153 :
    ltS1baa1ba_boxOk 4 ⟨1755, 1757, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_154 :
    ltS1baa1ba_boxOk 4 ⟨1757, 1759, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_155 :
    ltS1baa1ba_boxOk 4 ⟨1759, 1761, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_156 :
    ltS1baa1ba_boxOk 4 ⟨1761, 1763, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_157 :
    ltS1baa1ba_boxOk 4 ⟨1763, 1765, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_158 :
    ltS1baa1ba_boxOk 4 ⟨1765, 1767, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_159 :
    ltS1baa1ba_boxOk 4 ⟨1767, 1769, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_160 :
    ltS1baa1ba_boxOk 4 ⟨1769, 1771, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_161 :
    ltS1baa1ba_boxOk 4 ⟨1771, 1773, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_162 :
    ltS1baa1ba_boxOk 4 ⟨1773, 1775, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_163 :
    ltS1baa1ba_boxOk 4 ⟨1775, 1777, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_164 :
    ltS1baa1ba_boxOk 4 ⟨1777, 1779, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_165 :
    ltS1baa1ba_boxOk 4 ⟨1779, 1781, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_166 :
    ltS1baa1ba_boxOk 4 ⟨1781, 1783, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_167 :
    ltS1baa1ba_boxOk 4 ⟨1783, 1785, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_168 :
    ltS1baa1ba_boxOk 4 ⟨1785, 1787, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_169 :
    ltS1baa1ba_boxOk 4 ⟨1787, 1791, 256, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_170 :
    ltS1baa1ba_boxOk 4 ⟨1791, 1795, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_171 :
    ltS1baa1ba_boxOk 4 ⟨1795, 1799, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_172 :
    ltS1baa1ba_boxOk 4 ⟨1799, 1803, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_173 :
    ltS1baa1ba_boxOk 4 ⟨1803, 1807, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_174 :
    ltS1baa1ba_boxOk 4 ⟨1807, 1811, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_175 :
    ltS1baa1ba_boxOk 4 ⟨1811, 1815, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_176 :
    ltS1baa1ba_boxOk 4 ⟨1815, 1819, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_177 :
    ltS1baa1ba_boxOk 4 ⟨1819, 1823, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_178 :
    ltS1baa1ba_boxOk 4 ⟨1823, 1827, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_179 :
    ltS1baa1ba_boxOk 4 ⟨1827, 1831, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_180 :
    ltS1baa1ba_boxOk 4 ⟨1831, 1835, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_181 :
    ltS1baa1ba_boxOk 4 ⟨1835, 1839, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_182 :
    ltS1baa1ba_boxOk 4 ⟨1839, 1843, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_183 :
    ltS1baa1ba_boxOk 4 ⟨1843, 1847, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_184 :
    ltS1baa1ba_boxOk 4 ⟨1847, 1851, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_185 :
    ltS1baa1ba_boxOk 4 ⟨1851, 1855, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_186 :
    ltS1baa1ba_boxOk 4 ⟨1855, 1859, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_187 :
    ltS1baa1ba_boxOk 4 ⟨1859, 1863, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_188 :
    ltS1baa1ba_boxOk 4 ⟨1863, 1867, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_189 :
    ltS1baa1ba_boxOk 4 ⟨1867, 1871, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_190 :
    ltS1baa1ba_boxOk 4 ⟨1871, 1875, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_191 :
    ltS1baa1ba_boxOk 4 ⟨1875, 1879, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_192 :
    ltS1baa1ba_boxOk 4 ⟨1879, 1883, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_193 :
    ltS1baa1ba_boxOk 4 ⟨1883, 1887, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_194 :
    ltS1baa1ba_boxOk 4 ⟨1887, 1891, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_195 :
    ltS1baa1ba_boxOk 4 ⟨1891, 1895, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_196 :
    ltS1baa1ba_boxOk 4 ⟨1895, 1899, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_197 :
    ltS1baa1ba_boxOk 4 ⟨1899, 1903, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_198 :
    ltS1baa1ba_boxOk 4 ⟨1903, 1907, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_199 :
    ltS1baa1ba_boxOk 4 ⟨1907, 1911, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_200 :
    ltS1baa1ba_boxOk 4 ⟨1911, 1915, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_201 :
    ltS1baa1ba_boxOk 4 ⟨1915, 1919, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_202 :
    ltS1baa1ba_boxOk 4 ⟨1919, 1923, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_203 :
    ltS1baa1ba_boxOk 4 ⟨1923, 1927, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_204 :
    ltS1baa1ba_boxOk 4 ⟨1927, 1931, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_205 :
    ltS1baa1ba_boxOk 4 ⟨1931, 1935, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_206 :
    ltS1baa1ba_boxOk 4 ⟨1935, 1939, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_207 :
    ltS1baa1ba_boxOk 4 ⟨1939, 1943, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_208 :
    ltS1baa1ba_boxOk 4 ⟨1943, 1951, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_209 :
    ltS1baa1ba_boxOk 4 ⟨1951, 1959, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_210 :
    ltS1baa1ba_boxOk 4 ⟨1959, 1967, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_211 :
    ltS1baa1ba_boxOk 4 ⟨1967, 1975, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_212 :
    ltS1baa1ba_boxOk 4 ⟨1975, 1983, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_213 :
    ltS1baa1ba_boxOk 4 ⟨1983, 1991, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_214 :
    ltS1baa1ba_boxOk 4 ⟨1991, 1999, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_215 :
    ltS1baa1ba_boxOk 4 ⟨1999, 2007, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_216 :
    ltS1baa1ba_boxOk 4 ⟨2007, 2015, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_217 :
    ltS1baa1ba_boxOk 4 ⟨2015, 2023, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_218 :
    ltS1baa1ba_boxOk 4 ⟨2023, 2031, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_219 :
    ltS1baa1ba_boxOk 4 ⟨2031, 2039, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_220 :
    ltS1baa1ba_boxOk 4 ⟨2039, 2047, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_221 :
    ltS1baa1ba_boxOk 4 ⟨2047, 2055, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_222 :
    ltS1baa1ba_boxOk 4 ⟨2055, 2063, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_223 :
    ltS1baa1ba_boxOk 4 ⟨2063, 2071, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_224 :
    ltS1baa1ba_boxOk 4 ⟨2071, 2079, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_225 :
    ltS1baa1ba_boxOk 4 ⟨2079, 2087, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_226 :
    ltS1baa1ba_boxOk 4 ⟨2087, 2095, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_227 :
    ltS1baa1ba_boxOk 4 ⟨2095, 2103, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_228 :
    ltS1baa1ba_boxOk 4 ⟨2103, 2111, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_229 :
    ltS1baa1ba_boxOk 4 ⟨2111, 2119, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_230 :
    ltS1baa1ba_boxOk 4 ⟨2119, 2127, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_231 :
    ltS1baa1ba_boxOk 4 ⟨2127, 2135, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_232 :
    ltS1baa1ba_boxOk 4 ⟨2135, 2143, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_233 :
    ltS1baa1ba_boxOk 4 ⟨2143, 2151, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_234 :
    ltS1baa1ba_boxOk 4 ⟨2151, 2159, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_235 :
    ltS1baa1ba_boxOk 4 ⟨2159, 2167, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_236 :
    ltS1baa1ba_boxOk 4 ⟨2167, 2175, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_237 :
    ltS1baa1ba_boxOk 4 ⟨2175, 2191, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_238 :
    ltS1baa1ba_boxOk 4 ⟨2191, 2207, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_239 :
    ltS1baa1ba_boxOk 4 ⟨2207, 2223, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_240 :
    ltS1baa1ba_boxOk 4 ⟨2223, 2239, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_241 :
    ltS1baa1ba_boxOk 4 ⟨2239, 2255, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_242 :
    ltS1baa1ba_boxOk 4 ⟨2255, 2271, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_243 :
    ltS1baa1ba_boxOk 4 ⟨2271, 2287, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_244 :
    ltS1baa1ba_boxOk 4 ⟨2287, 2303, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_245 :
    ltS1baa1ba_boxOk 4 ⟨2303, 2319, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_246 :
    ltS1baa1ba_boxOk 4 ⟨2319, 2335, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_247 :
    ltS1baa1ba_boxOk 4 ⟨2335, 2351, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_248 :
    ltS1baa1ba_boxOk 4 ⟨2351, 2367, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_249 :
    ltS1baa1ba_boxOk 4 ⟨2367, 2383, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_250 :
    ltS1baa1ba_boxOk 4 ⟨2383, 2399, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_251 :
    ltS1baa1ba_boxOk 4 ⟨2399, 2415, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_252 :
    ltS1baa1ba_boxOk 4 ⟨2415, 2431, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_253 :
    ltS1baa1ba_boxOk 4 ⟨2431, 2447, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_254 :
    ltS1baa1ba_boxOk 4 ⟨2447, 2463, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_255 :
    ltS1baa1ba_boxOk 4 ⟨2463, 2479, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_256 :
    ltS1baa1ba_boxOk 4 ⟨2479, 2495, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_257 :
    ltS1baa1ba_boxOk 4 ⟨2495, 2511, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_258 :
    ltS1baa1ba_boxOk 4 ⟨2511, 2527, 256, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_259 :
    ltS1baa1ba_boxOk 4 ⟨2527, 2559, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_260 :
    ltS1baa1ba_boxOk 4 ⟨2559, 2591, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_261 :
    ltS1baa1ba_boxOk 4 ⟨2591, 2623, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_262 :
    ltS1baa1ba_boxOk 4 ⟨2623, 2655, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_263 :
    ltS1baa1ba_boxOk 4 ⟨2655, 2687, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_264 :
    ltS1baa1ba_boxOk 4 ⟨2687, 2719, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_265 :
    ltS1baa1ba_boxOk 4 ⟨2719, 2751, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_266 :
    ltS1baa1ba_boxOk 4 ⟨2751, 2783, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_267 :
    ltS1baa1ba_boxOk 4 ⟨2783, 2815, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_268 :
    ltS1baa1ba_boxOk 4 ⟨2815, 2847, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_269 :
    ltS1baa1ba_boxOk 4 ⟨2847, 2879, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_270 :
    ltS1baa1ba_boxOk 4 ⟨2879, 2911, 256, 30, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_271 :
    ltS1baa1ba_boxOk 4 ⟨2911, 2943, 256, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_272 :
    ltS1baa1ba_boxOk 4 ⟨2943, 2975, 256, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_273 :
    ltS1baa1ba_boxOk 4 ⟨2975, 3007, 256, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_274 :
    ltS1baa1ba_boxOk 4 ⟨3007, 3039, 256, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_275 :
    ltS1baa1ba_boxOk 4 ⟨3039, 3071, 256, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_276 :
    ltS1baa1ba_boxOk 4 ⟨3071, 3103, 256, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_277 :
    ltS1baa1ba_boxOk 4 ⟨3103, 3167, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_278 :
    ltS1baa1ba_boxOk 4 ⟨3167, 3231, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_279 :
    ltS1baa1ba_boxOk 4 ⟨3231, 3295, 256, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_280 :
    ltS1baa1ba_boxOk 4 ⟨3295, 3359, 256, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_281 :
    ltS1baa1ba_boxOk 4 ⟨3359, 3423, 256, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_282 :
    ltS1baa1ba_boxOk 4 ⟨3423, 3487, 256, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_283 :
    ltS1baa1ba_boxOk 4 ⟨3487, 3551, 256, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_284 :
    ltS1baa1ba_boxOk 4 ⟨3551, 3615, 256, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_285 :
    ltS1baa1ba_boxOk 4 ⟨3615, 3679, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_286 :
    ltS1baa1ba_boxOk 4 ⟨3679, 3743, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_287 :
    ltS1baa1ba_boxOk 4 ⟨3743, 3807, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_288 :
    ltS1baa1ba_boxOk 4 ⟨3807, 3871, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_289 :
    ltS1baa1ba_boxOk 4 ⟨3871, 3935, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_290 :
    ltS1baa1ba_boxOk 4 ⟨3935, 3999, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_291 :
    ltS1baa1ba_boxOk 4 ⟨3999, 4127, 256, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_292 :
    ltS1baa1ba_boxOk 4 ⟨4127, 4255, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_293 :
    ltS1baa1ba_boxOk 4 ⟨4255, 4383, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_294 :
    ltS1baa1ba_boxOk 4 ⟨4383, 4511, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_295 :
    ltS1baa1ba_boxOk 4 ⟨4511, 4639, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_296 :
    ltS1baa1ba_boxOk 4 ⟨4639, 4767, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_297 :
    ltS1baa1ba_boxOk 4 ⟨4767, 4895, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_298 :
    ltS1baa1ba_boxOk 4 ⟨4895, 5023, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_299 :
    ltS1baa1ba_boxOk 4 ⟨5023, 5151, 256, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_300 :
    ltS1baa1ba_boxOk 4 ⟨5151, 5279, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_301 :
    ltS1baa1ba_boxOk 4 ⟨5279, 5407, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_302 :
    ltS1baa1ba_boxOk 4 ⟨5407, 5535, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_303 :
    ltS1baa1ba_boxOk 4 ⟨5535, 5663, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_304 :
    ltS1baa1ba_boxOk 4 ⟨5663, 5919, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_305 :
    ltS1baa1ba_boxOk 4 ⟨5919, 6175, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_306 :
    ltS1baa1ba_boxOk 4 ⟨6175, 6431, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_307 :
    ltS1baa1ba_boxOk 4 ⟨6431, 6687, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_308 :
    ltS1baa1ba_boxOk 4 ⟨6687, 6943, 256, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_309 :
    ltS1baa1ba_boxOk 4 ⟨6943, 7199, 256, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_310 :
    ltS1baa1ba_boxOk 4 ⟨7199, 7455, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_311 :
    ltS1baa1ba_boxOk 4 ⟨7455, 7711, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_312 :
    ltS1baa1ba_boxOk 4 ⟨7711, 7967, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_313 :
    ltS1baa1ba_boxOk 4 ⟨7967, 8223, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_314 :
    ltS1baa1ba_boxOk 4 ⟨8223, 8479, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_315 :
    ltS1baa1ba_boxOk 4 ⟨8479, 8735, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_316 :
    ltS1baa1ba_boxOk 4 ⟨8735, 9247, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_317 :
    ltS1baa1ba_boxOk 4 ⟨9247, 9759, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_318 :
    ltS1baa1ba_boxOk 4 ⟨9759, 10271, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_319 :
    ltS1baa1ba_boxOk 4 ⟨10271, 10783, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_320 :
    ltS1baa1ba_boxOk 4 ⟨10783, 11295, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_321 :
    ltS1baa1ba_boxOk 4 ⟨11295, 11807, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_322 :
    ltS1baa1ba_boxOk 4 ⟨11807, 12319, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_323 :
    ltS1baa1ba_boxOk 4 ⟨12319, 12831, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_324 :
    ltS1baa1ba_boxOk 4 ⟨12831, 13343, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_325 :
    ltS1baa1ba_boxOk 4 ⟨13343, 13855, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_326 :
    ltS1baa1ba_boxOk 4 ⟨13855, 14367, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_327 :
    ltS1baa1ba_boxOk 4 ⟨14367, 15391, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_328 :
    ltS1baa1ba_boxOk 4 ⟨15391, 16415, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_329 :
    ltS1baa1ba_boxOk 4 ⟨32830, 34335, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_330 :
    ltS1baa1ba_boxOk 4 ⟨34335, 35840, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1ba_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      1425 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      5 1 (ltS1baa1ba_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_59 <|
  hr
private theorem ltS1baa1ba_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      1665 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      1425 256 (ltS1baa1ba_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_119 <|
  hr
private theorem ltS1baa1ba_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      1831 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      1665 256 (ltS1baa1ba_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_179 <|
  hr
private theorem ltS1baa1ba_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      2223 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      1831 256 (ltS1baa1ba_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_239 <|
  hr
private theorem ltS1baa1ba_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      5151 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      2223 256 (ltS1baa1ba_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_299 <|
  hr
private theorem ltS1baa1ba_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      5151 256 ltS1baa1ba_sp4_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1ba_sp4_330 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1baa1ba_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1ba_m11 ltS1baa1ba_m11Col ltS1baa1ba_hsI
      4 70 1
      5 1 ltS1baa1ba_sp4_boxes = true :=
  ltS1baa1ba_sp4_ok_s0 <|
  ltS1baa1ba_sp4_ok_s1 <|
  ltS1baa1ba_sp4_ok_s2 <|
  ltS1baa1ba_sp4_ok_s3 <|
  ltS1baa1ba_sp4_ok_s4 <|
  ltS1baa1ba_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
