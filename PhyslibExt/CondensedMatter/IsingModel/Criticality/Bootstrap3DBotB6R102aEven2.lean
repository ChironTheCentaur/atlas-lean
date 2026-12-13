/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102aCore

/-!
# Mixed Even Chunk 2 for `[0.5177,0.51805]x[1.3965,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r1_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02a_ev4_0 :
    b6r1_02a_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_1 :
    b6r1_02a_evBoxOk 4 ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_2 :
    b6r1_02a_evBoxOk 4 ⟨641, 642, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_3 :
    b6r1_02a_evBoxOk 4 ⟨642, 643, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_4 :
    b6r1_02a_evBoxOk 4 ⟨643, 644, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_5 :
    b6r1_02a_evBoxOk 4 ⟨644, 645, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_6 :
    b6r1_02a_evBoxOk 4 ⟨645, 646, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_7 :
    b6r1_02a_evBoxOk 4 ⟨1292, 1293, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_8 :
    b6r1_02a_evBoxOk 4 ⟨1293, 1294, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_9 :
    b6r1_02a_evBoxOk 4 ⟨1294, 1295, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_10 :
    b6r1_02a_evBoxOk 4 ⟨1295, 1296, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_11 :
    b6r1_02a_evBoxOk 4 ⟨1296, 1297, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_12 :
    b6r1_02a_evBoxOk 4 ⟨1297, 1298, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_13 :
    b6r1_02a_evBoxOk 4 ⟨1298, 1299, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_14 :
    b6r1_02a_evBoxOk 4 ⟨1299, 1300, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_15 :
    b6r1_02a_evBoxOk 4 ⟨1300, 1301, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_16 :
    b6r1_02a_evBoxOk 4 ⟨1301, 1302, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_17 :
    b6r1_02a_evBoxOk 4 ⟨1302, 1303, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_18 :
    b6r1_02a_evBoxOk 4 ⟨1303, 1304, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_19 :
    b6r1_02a_evBoxOk 4 ⟨1304, 1305, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_20 :
    b6r1_02a_evBoxOk 4 ⟨1305, 1307, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_21 :
    b6r1_02a_evBoxOk 4 ⟨1307, 1309, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_22 :
    b6r1_02a_evBoxOk 4 ⟨1309, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_23 :
    b6r1_02a_evBoxOk 4 ⟨1311, 1313, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_24 :
    b6r1_02a_evBoxOk 4 ⟨1313, 1315, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_25 :
    b6r1_02a_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_26 :
    b6r1_02a_evBoxOk 4 ⟨1317, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_27 :
    b6r1_02a_evBoxOk 4 ⟨1319, 1323, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_28 :
    b6r1_02a_evBoxOk 4 ⟨1323, 1327, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_29 :
    b6r1_02a_evBoxOk 4 ⟨1327, 1331, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_30 :
    b6r1_02a_evBoxOk 4 ⟨1331, 1335, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_31 :
    b6r1_02a_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_32 :
    b6r1_02a_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_33 :
    b6r1_02a_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_34 :
    b6r1_02a_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_35 :
    b6r1_02a_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_36 :
    b6r1_02a_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_37 :
    b6r1_02a_evBoxOk 4 ⟨1359, 1363, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_38 :
    b6r1_02a_evBoxOk 4 ⟨1363, 1367, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_39 :
    b6r1_02a_evBoxOk 4 ⟨1367, 1371, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_40 :
    b6r1_02a_evBoxOk 4 ⟨1371, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_41 :
    b6r1_02a_evBoxOk 4 ⟨1373, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_42 :
    b6r1_02a_evBoxOk 4 ⟨1375, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_43 :
    b6r1_02a_evBoxOk 4 ⟨1377, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_44 :
    b6r1_02a_evBoxOk 4 ⟨1379, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_45 :
    b6r1_02a_evBoxOk 4 ⟨1381, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_46 :
    b6r1_02a_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_47 :
    b6r1_02a_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_48 :
    b6r1_02a_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_49 :
    b6r1_02a_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_50 :
    b6r1_02a_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_51 :
    b6r1_02a_evBoxOk 4 ⟨1393, 1395, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_52 :
    b6r1_02a_evBoxOk 4 ⟨1395, 1397, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_53 :
    b6r1_02a_evBoxOk 4 ⟨1397, 1399, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_54 :
    b6r1_02a_evBoxOk 4 ⟨1399, 1401, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_55 :
    b6r1_02a_evBoxOk 4 ⟨1401, 1403, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_56 :
    b6r1_02a_evBoxOk 4 ⟨1403, 1405, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_57 :
    b6r1_02a_evBoxOk 4 ⟨1405, 1407, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_58 :
    b6r1_02a_evBoxOk 4 ⟨1407, 1409, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_59 :
    b6r1_02a_evBoxOk 4 ⟨1409, 1411, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_60 :
    b6r1_02a_evBoxOk 4 ⟨1411, 1413, 256, 22, 9, 2⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_61 :
    b6r1_02a_evBoxOk 4 ⟨1413, 1415, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_62 :
    b6r1_02a_evBoxOk 4 ⟨1415, 1417, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_63 :
    b6r1_02a_evBoxOk 4 ⟨1417, 1419, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_64 :
    b6r1_02a_evBoxOk 4 ⟨1419, 1421, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_65 :
    b6r1_02a_evBoxOk 4 ⟨1421, 1423, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_66 :
    b6r1_02a_evBoxOk 4 ⟨1423, 1425, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_67 :
    b6r1_02a_evBoxOk 4 ⟨1425, 1427, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_68 :
    b6r1_02a_evBoxOk 4 ⟨1427, 1429, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_69 :
    b6r1_02a_evBoxOk 4 ⟨1429, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_70 :
    b6r1_02a_evBoxOk 4 ⟨1431, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_71 :
    b6r1_02a_evBoxOk 4 ⟨1433, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_72 :
    b6r1_02a_evBoxOk 4 ⟨1435, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_73 :
    b6r1_02a_evBoxOk 4 ⟨1437, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_74 :
    b6r1_02a_evBoxOk 4 ⟨1439, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_75 :
    b6r1_02a_evBoxOk 4 ⟨1441, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_76 :
    b6r1_02a_evBoxOk 4 ⟨1443, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_77 :
    b6r1_02a_evBoxOk 4 ⟨1445, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_78 :
    b6r1_02a_evBoxOk 4 ⟨1447, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_79 :
    b6r1_02a_evBoxOk 4 ⟨1449, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_80 :
    b6r1_02a_evBoxOk 4 ⟨1451, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_81 :
    b6r1_02a_evBoxOk 4 ⟨1453, 1457, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_82 :
    b6r1_02a_evBoxOk 4 ⟨1457, 1461, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_83 :
    b6r1_02a_evBoxOk 4 ⟨1461, 1465, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_84 :
    b6r1_02a_evBoxOk 4 ⟨1465, 1469, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_85 :
    b6r1_02a_evBoxOk 4 ⟨1469, 1473, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_86 :
    b6r1_02a_evBoxOk 4 ⟨1473, 1477, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_87 :
    b6r1_02a_evBoxOk 4 ⟨1477, 1481, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_88 :
    b6r1_02a_evBoxOk 4 ⟨1481, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_89 :
    b6r1_02a_evBoxOk 4 ⟨1485, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_90 :
    b6r1_02a_evBoxOk 4 ⟨1489, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_91 :
    b6r1_02a_evBoxOk 4 ⟨1493, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_92 :
    b6r1_02a_evBoxOk 4 ⟨1497, 1501, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_93 :
    b6r1_02a_evBoxOk 4 ⟨1501, 1505, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_94 :
    b6r1_02a_evBoxOk 4 ⟨1505, 1509, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_95 :
    b6r1_02a_evBoxOk 4 ⟨1509, 1513, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_96 :
    b6r1_02a_evBoxOk 4 ⟨1513, 1517, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_97 :
    b6r1_02a_evBoxOk 4 ⟨1517, 1521, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_98 :
    b6r1_02a_evBoxOk 4 ⟨1521, 1525, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_99 :
    b6r1_02a_evBoxOk 4 ⟨1525, 1529, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_100 :
    b6r1_02a_evBoxOk 4 ⟨1529, 1533, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_101 :
    b6r1_02a_evBoxOk 4 ⟨1533, 1537, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_102 :
    b6r1_02a_evBoxOk 4 ⟨1537, 1541, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_103 :
    b6r1_02a_evBoxOk 4 ⟨1541, 1545, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_104 :
    b6r1_02a_evBoxOk 4 ⟨1545, 1549, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_105 :
    b6r1_02a_evBoxOk 4 ⟨1549, 1553, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_106 :
    b6r1_02a_evBoxOk 4 ⟨1553, 1557, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_107 :
    b6r1_02a_evBoxOk 4 ⟨1557, 1565, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_108 :
    b6r1_02a_evBoxOk 4 ⟨1565, 1573, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_109 :
    b6r1_02a_evBoxOk 4 ⟨1573, 1581, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_110 :
    b6r1_02a_evBoxOk 4 ⟨1581, 1589, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_111 :
    b6r1_02a_evBoxOk 4 ⟨1589, 1597, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_112 :
    b6r1_02a_evBoxOk 4 ⟨1597, 1605, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_113 :
    b6r1_02a_evBoxOk 4 ⟨1605, 1613, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_114 :
    b6r1_02a_evBoxOk 4 ⟨1613, 1621, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_115 :
    b6r1_02a_evBoxOk 4 ⟨1621, 1629, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_116 :
    b6r1_02a_evBoxOk 4 ⟨1629, 1637, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_117 :
    b6r1_02a_evBoxOk 4 ⟨1637, 1645, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_118 :
    b6r1_02a_evBoxOk 4 ⟨1645, 1653, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_119 :
    b6r1_02a_evBoxOk 4 ⟨1653, 1661, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_120 :
    b6r1_02a_evBoxOk 4 ⟨1661, 1669, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_121 :
    b6r1_02a_evBoxOk 4 ⟨1669, 1677, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_122 :
    b6r1_02a_evBoxOk 4 ⟨1677, 1685, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_123 :
    b6r1_02a_evBoxOk 4 ⟨1685, 1693, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_124 :
    b6r1_02a_evBoxOk 4 ⟨1693, 1701, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_125 :
    b6r1_02a_evBoxOk 4 ⟨1701, 1709, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_126 :
    b6r1_02a_evBoxOk 4 ⟨1709, 1717, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_127 :
    b6r1_02a_evBoxOk 4 ⟨1717, 1725, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_128 :
    b6r1_02a_evBoxOk 4 ⟨1725, 1733, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_129 :
    b6r1_02a_evBoxOk 4 ⟨1733, 1741, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_130 :
    b6r1_02a_evBoxOk 4 ⟨1741, 1749, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_131 :
    b6r1_02a_evBoxOk 4 ⟨1749, 1757, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_132 :
    b6r1_02a_evBoxOk 4 ⟨1757, 1765, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_133 :
    b6r1_02a_evBoxOk 4 ⟨1765, 1773, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_134 :
    b6r1_02a_evBoxOk 4 ⟨1773, 1777, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_135 :
    b6r1_02a_evBoxOk 4 ⟨1777, 1781, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_136 :
    b6r1_02a_evBoxOk 4 ⟨1781, 1785, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_137 :
    b6r1_02a_evBoxOk 4 ⟨1785, 1789, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_138 :
    b6r1_02a_evBoxOk 4 ⟨1789, 1793, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_139 :
    b6r1_02a_evBoxOk 4 ⟨1793, 1797, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_140 :
    b6r1_02a_evBoxOk 4 ⟨1797, 1801, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_141 :
    b6r1_02a_evBoxOk 4 ⟨1801, 1805, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_142 :
    b6r1_02a_evBoxOk 4 ⟨1805, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_143 :
    b6r1_02a_evBoxOk 4 ⟨1809, 1813, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_144 :
    b6r1_02a_evBoxOk 4 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_145 :
    b6r1_02a_evBoxOk 4 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_146 :
    b6r1_02a_evBoxOk 4 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_147 :
    b6r1_02a_evBoxOk 4 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_148 :
    b6r1_02a_evBoxOk 4 ⟨1829, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_149 :
    b6r1_02a_evBoxOk 4 ⟨1833, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_150 :
    b6r1_02a_evBoxOk 4 ⟨1837, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_151 :
    b6r1_02a_evBoxOk 4 ⟨1841, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_152 :
    b6r1_02a_evBoxOk 4 ⟨1845, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_153 :
    b6r1_02a_evBoxOk 4 ⟨1849, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_154 :
    b6r1_02a_evBoxOk 4 ⟨1853, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_155 :
    b6r1_02a_evBoxOk 4 ⟨1857, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_156 :
    b6r1_02a_evBoxOk 4 ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_157 :
    b6r1_02a_evBoxOk 4 ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_158 :
    b6r1_02a_evBoxOk 4 ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_159 :
    b6r1_02a_evBoxOk 4 ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_160 :
    b6r1_02a_evBoxOk 4 ⟨1877, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_161 :
    b6r1_02a_evBoxOk 4 ⟨1881, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_162 :
    b6r1_02a_evBoxOk 4 ⟨1885, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_163 :
    b6r1_02a_evBoxOk 4 ⟨1889, 1893, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_164 :
    b6r1_02a_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_165 :
    b6r1_02a_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_166 :
    b6r1_02a_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_167 :
    b6r1_02a_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_168 :
    b6r1_02a_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_169 :
    b6r1_02a_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_170 :
    b6r1_02a_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_171 :
    b6r1_02a_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_172 :
    b6r1_02a_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_173 :
    b6r1_02a_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_174 :
    b6r1_02a_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_175 :
    b6r1_02a_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_176 :
    b6r1_02a_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_177 :
    b6r1_02a_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_178 :
    b6r1_02a_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_179 :
    b6r1_02a_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_180 :
    b6r1_02a_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_181 :
    b6r1_02a_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_182 :
    b6r1_02a_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_183 :
    b6r1_02a_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_184 :
    b6r1_02a_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_185 :
    b6r1_02a_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_186 :
    b6r1_02a_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_187 :
    b6r1_02a_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_188 :
    b6r1_02a_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_189 :
    b6r1_02a_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_190 :
    b6r1_02a_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_191 :
    b6r1_02a_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_192 :
    b6r1_02a_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_193 :
    b6r1_02a_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_194 :
    b6r1_02a_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_195 :
    b6r1_02a_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_196 :
    b6r1_02a_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_197 :
    b6r1_02a_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_198 :
    b6r1_02a_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_199 :
    b6r1_02a_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_200 :
    b6r1_02a_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_201 :
    b6r1_02a_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_202 :
    b6r1_02a_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_203 :
    b6r1_02a_evBoxOk 4 ⟨1971, 1973, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_204 :
    b6r1_02a_evBoxOk 4 ⟨1973, 1975, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_205 :
    b6r1_02a_evBoxOk 4 ⟨1975, 1977, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_206 :
    b6r1_02a_evBoxOk 4 ⟨1977, 1979, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_207 :
    b6r1_02a_evBoxOk 4 ⟨1979, 1981, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_208 :
    b6r1_02a_evBoxOk 4 ⟨1981, 1983, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_209 :
    b6r1_02a_evBoxOk 4 ⟨1983, 1985, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_210 :
    b6r1_02a_evBoxOk 4 ⟨1985, 1987, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_211 :
    b6r1_02a_evBoxOk 4 ⟨1987, 1989, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_212 :
    b6r1_02a_evBoxOk 4 ⟨1989, 1991, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_213 :
    b6r1_02a_evBoxOk 4 ⟨1991, 1993, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_214 :
    b6r1_02a_evBoxOk 4 ⟨1993, 1995, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_215 :
    b6r1_02a_evBoxOk 4 ⟨1995, 1997, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_216 :
    b6r1_02a_evBoxOk 4 ⟨1997, 1999, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_217 :
    b6r1_02a_evBoxOk 4 ⟨1999, 2001, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_218 :
    b6r1_02a_evBoxOk 4 ⟨2001, 2003, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_219 :
    b6r1_02a_evBoxOk 4 ⟨2003, 2005, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_220 :
    b6r1_02a_evBoxOk 4 ⟨2005, 2007, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_221 :
    b6r1_02a_evBoxOk 4 ⟨2007, 2009, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_222 :
    b6r1_02a_evBoxOk 4 ⟨2009, 2011, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_223 :
    b6r1_02a_evBoxOk 4 ⟨2011, 2013, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_224 :
    b6r1_02a_evBoxOk 4 ⟨2013, 2015, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_225 :
    b6r1_02a_evBoxOk 4 ⟨2015, 2017, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_226 :
    b6r1_02a_evBoxOk 4 ⟨2017, 2019, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_227 :
    b6r1_02a_evBoxOk 4 ⟨2019, 2021, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_228 :
    b6r1_02a_evBoxOk 4 ⟨2021, 2023, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_229 :
    b6r1_02a_evBoxOk 4 ⟨2023, 2025, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_230 :
    b6r1_02a_evBoxOk 4 ⟨2025, 2027, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_231 :
    b6r1_02a_evBoxOk 4 ⟨2027, 2029, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_232 :
    b6r1_02a_evBoxOk 4 ⟨2029, 2031, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_233 :
    b6r1_02a_evBoxOk 4 ⟨2031, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_234 :
    b6r1_02a_evBoxOk 4 ⟨2033, 2035, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_235 :
    b6r1_02a_evBoxOk 4 ⟨2035, 2037, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_236 :
    b6r1_02a_evBoxOk 4 ⟨2037, 2039, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_237 :
    b6r1_02a_evBoxOk 4 ⟨2039, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_238 :
    b6r1_02a_evBoxOk 4 ⟨2041, 2043, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_239 :
    b6r1_02a_evBoxOk 4 ⟨2043, 2045, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_240 :
    b6r1_02a_evBoxOk 4 ⟨2045, 2047, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_241 :
    b6r1_02a_evBoxOk 4 ⟨2047, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_242 :
    b6r1_02a_evBoxOk 4 ⟨2049, 2051, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_243 :
    b6r1_02a_evBoxOk 4 ⟨2051, 2053, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_244 :
    b6r1_02a_evBoxOk 4 ⟨2053, 2055, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_245 :
    b6r1_02a_evBoxOk 4 ⟨2055, 2057, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_246 :
    b6r1_02a_evBoxOk 4 ⟨2057, 2061, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_247 :
    b6r1_02a_evBoxOk 4 ⟨2061, 2065, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_248 :
    b6r1_02a_evBoxOk 4 ⟨2065, 2069, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_249 :
    b6r1_02a_evBoxOk 4 ⟨2069, 2073, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_250 :
    b6r1_02a_evBoxOk 4 ⟨2073, 2077, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_251 :
    b6r1_02a_evBoxOk 4 ⟨2077, 2081, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_252 :
    b6r1_02a_evBoxOk 4 ⟨2081, 2085, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_253 :
    b6r1_02a_evBoxOk 4 ⟨2085, 2089, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_254 :
    b6r1_02a_evBoxOk 4 ⟨2089, 2093, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_255 :
    b6r1_02a_evBoxOk 4 ⟨2093, 2097, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_256 :
    b6r1_02a_evBoxOk 4 ⟨2097, 2101, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_257 :
    b6r1_02a_evBoxOk 4 ⟨2101, 2105, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_258 :
    b6r1_02a_evBoxOk 4 ⟨2105, 2109, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_259 :
    b6r1_02a_evBoxOk 4 ⟨2109, 2113, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_260 :
    b6r1_02a_evBoxOk 4 ⟨2113, 2117, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_261 :
    b6r1_02a_evBoxOk 4 ⟨2117, 2121, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_262 :
    b6r1_02a_evBoxOk 4 ⟨2121, 2125, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_263 :
    b6r1_02a_evBoxOk 4 ⟨2125, 2129, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_264 :
    b6r1_02a_evBoxOk 4 ⟨2129, 2133, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_265 :
    b6r1_02a_evBoxOk 4 ⟨2133, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_266 :
    b6r1_02a_evBoxOk 4 ⟨2137, 2141, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_267 :
    b6r1_02a_evBoxOk 4 ⟨2141, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_268 :
    b6r1_02a_evBoxOk 4 ⟨2145, 2149, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_269 :
    b6r1_02a_evBoxOk 4 ⟨2149, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_270 :
    b6r1_02a_evBoxOk 4 ⟨2153, 2157, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_271 :
    b6r1_02a_evBoxOk 4 ⟨2157, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_272 :
    b6r1_02a_evBoxOk 4 ⟨2161, 2165, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_273 :
    b6r1_02a_evBoxOk 4 ⟨2165, 2173, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_274 :
    b6r1_02a_evBoxOk 4 ⟨2173, 2181, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_275 :
    b6r1_02a_evBoxOk 4 ⟨2181, 2189, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_276 :
    b6r1_02a_evBoxOk 4 ⟨2189, 2197, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_277 :
    b6r1_02a_evBoxOk 4 ⟨2197, 2205, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_278 :
    b6r1_02a_evBoxOk 4 ⟨2205, 2213, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_279 :
    b6r1_02a_evBoxOk 4 ⟨2213, 2221, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_280 :
    b6r1_02a_evBoxOk 4 ⟨2221, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_281 :
    b6r1_02a_evBoxOk 4 ⟨2229, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_282 :
    b6r1_02a_evBoxOk 4 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_283 :
    b6r1_02a_evBoxOk 4 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_284 :
    b6r1_02a_evBoxOk 4 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_285 :
    b6r1_02a_evBoxOk 4 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_286 :
    b6r1_02a_evBoxOk 4 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_287 :
    b6r1_02a_evBoxOk 4 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_288 :
    b6r1_02a_evBoxOk 4 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_289 :
    b6r1_02a_evBoxOk 4 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_290 :
    b6r1_02a_evBoxOk 4 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_291 :
    b6r1_02a_evBoxOk 4 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_292 :
    b6r1_02a_evBoxOk 4 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_293 :
    b6r1_02a_evBoxOk 4 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_294 :
    b6r1_02a_evBoxOk 4 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_295 :
    b6r1_02a_evBoxOk 4 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_296 :
    b6r1_02a_evBoxOk 4 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_297 :
    b6r1_02a_evBoxOk 4 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_298 :
    b6r1_02a_evBoxOk 4 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_299 :
    b6r1_02a_evBoxOk 4 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_300 :
    b6r1_02a_evBoxOk 4 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_301 :
    b6r1_02a_evBoxOk 4 ⟨2389, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_302 :
    b6r1_02a_evBoxOk 4 ⟨2397, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_303 :
    b6r1_02a_evBoxOk 4 ⟨2405, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_304 :
    b6r1_02a_evBoxOk 4 ⟨2413, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_305 :
    b6r1_02a_evBoxOk 4 ⟨2421, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_306 :
    b6r1_02a_evBoxOk 4 ⟨2429, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_307 :
    b6r1_02a_evBoxOk 4 ⟨2437, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_308 :
    b6r1_02a_evBoxOk 4 ⟨2445, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_309 :
    b6r1_02a_evBoxOk 4 ⟨2453, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_310 :
    b6r1_02a_evBoxOk 4 ⟨2461, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_311 :
    b6r1_02a_evBoxOk 4 ⟨2469, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_312 :
    b6r1_02a_evBoxOk 4 ⟨2477, 2485, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_313 :
    b6r1_02a_evBoxOk 4 ⟨2485, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_314 :
    b6r1_02a_evBoxOk 4 ⟨2493, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_315 :
    b6r1_02a_evBoxOk 4 ⟨2501, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_316 :
    b6r1_02a_evBoxOk 4 ⟨2509, 2517, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_317 :
    b6r1_02a_evBoxOk 4 ⟨2517, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_318 :
    b6r1_02a_evBoxOk 4 ⟨2525, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_319 :
    b6r1_02a_evBoxOk 4 ⟨2533, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_320 :
    b6r1_02a_evBoxOk 4 ⟨2541, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_321 :
    b6r1_02a_evBoxOk 4 ⟨2549, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_322 :
    b6r1_02a_evBoxOk 4 ⟨2557, 2565, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_323 :
    b6r1_02a_evBoxOk 4 ⟨2565, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_324 :
    b6r1_02a_evBoxOk 4 ⟨2573, 2581, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_325 :
    b6r1_02a_evBoxOk 4 ⟨2581, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_326 :
    b6r1_02a_evBoxOk 4 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_327 :
    b6r1_02a_evBoxOk 4 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_328 :
    b6r1_02a_evBoxOk 4 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_329 :
    b6r1_02a_evBoxOk 4 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_330 :
    b6r1_02a_evBoxOk 4 ⟨2605, 2609, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_331 :
    b6r1_02a_evBoxOk 4 ⟨2609, 2613, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_332 :
    b6r1_02a_evBoxOk 4 ⟨2613, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_333 :
    b6r1_02a_evBoxOk 4 ⟨2617, 2621, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_334 :
    b6r1_02a_evBoxOk 4 ⟨2621, 2625, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_335 :
    b6r1_02a_evBoxOk 4 ⟨2625, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_336 :
    b6r1_02a_evBoxOk 4 ⟨2629, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_337 :
    b6r1_02a_evBoxOk 4 ⟨2633, 2637, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_338 :
    b6r1_02a_evBoxOk 4 ⟨2637, 2641, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_339 :
    b6r1_02a_evBoxOk 4 ⟨2641, 2645, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_340 :
    b6r1_02a_evBoxOk 4 ⟨2645, 2649, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_341 :
    b6r1_02a_evBoxOk 4 ⟨2649, 2653, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_342 :
    b6r1_02a_evBoxOk 4 ⟨2653, 2657, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_343 :
    b6r1_02a_evBoxOk 4 ⟨2657, 2661, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_344 :
    b6r1_02a_evBoxOk 4 ⟨2661, 2665, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_345 :
    b6r1_02a_evBoxOk 4 ⟨2665, 2669, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_346 :
    b6r1_02a_evBoxOk 4 ⟨2669, 2673, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_347 :
    b6r1_02a_evBoxOk 4 ⟨2673, 2677, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_348 :
    b6r1_02a_evBoxOk 4 ⟨2677, 2681, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_349 :
    b6r1_02a_evBoxOk 4 ⟨2681, 2685, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_350 :
    b6r1_02a_evBoxOk 4 ⟨2685, 2689, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_351 :
    b6r1_02a_evBoxOk 4 ⟨2689, 2693, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_352 :
    b6r1_02a_evBoxOk 4 ⟨2693, 2697, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_353 :
    b6r1_02a_evBoxOk 4 ⟨2697, 2701, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_354 :
    b6r1_02a_evBoxOk 4 ⟨2701, 2705, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_355 :
    b6r1_02a_evBoxOk 4 ⟨2705, 2709, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_356 :
    b6r1_02a_evBoxOk 4 ⟨2709, 2713, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_357 :
    b6r1_02a_evBoxOk 4 ⟨2713, 2717, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_358 :
    b6r1_02a_evBoxOk 4 ⟨2717, 2721, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_359 :
    b6r1_02a_evBoxOk 4 ⟨2721, 2725, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_360 :
    b6r1_02a_evBoxOk 4 ⟨2725, 2729, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_361 :
    b6r1_02a_evBoxOk 4 ⟨2729, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_362 :
    b6r1_02a_evBoxOk 4 ⟨2733, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_363 :
    b6r1_02a_evBoxOk 4 ⟨2737, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_364 :
    b6r1_02a_evBoxOk 4 ⟨2741, 2745, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_365 :
    b6r1_02a_evBoxOk 4 ⟨2745, 2749, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_366 :
    b6r1_02a_evBoxOk 4 ⟨2749, 2753, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_367 :
    b6r1_02a_evBoxOk 4 ⟨2753, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_368 :
    b6r1_02a_evBoxOk 4 ⟨2757, 2765, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_369 :
    b6r1_02a_evBoxOk 4 ⟨2765, 2773, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_370 :
    b6r1_02a_evBoxOk 4 ⟨2773, 2781, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_371 :
    b6r1_02a_evBoxOk 4 ⟨2781, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_372 :
    b6r1_02a_evBoxOk 4 ⟨2789, 2797, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_373 :
    b6r1_02a_evBoxOk 4 ⟨2797, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_374 :
    b6r1_02a_evBoxOk 4 ⟨2805, 2813, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_375 :
    b6r1_02a_evBoxOk 4 ⟨2813, 2821, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_376 :
    b6r1_02a_evBoxOk 4 ⟨2821, 2829, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_377 :
    b6r1_02a_evBoxOk 4 ⟨2829, 2837, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_378 :
    b6r1_02a_evBoxOk 4 ⟨2837, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_379 :
    b6r1_02a_evBoxOk 4 ⟨2845, 2853, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_380 :
    b6r1_02a_evBoxOk 4 ⟨2853, 2861, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_381 :
    b6r1_02a_evBoxOk 4 ⟨2861, 2869, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_382 :
    b6r1_02a_evBoxOk 4 ⟨2869, 2877, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_383 :
    b6r1_02a_evBoxOk 4 ⟨2877, 2893, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_384 :
    b6r1_02a_evBoxOk 4 ⟨2893, 2909, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_385 :
    b6r1_02a_evBoxOk 4 ⟨2909, 2925, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_386 :
    b6r1_02a_evBoxOk 4 ⟨2925, 2941, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_387 :
    b6r1_02a_evBoxOk 4 ⟨2941, 2957, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_388 :
    b6r1_02a_evBoxOk 4 ⟨2957, 2973, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_389 :
    b6r1_02a_evBoxOk 4 ⟨2973, 2989, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_390 :
    b6r1_02a_evBoxOk 4 ⟨2989, 3005, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_391 :
    b6r1_02a_evBoxOk 4 ⟨3005, 3021, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_392 :
    b6r1_02a_evBoxOk 4 ⟨3021, 3037, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_393 :
    b6r1_02a_evBoxOk 4 ⟨3037, 3053, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_394 :
    b6r1_02a_evBoxOk 4 ⟨3053, 3069, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_395 :
    b6r1_02a_evBoxOk 4 ⟨3069, 3085, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_396 :
    b6r1_02a_evBoxOk 4 ⟨3085, 3101, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_397 :
    b6r1_02a_evBoxOk 4 ⟨3101, 3117, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_398 :
    b6r1_02a_evBoxOk 4 ⟨3117, 3149, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_399 :
    b6r1_02a_evBoxOk 4 ⟨3149, 3181, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_400 :
    b6r1_02a_evBoxOk 4 ⟨3181, 3213, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_401 :
    b6r1_02a_evBoxOk 4 ⟨3213, 3245, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_402 :
    b6r1_02a_evBoxOk 4 ⟨3245, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_403 :
    b6r1_02a_evBoxOk 4 ⟨3277, 3309, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_404 :
    b6r1_02a_evBoxOk 4 ⟨3309, 3341, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_405 :
    b6r1_02a_evBoxOk 4 ⟨3341, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_406 :
    b6r1_02a_evBoxOk 4 ⟨3373, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_407 :
    b6r1_02a_evBoxOk 4 ⟨3405, 3437, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_408 :
    b6r1_02a_evBoxOk 4 ⟨3437, 3469, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_409 :
    b6r1_02a_evBoxOk 4 ⟨3469, 3501, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_410 :
    b6r1_02a_evBoxOk 4 ⟨3501, 3533, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_411 :
    b6r1_02a_evBoxOk 4 ⟨3533, 3565, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_412 :
    b6r1_02a_evBoxOk 4 ⟨3565, 3597, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_413 :
    b6r1_02a_evBoxOk 4 ⟨3597, 3661, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_414 :
    b6r1_02a_evBoxOk 4 ⟨3661, 3725, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_415 :
    b6r1_02a_evBoxOk 4 ⟨3725, 3789, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_416 :
    b6r1_02a_evBoxOk 4 ⟨3789, 3853, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_417 :
    b6r1_02a_evBoxOk 4 ⟨3853, 3917, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_418 :
    b6r1_02a_evBoxOk 4 ⟨3917, 3981, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_419 :
    b6r1_02a_evBoxOk 4 ⟨3981, 4045, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_420 :
    b6r1_02a_evBoxOk 4 ⟨4045, 4109, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_421 :
    b6r1_02a_evBoxOk 4 ⟨4109, 4173, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_422 :
    b6r1_02a_evBoxOk 4 ⟨4173, 4237, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_423 :
    b6r1_02a_evBoxOk 4 ⟨4237, 4301, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_424 :
    b6r1_02a_evBoxOk 4 ⟨4301, 4365, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_425 :
    b6r1_02a_evBoxOk 4 ⟨4365, 4429, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_426 :
    b6r1_02a_evBoxOk 4 ⟨4429, 4493, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_427 :
    b6r1_02a_evBoxOk 4 ⟨4493, 4557, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_428 :
    b6r1_02a_evBoxOk 4 ⟨4557, 4685, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_429 :
    b6r1_02a_evBoxOk 4 ⟨4685, 4813, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_430 :
    b6r1_02a_evBoxOk 4 ⟨4813, 4941, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_431 :
    b6r1_02a_evBoxOk 4 ⟨4941, 5069, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_432 :
    b6r1_02a_evBoxOk 4 ⟨5069, 5197, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_433 :
    b6r1_02a_evBoxOk 4 ⟨5197, 5325, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_434 :
    b6r1_02a_evBoxOk 4 ⟨5325, 5453, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_435 :
    b6r1_02a_evBoxOk 4 ⟨5453, 5581, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_436 :
    b6r1_02a_evBoxOk 4 ⟨5581, 5709, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_437 :
    b6r1_02a_evBoxOk 4 ⟨5709, 5837, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_438 :
    b6r1_02a_evBoxOk 4 ⟨5837, 5965, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_439 :
    b6r1_02a_evBoxOk 4 ⟨5965, 6093, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_440 :
    b6r1_02a_evBoxOk 4 ⟨6093, 6221, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_441 :
    b6r1_02a_evBoxOk 4 ⟨6221, 6349, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_442 :
    b6r1_02a_evBoxOk 4 ⟨6349, 6477, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_443 :
    b6r1_02a_evBoxOk 4 ⟨6477, 6605, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_444 :
    b6r1_02a_evBoxOk 4 ⟨6605, 6861, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_445 :
    b6r1_02a_evBoxOk 4 ⟨6861, 7117, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_446 :
    b6r1_02a_evBoxOk 4 ⟨7117, 7373, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_447 :
    b6r1_02a_evBoxOk 4 ⟨7373, 7629, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_448 :
    b6r1_02a_evBoxOk 4 ⟨7629, 7885, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_449 :
    b6r1_02a_evBoxOk 4 ⟨7885, 8141, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_450 :
    b6r1_02a_evBoxOk 4 ⟨8141, 8397, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_451 :
    b6r1_02a_evBoxOk 4 ⟨8397, 8653, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_452 :
    b6r1_02a_evBoxOk 4 ⟨8653, 8909, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_453 :
    b6r1_02a_evBoxOk 4 ⟨8909, 9165, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_454 :
    b6r1_02a_evBoxOk 4 ⟨9165, 9421, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_455 :
    b6r1_02a_evBoxOk 4 ⟨9421, 9677, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_456 :
    b6r1_02a_evBoxOk 4 ⟨9677, 9933, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_457 :
    b6r1_02a_evBoxOk 4 ⟨9933, 10189, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_458 :
    b6r1_02a_evBoxOk 4 ⟨10189, 10445, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_459 :
    b6r1_02a_evBoxOk 4 ⟨10445, 10701, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_460 :
    b6r1_02a_evBoxOk 4 ⟨10701, 10957, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_461 :
    b6r1_02a_evBoxOk 4 ⟨10957, 11469, 256, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_462 :
    b6r1_02a_evBoxOk 4 ⟨22938, 23757, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_463 :
    b6r1_02a_evBoxOk 4 ⟨23757, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      1411 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      5 1 (b6r1_02a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_59 <|
  hr
private theorem b6r1_02a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      1661 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      1411 256 (b6r1_02a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_119 <|
  hr
private theorem b6r1_02a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      1925 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      1661 256 (b6r1_02a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_179 <|
  hr
private theorem b6r1_02a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      2045 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      1925 256 (b6r1_02a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_239 <|
  hr
private theorem b6r1_02a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      2381 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      2045 256 (b6r1_02a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_299 <|
  hr
private theorem b6r1_02a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      2725 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      2381 256 (b6r1_02a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_359 <|
  hr
private theorem b6r1_02a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      4045 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      2725 256 (b6r1_02a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_419 <|
  hr
private theorem b6r1_02a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      4045 256 b6r1_02a_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_ev4_463 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_02a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_m11 b6r1_02a_m12 b6r1_02a_m22
      b6r1_02a_m11Col b6r1_02a_m12Col b6r1_02a_m22Col
      b6r1_02a_hsI b6r1_02a_hσI b6r1_02a_heI
      4 48 1
      5 1 b6r1_02a_ev4_boxes = true :=
  b6r1_02a_ev4_ok_s0 <|
  b6r1_02a_ev4_ok_s1 <|
  b6r1_02a_ev4_ok_s2 <|
  b6r1_02a_ev4_ok_s3 <|
  b6r1_02a_ev4_ok_s4 <|
  b6r1_02a_ev4_ok_s5 <|
  b6r1_02a_ev4_ok_s6 <|
  b6r1_02a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
