/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 1 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp4_0 :
    ltS65_boxOk 4 ⟨1280, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_1 :
    ltS65_boxOk 4 ⟨1281, 1282, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_2 :
    ltS65_boxOk 4 ⟨1282, 1283, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_3 :
    ltS65_boxOk 4 ⟨1283, 1284, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_4 :
    ltS65_boxOk 4 ⟨1284, 1285, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_5 :
    ltS65_boxOk 4 ⟨1285, 1287, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_6 :
    ltS65_boxOk 4 ⟨1287, 1289, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_7 :
    ltS65_boxOk 4 ⟨1289, 1291, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_8 :
    ltS65_boxOk 4 ⟨1291, 1293, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_9 :
    ltS65_boxOk 4 ⟨1293, 1295, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_10 :
    ltS65_boxOk 4 ⟨1295, 1297, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_11 :
    ltS65_boxOk 4 ⟨1297, 1299, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_12 :
    ltS65_boxOk 4 ⟨1299, 1301, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_13 :
    ltS65_boxOk 4 ⟨1301, 1303, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_14 :
    ltS65_boxOk 4 ⟨1303, 1305, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_15 :
    ltS65_boxOk 4 ⟨1305, 1307, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_16 :
    ltS65_boxOk 4 ⟨1307, 1309, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_17 :
    ltS65_boxOk 4 ⟨1309, 1311, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_18 :
    ltS65_boxOk 4 ⟨1311, 1313, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_19 :
    ltS65_boxOk 4 ⟨1313, 1315, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_20 :
    ltS65_boxOk 4 ⟨1315, 1317, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_21 :
    ltS65_boxOk 4 ⟨1317, 1319, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_22 :
    ltS65_boxOk 4 ⟨1319, 1321, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_23 :
    ltS65_boxOk 4 ⟨1321, 1323, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_24 :
    ltS65_boxOk 4 ⟨1323, 1325, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_25 :
    ltS65_boxOk 4 ⟨1325, 1327, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_26 :
    ltS65_boxOk 4 ⟨1327, 1329, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_27 :
    ltS65_boxOk 4 ⟨1329, 1331, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_28 :
    ltS65_boxOk 4 ⟨1331, 1333, 256, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_29 :
    ltS65_boxOk 4 ⟨1333, 1334, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_30 :
    ltS65_boxOk 4 ⟨1334, 1335, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_31 :
    ltS65_boxOk 4 ⟨1335, 1336, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_32 :
    ltS65_boxOk 4 ⟨1336, 1337, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_33 :
    ltS65_boxOk 4 ⟨1337, 1338, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_34 :
    ltS65_boxOk 4 ⟨1338, 1339, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_35 :
    ltS65_boxOk 4 ⟨1339, 1340, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_36 :
    ltS65_boxOk 4 ⟨1340, 1341, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_37 :
    ltS65_boxOk 4 ⟨1341, 1342, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_38 :
    ltS65_boxOk 4 ⟨1342, 1343, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_39 :
    ltS65_boxOk 4 ⟨1343, 1344, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_40 :
    ltS65_boxOk 4 ⟨1344, 1345, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_41 :
    ltS65_boxOk 4 ⟨1345, 1346, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_42 :
    ltS65_boxOk 4 ⟨1346, 1347, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_43 :
    ltS65_boxOk 4 ⟨1347, 1348, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_44 :
    ltS65_boxOk 4 ⟨1348, 1349, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_45 :
    ltS65_boxOk 4 ⟨1349, 1350, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_46 :
    ltS65_boxOk 4 ⟨1350, 1351, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_47 :
    ltS65_boxOk 4 ⟨1351, 1352, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_48 :
    ltS65_boxOk 4 ⟨1352, 1353, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_49 :
    ltS65_boxOk 4 ⟨1353, 1354, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_50 :
    ltS65_boxOk 4 ⟨1354, 1355, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_51 :
    ltS65_boxOk 4 ⟨1355, 1356, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_52 :
    ltS65_boxOk 4 ⟨1356, 1357, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_53 :
    ltS65_boxOk 4 ⟨1357, 1358, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_54 :
    ltS65_boxOk 4 ⟨1358, 1359, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_55 :
    ltS65_boxOk 4 ⟨1359, 1360, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_56 :
    ltS65_boxOk 4 ⟨1360, 1361, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_57 :
    ltS65_boxOk 4 ⟨1361, 1362, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_58 :
    ltS65_boxOk 4 ⟨1362, 1363, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_59 :
    ltS65_boxOk 4 ⟨1363, 1364, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_60 :
    ltS65_boxOk 4 ⟨1364, 1365, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_61 :
    ltS65_boxOk 4 ⟨1365, 1366, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_62 :
    ltS65_boxOk 4 ⟨1366, 1367, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_63 :
    ltS65_boxOk 4 ⟨1367, 1368, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_64 :
    ltS65_boxOk 4 ⟨1368, 1369, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_65 :
    ltS65_boxOk 4 ⟨1369, 1370, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_66 :
    ltS65_boxOk 4 ⟨1370, 1371, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_67 :
    ltS65_boxOk 4 ⟨1371, 1372, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_68 :
    ltS65_boxOk 4 ⟨1372, 1373, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_69 :
    ltS65_boxOk 4 ⟨1373, 1374, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_70 :
    ltS65_boxOk 4 ⟨1374, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_71 :
    ltS65_boxOk 4 ⟨1375, 1376, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_72 :
    ltS65_boxOk 4 ⟨1376, 1377, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_73 :
    ltS65_boxOk 4 ⟨1377, 1378, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_74 :
    ltS65_boxOk 4 ⟨1378, 1379, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_75 :
    ltS65_boxOk 4 ⟨1379, 1380, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_76 :
    ltS65_boxOk 4 ⟨1380, 1381, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_77 :
    ltS65_boxOk 4 ⟨1381, 1382, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_78 :
    ltS65_boxOk 4 ⟨1382, 1383, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_79 :
    ltS65_boxOk 4 ⟨1383, 1384, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_80 :
    ltS65_boxOk 4 ⟨1384, 1385, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_81 :
    ltS65_boxOk 4 ⟨1385, 1386, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_82 :
    ltS65_boxOk 4 ⟨1386, 1387, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_83 :
    ltS65_boxOk 4 ⟨1387, 1388, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_84 :
    ltS65_boxOk 4 ⟨1388, 1389, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_85 :
    ltS65_boxOk 4 ⟨1389, 1390, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_86 :
    ltS65_boxOk 4 ⟨1390, 1391, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_87 :
    ltS65_boxOk 4 ⟨1391, 1393, 256, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_88 :
    ltS65_boxOk 4 ⟨1393, 1395, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_89 :
    ltS65_boxOk 4 ⟨1395, 1397, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_90 :
    ltS65_boxOk 4 ⟨1397, 1399, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_91 :
    ltS65_boxOk 4 ⟨1399, 1401, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_92 :
    ltS65_boxOk 4 ⟨1401, 1403, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_93 :
    ltS65_boxOk 4 ⟨1403, 1405, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_94 :
    ltS65_boxOk 4 ⟨1405, 1407, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_95 :
    ltS65_boxOk 4 ⟨1407, 1409, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_96 :
    ltS65_boxOk 4 ⟨1409, 1411, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_97 :
    ltS65_boxOk 4 ⟨1411, 1413, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_98 :
    ltS65_boxOk 4 ⟨1413, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_99 :
    ltS65_boxOk 4 ⟨1415, 1417, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_100 :
    ltS65_boxOk 4 ⟨1417, 1419, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_101 :
    ltS65_boxOk 4 ⟨1419, 1421, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_102 :
    ltS65_boxOk 4 ⟨1421, 1423, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_103 :
    ltS65_boxOk 4 ⟨1423, 1425, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_104 :
    ltS65_boxOk 4 ⟨1425, 1427, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_105 :
    ltS65_boxOk 4 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_106 :
    ltS65_boxOk 4 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_107 :
    ltS65_boxOk 4 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_108 :
    ltS65_boxOk 4 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_109 :
    ltS65_boxOk 4 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_110 :
    ltS65_boxOk 4 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_111 :
    ltS65_boxOk 4 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_112 :
    ltS65_boxOk 4 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_113 :
    ltS65_boxOk 4 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_114 :
    ltS65_boxOk 4 ⟨1445, 1447, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_115 :
    ltS65_boxOk 4 ⟨1447, 1449, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_116 :
    ltS65_boxOk 4 ⟨1449, 1451, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_117 :
    ltS65_boxOk 4 ⟨1451, 1453, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_118 :
    ltS65_boxOk 4 ⟨1453, 1455, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_119 :
    ltS65_boxOk 4 ⟨1455, 1457, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_120 :
    ltS65_boxOk 4 ⟨1457, 1459, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_121 :
    ltS65_boxOk 4 ⟨1459, 1461, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_122 :
    ltS65_boxOk 4 ⟨1461, 1465, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_123 :
    ltS65_boxOk 4 ⟨1465, 1469, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_124 :
    ltS65_boxOk 4 ⟨1469, 1473, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_125 :
    ltS65_boxOk 4 ⟨1473, 1477, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_126 :
    ltS65_boxOk 4 ⟨1477, 1481, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_127 :
    ltS65_boxOk 4 ⟨1481, 1485, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_128 :
    ltS65_boxOk 4 ⟨1485, 1489, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_129 :
    ltS65_boxOk 4 ⟨1489, 1493, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_130 :
    ltS65_boxOk 4 ⟨1493, 1497, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_131 :
    ltS65_boxOk 4 ⟨1497, 1501, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_132 :
    ltS65_boxOk 4 ⟨1501, 1505, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_133 :
    ltS65_boxOk 4 ⟨1505, 1509, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_134 :
    ltS65_boxOk 4 ⟨1509, 1513, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_135 :
    ltS65_boxOk 4 ⟨1513, 1517, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_136 :
    ltS65_boxOk 4 ⟨1517, 1521, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_137 :
    ltS65_boxOk 4 ⟨1521, 1525, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_138 :
    ltS65_boxOk 4 ⟨1525, 1529, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_139 :
    ltS65_boxOk 4 ⟨1529, 1533, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_140 :
    ltS65_boxOk 4 ⟨1533, 1537, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_141 :
    ltS65_boxOk 4 ⟨1537, 1541, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_142 :
    ltS65_boxOk 4 ⟨1541, 1545, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_143 :
    ltS65_boxOk 4 ⟨1545, 1549, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_144 :
    ltS65_boxOk 4 ⟨1549, 1553, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_145 :
    ltS65_boxOk 4 ⟨1553, 1557, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_146 :
    ltS65_boxOk 4 ⟨1557, 1561, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_147 :
    ltS65_boxOk 4 ⟨1561, 1565, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_148 :
    ltS65_boxOk 4 ⟨1565, 1569, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_149 :
    ltS65_boxOk 4 ⟨1569, 1573, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_150 :
    ltS65_boxOk 4 ⟨1573, 1577, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_151 :
    ltS65_boxOk 4 ⟨1577, 1581, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_152 :
    ltS65_boxOk 4 ⟨1581, 1585, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_153 :
    ltS65_boxOk 4 ⟨1585, 1589, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_154 :
    ltS65_boxOk 4 ⟨1589, 1593, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_155 :
    ltS65_boxOk 4 ⟨1593, 1597, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_156 :
    ltS65_boxOk 4 ⟨1597, 1601, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_157 :
    ltS65_boxOk 4 ⟨1601, 1605, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_158 :
    ltS65_boxOk 4 ⟨1605, 1609, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_159 :
    ltS65_boxOk 4 ⟨1609, 1613, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_160 :
    ltS65_boxOk 4 ⟨1613, 1617, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_161 :
    ltS65_boxOk 4 ⟨1617, 1621, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_162 :
    ltS65_boxOk 4 ⟨1621, 1625, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_163 :
    ltS65_boxOk 4 ⟨1625, 1629, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_164 :
    ltS65_boxOk 4 ⟨1629, 1633, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_165 :
    ltS65_boxOk 4 ⟨1633, 1637, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_166 :
    ltS65_boxOk 4 ⟨1637, 1641, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_167 :
    ltS65_boxOk 4 ⟨1641, 1645, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_168 :
    ltS65_boxOk 4 ⟨1645, 1649, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_169 :
    ltS65_boxOk 4 ⟨1649, 1653, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_170 :
    ltS65_boxOk 4 ⟨1653, 1657, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_171 :
    ltS65_boxOk 4 ⟨1657, 1661, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_172 :
    ltS65_boxOk 4 ⟨1661, 1665, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_173 :
    ltS65_boxOk 4 ⟨1665, 1669, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_174 :
    ltS65_boxOk 4 ⟨1669, 1673, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_175 :
    ltS65_boxOk 4 ⟨1673, 1677, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_176 :
    ltS65_boxOk 4 ⟨1677, 1681, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_177 :
    ltS65_boxOk 4 ⟨1681, 1685, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_178 :
    ltS65_boxOk 4 ⟨1685, 1689, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_179 :
    ltS65_boxOk 4 ⟨1689, 1693, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_180 :
    ltS65_boxOk 4 ⟨1693, 1697, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_181 :
    ltS65_boxOk 4 ⟨1697, 1701, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_182 :
    ltS65_boxOk 4 ⟨1701, 1705, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_183 :
    ltS65_boxOk 4 ⟨1705, 1709, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_184 :
    ltS65_boxOk 4 ⟨1709, 1713, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_185 :
    ltS65_boxOk 4 ⟨1713, 1717, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_186 :
    ltS65_boxOk 4 ⟨1717, 1721, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_187 :
    ltS65_boxOk 4 ⟨1721, 1725, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_188 :
    ltS65_boxOk 4 ⟨1725, 1729, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_189 :
    ltS65_boxOk 4 ⟨1729, 1733, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_190 :
    ltS65_boxOk 4 ⟨1733, 1737, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_191 :
    ltS65_boxOk 4 ⟨1737, 1741, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_192 :
    ltS65_boxOk 4 ⟨1741, 1745, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_193 :
    ltS65_boxOk 4 ⟨1745, 1749, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_194 :
    ltS65_boxOk 4 ⟨1749, 1753, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_195 :
    ltS65_boxOk 4 ⟨1753, 1757, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_196 :
    ltS65_boxOk 4 ⟨1757, 1761, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_197 :
    ltS65_boxOk 4 ⟨1761, 1765, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_198 :
    ltS65_boxOk 4 ⟨1765, 1769, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_199 :
    ltS65_boxOk 4 ⟨1769, 1773, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_200 :
    ltS65_boxOk 4 ⟨1773, 1777, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_201 :
    ltS65_boxOk 4 ⟨1777, 1781, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_202 :
    ltS65_boxOk 4 ⟨1781, 1785, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_203 :
    ltS65_boxOk 4 ⟨1785, 1789, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_204 :
    ltS65_boxOk 4 ⟨1789, 1793, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_205 :
    ltS65_boxOk 4 ⟨1793, 1797, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_206 :
    ltS65_boxOk 4 ⟨1797, 1801, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_207 :
    ltS65_boxOk 4 ⟨1801, 1805, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_208 :
    ltS65_boxOk 4 ⟨1805, 1809, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_209 :
    ltS65_boxOk 4 ⟨1809, 1813, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_210 :
    ltS65_boxOk 4 ⟨1813, 1817, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_211 :
    ltS65_boxOk 4 ⟨1817, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_212 :
    ltS65_boxOk 4 ⟨1821, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_213 :
    ltS65_boxOk 4 ⟨1825, 1829, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_214 :
    ltS65_boxOk 4 ⟨1829, 1833, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_215 :
    ltS65_boxOk 4 ⟨1833, 1837, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_216 :
    ltS65_boxOk 4 ⟨1837, 1841, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_217 :
    ltS65_boxOk 4 ⟨1841, 1845, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_218 :
    ltS65_boxOk 4 ⟨1845, 1849, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_219 :
    ltS65_boxOk 4 ⟨1849, 1853, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_220 :
    ltS65_boxOk 4 ⟨1853, 1857, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_221 :
    ltS65_boxOk 4 ⟨1857, 1861, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_222 :
    ltS65_boxOk 4 ⟨1861, 1865, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_223 :
    ltS65_boxOk 4 ⟨1865, 1869, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_224 :
    ltS65_boxOk 4 ⟨1869, 1873, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_225 :
    ltS65_boxOk 4 ⟨1873, 1875, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_226 :
    ltS65_boxOk 4 ⟨1875, 1877, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_227 :
    ltS65_boxOk 4 ⟨1877, 1879, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_228 :
    ltS65_boxOk 4 ⟨1879, 1881, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_229 :
    ltS65_boxOk 4 ⟨1881, 1883, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_230 :
    ltS65_boxOk 4 ⟨1883, 1885, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_231 :
    ltS65_boxOk 4 ⟨1885, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_232 :
    ltS65_boxOk 4 ⟨1887, 1889, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_233 :
    ltS65_boxOk 4 ⟨1889, 1891, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_234 :
    ltS65_boxOk 4 ⟨1891, 1893, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_235 :
    ltS65_boxOk 4 ⟨1893, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_236 :
    ltS65_boxOk 4 ⟨1895, 1897, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_237 :
    ltS65_boxOk 4 ⟨1897, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_238 :
    ltS65_boxOk 4 ⟨1899, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_239 :
    ltS65_boxOk 4 ⟨1901, 1903, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_240 :
    ltS65_boxOk 4 ⟨1903, 1905, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_241 :
    ltS65_boxOk 4 ⟨1905, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_242 :
    ltS65_boxOk 4 ⟨1907, 1909, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_243 :
    ltS65_boxOk 4 ⟨1909, 1911, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_244 :
    ltS65_boxOk 4 ⟨1911, 1913, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_245 :
    ltS65_boxOk 4 ⟨1913, 1915, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_246 :
    ltS65_boxOk 4 ⟨1915, 1917, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_247 :
    ltS65_boxOk 4 ⟨1917, 1919, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_248 :
    ltS65_boxOk 4 ⟨1919, 1921, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_249 :
    ltS65_boxOk 4 ⟨1921, 1923, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_250 :
    ltS65_boxOk 4 ⟨1923, 1925, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_251 :
    ltS65_boxOk 4 ⟨1925, 1927, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_252 :
    ltS65_boxOk 4 ⟨1927, 1929, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_253 :
    ltS65_boxOk 4 ⟨1929, 1931, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_254 :
    ltS65_boxOk 4 ⟨1931, 1933, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_255 :
    ltS65_boxOk 4 ⟨1933, 1935, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_256 :
    ltS65_boxOk 4 ⟨1935, 1937, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_257 :
    ltS65_boxOk 4 ⟨1937, 1939, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_258 :
    ltS65_boxOk 4 ⟨1939, 1941, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_259 :
    ltS65_boxOk 4 ⟨1941, 1943, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_260 :
    ltS65_boxOk 4 ⟨1943, 1945, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_261 :
    ltS65_boxOk 4 ⟨1945, 1947, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_262 :
    ltS65_boxOk 4 ⟨1947, 1949, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_263 :
    ltS65_boxOk 4 ⟨1949, 1951, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_264 :
    ltS65_boxOk 4 ⟨1951, 1953, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_265 :
    ltS65_boxOk 4 ⟨1953, 1955, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_266 :
    ltS65_boxOk 4 ⟨1955, 1957, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_267 :
    ltS65_boxOk 4 ⟨1957, 1959, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_268 :
    ltS65_boxOk 4 ⟨1959, 1961, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_269 :
    ltS65_boxOk 4 ⟨1961, 1963, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_270 :
    ltS65_boxOk 4 ⟨1963, 1965, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_271 :
    ltS65_boxOk 4 ⟨1965, 1967, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_272 :
    ltS65_boxOk 4 ⟨1967, 1969, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_273 :
    ltS65_boxOk 4 ⟨1969, 1971, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_274 :
    ltS65_boxOk 4 ⟨1971, 1973, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_275 :
    ltS65_boxOk 4 ⟨1973, 1975, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_276 :
    ltS65_boxOk 4 ⟨1975, 1977, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_277 :
    ltS65_boxOk 4 ⟨1977, 1979, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_278 :
    ltS65_boxOk 4 ⟨1979, 1981, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_279 :
    ltS65_boxOk 4 ⟨1981, 1983, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_280 :
    ltS65_boxOk 4 ⟨1983, 1985, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_281 :
    ltS65_boxOk 4 ⟨1985, 1987, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_282 :
    ltS65_boxOk 4 ⟨1987, 1989, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_283 :
    ltS65_boxOk 4 ⟨1989, 1991, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_284 :
    ltS65_boxOk 4 ⟨1991, 1993, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_285 :
    ltS65_boxOk 4 ⟨1993, 1995, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_286 :
    ltS65_boxOk 4 ⟨1995, 1997, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_287 :
    ltS65_boxOk 4 ⟨1997, 1999, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_288 :
    ltS65_boxOk 4 ⟨1999, 2001, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_289 :
    ltS65_boxOk 4 ⟨2001, 2003, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_290 :
    ltS65_boxOk 4 ⟨2003, 2005, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_291 :
    ltS65_boxOk 4 ⟨2005, 2007, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_292 :
    ltS65_boxOk 4 ⟨2007, 2009, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_293 :
    ltS65_boxOk 4 ⟨2009, 2011, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_294 :
    ltS65_boxOk 4 ⟨2011, 2013, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_295 :
    ltS65_boxOk 4 ⟨2013, 2017, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_296 :
    ltS65_boxOk 4 ⟨2017, 2021, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_297 :
    ltS65_boxOk 4 ⟨2021, 2025, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_298 :
    ltS65_boxOk 4 ⟨2025, 2029, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_299 :
    ltS65_boxOk 4 ⟨2029, 2033, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_300 :
    ltS65_boxOk 4 ⟨2033, 2037, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_301 :
    ltS65_boxOk 4 ⟨2037, 2041, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_302 :
    ltS65_boxOk 4 ⟨2041, 2045, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_303 :
    ltS65_boxOk 4 ⟨2045, 2049, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_304 :
    ltS65_boxOk 4 ⟨2049, 2053, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_305 :
    ltS65_boxOk 4 ⟨2053, 2057, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_306 :
    ltS65_boxOk 4 ⟨2057, 2061, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_307 :
    ltS65_boxOk 4 ⟨2061, 2065, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_308 :
    ltS65_boxOk 4 ⟨2065, 2069, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_309 :
    ltS65_boxOk 4 ⟨2069, 2073, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_310 :
    ltS65_boxOk 4 ⟨2073, 2077, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_311 :
    ltS65_boxOk 4 ⟨2077, 2081, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_312 :
    ltS65_boxOk 4 ⟨2081, 2085, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_313 :
    ltS65_boxOk 4 ⟨2085, 2089, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_314 :
    ltS65_boxOk 4 ⟨2089, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_315 :
    ltS65_boxOk 4 ⟨2093, 2097, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_316 :
    ltS65_boxOk 4 ⟨2097, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_317 :
    ltS65_boxOk 4 ⟨2101, 2105, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_318 :
    ltS65_boxOk 4 ⟨2105, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_319 :
    ltS65_boxOk 4 ⟨2109, 2113, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_320 :
    ltS65_boxOk 4 ⟨2113, 2121, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_321 :
    ltS65_boxOk 4 ⟨2121, 2129, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_322 :
    ltS65_boxOk 4 ⟨2129, 2137, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_323 :
    ltS65_boxOk 4 ⟨2137, 2145, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_324 :
    ltS65_boxOk 4 ⟨2145, 2153, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_325 :
    ltS65_boxOk 4 ⟨2153, 2161, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_326 :
    ltS65_boxOk 4 ⟨2161, 2169, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_327 :
    ltS65_boxOk 4 ⟨2169, 2177, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_328 :
    ltS65_boxOk 4 ⟨2177, 2185, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_329 :
    ltS65_boxOk 4 ⟨2185, 2193, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_330 :
    ltS65_boxOk 4 ⟨2193, 2201, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_331 :
    ltS65_boxOk 4 ⟨2201, 2209, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_332 :
    ltS65_boxOk 4 ⟨2209, 2217, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_333 :
    ltS65_boxOk 4 ⟨2217, 2225, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_334 :
    ltS65_boxOk 4 ⟨2225, 2233, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_335 :
    ltS65_boxOk 4 ⟨2233, 2241, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_336 :
    ltS65_boxOk 4 ⟨2241, 2249, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_337 :
    ltS65_boxOk 4 ⟨2249, 2257, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_338 :
    ltS65_boxOk 4 ⟨2257, 2265, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_339 :
    ltS65_boxOk 4 ⟨2265, 2273, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_340 :
    ltS65_boxOk 4 ⟨2273, 2281, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_341 :
    ltS65_boxOk 4 ⟨2281, 2289, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_342 :
    ltS65_boxOk 4 ⟨2289, 2297, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_343 :
    ltS65_boxOk 4 ⟨2297, 2305, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_344 :
    ltS65_boxOk 4 ⟨2305, 2313, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_345 :
    ltS65_boxOk 4 ⟨2313, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_346 :
    ltS65_boxOk 4 ⟨2329, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_347 :
    ltS65_boxOk 4 ⟨2345, 2361, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_348 :
    ltS65_boxOk 4 ⟨2361, 2377, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_349 :
    ltS65_boxOk 4 ⟨2377, 2393, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_350 :
    ltS65_boxOk 4 ⟨2393, 2409, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_351 :
    ltS65_boxOk 4 ⟨2409, 2425, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_352 :
    ltS65_boxOk 4 ⟨2425, 2441, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_353 :
    ltS65_boxOk 4 ⟨2441, 2457, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_354 :
    ltS65_boxOk 4 ⟨2457, 2473, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_355 :
    ltS65_boxOk 4 ⟨2473, 2489, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_356 :
    ltS65_boxOk 4 ⟨2489, 2505, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_357 :
    ltS65_boxOk 4 ⟨2505, 2521, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_358 :
    ltS65_boxOk 4 ⟨2521, 2537, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_359 :
    ltS65_boxOk 4 ⟨2537, 2553, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_360 :
    ltS65_boxOk 4 ⟨2553, 2569, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_361 :
    ltS65_boxOk 4 ⟨2569, 2585, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_362 :
    ltS65_boxOk 4 ⟨2585, 2601, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_363 :
    ltS65_boxOk 4 ⟨2601, 2617, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_364 :
    ltS65_boxOk 4 ⟨2617, 2633, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_365 :
    ltS65_boxOk 4 ⟨2633, 2649, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_366 :
    ltS65_boxOk 4 ⟨2649, 2665, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_367 :
    ltS65_boxOk 4 ⟨2665, 2697, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_368 :
    ltS65_boxOk 4 ⟨2697, 2729, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_369 :
    ltS65_boxOk 4 ⟨2729, 2761, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_370 :
    ltS65_boxOk 4 ⟨2761, 2793, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_371 :
    ltS65_boxOk 4 ⟨2793, 2825, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_372 :
    ltS65_boxOk 4 ⟨2825, 2857, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_373 :
    ltS65_boxOk 4 ⟨2857, 2889, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_374 :
    ltS65_boxOk 4 ⟨2889, 2921, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_375 :
    ltS65_boxOk 4 ⟨2921, 2953, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_376 :
    ltS65_boxOk 4 ⟨2953, 2985, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_377 :
    ltS65_boxOk 4 ⟨2985, 3017, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_378 :
    ltS65_boxOk 4 ⟨3017, 3049, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_379 :
    ltS65_boxOk 4 ⟨3049, 3081, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_380 :
    ltS65_boxOk 4 ⟨3081, 3113, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_381 :
    ltS65_boxOk 4 ⟨3113, 3145, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_382 :
    ltS65_boxOk 4 ⟨3145, 3177, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_383 :
    ltS65_boxOk 4 ⟨3177, 3209, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_384 :
    ltS65_boxOk 4 ⟨3209, 3241, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_385 :
    ltS65_boxOk 4 ⟨3241, 3273, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_386 :
    ltS65_boxOk 4 ⟨3273, 3337, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_387 :
    ltS65_boxOk 4 ⟨3337, 3401, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_388 :
    ltS65_boxOk 4 ⟨3401, 3465, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_389 :
    ltS65_boxOk 4 ⟨3465, 3529, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_390 :
    ltS65_boxOk 4 ⟨3529, 3593, 256, 24, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_391 :
    ltS65_boxOk 4 ⟨3593, 3657, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_392 :
    ltS65_boxOk 4 ⟨3657, 3721, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_393 :
    ltS65_boxOk 4 ⟨3721, 3785, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_394 :
    ltS65_boxOk 4 ⟨3785, 3849, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_395 :
    ltS65_boxOk 4 ⟨3849, 3913, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_396 :
    ltS65_boxOk 4 ⟨3913, 3977, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_397 :
    ltS65_boxOk 4 ⟨3977, 4041, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_398 :
    ltS65_boxOk 4 ⟨4041, 4105, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_399 :
    ltS65_boxOk 4 ⟨4105, 4169, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_400 :
    ltS65_boxOk 4 ⟨4169, 4233, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_401 :
    ltS65_boxOk 4 ⟨4233, 4297, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_402 :
    ltS65_boxOk 4 ⟨4297, 4361, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_403 :
    ltS65_boxOk 4 ⟨4361, 4489, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_404 :
    ltS65_boxOk 4 ⟨4489, 4617, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_405 :
    ltS65_boxOk 4 ⟨4617, 4745, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_406 :
    ltS65_boxOk 4 ⟨4745, 4873, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_407 :
    ltS65_boxOk 4 ⟨4873, 5001, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_408 :
    ltS65_boxOk 4 ⟨5001, 5129, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_409 :
    ltS65_boxOk 4 ⟨5129, 5257, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_410 :
    ltS65_boxOk 4 ⟨5257, 5385, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_411 :
    ltS65_boxOk 4 ⟨5385, 5513, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_412 :
    ltS65_boxOk 4 ⟨5513, 5641, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_413 :
    ltS65_boxOk 4 ⟨5641, 5769, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_414 :
    ltS65_boxOk 4 ⟨5769, 5897, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_415 :
    ltS65_boxOk 4 ⟨5897, 6025, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_416 :
    ltS65_boxOk 4 ⟨6025, 6153, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_417 :
    ltS65_boxOk 4 ⟨6153, 6281, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_418 :
    ltS65_boxOk 4 ⟨6281, 6537, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_419 :
    ltS65_boxOk 4 ⟨6537, 6793, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_420 :
    ltS65_boxOk 4 ⟨6793, 7049, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_421 :
    ltS65_boxOk 4 ⟨7049, 7305, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_422 :
    ltS65_boxOk 4 ⟨7305, 7561, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_423 :
    ltS65_boxOk 4 ⟨7561, 7817, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_424 :
    ltS65_boxOk 4 ⟨7817, 8073, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_425 :
    ltS65_boxOk 4 ⟨8073, 8329, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_426 :
    ltS65_boxOk 4 ⟨8329, 8585, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_427 :
    ltS65_boxOk 4 ⟨8585, 8841, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_428 :
    ltS65_boxOk 4 ⟨8841, 9097, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_429 :
    ltS65_boxOk 4 ⟨9097, 9353, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_430 :
    ltS65_boxOk 4 ⟨9353, 9609, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_431 :
    ltS65_boxOk 4 ⟨9609, 9865, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_432 :
    ltS65_boxOk 4 ⟨9865, 10377, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_433 :
    ltS65_boxOk 4 ⟨10377, 10889, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_434 :
    ltS65_boxOk 4 ⟨10889, 11401, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_435 :
    ltS65_boxOk 4 ⟨11401, 11913, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_436 :
    ltS65_boxOk 4 ⟨11913, 12425, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_437 :
    ltS65_boxOk 4 ⟨12425, 12937, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_438 :
    ltS65_boxOk 4 ⟨12937, 13449, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_439 :
    ltS65_boxOk 4 ⟨13449, 13961, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_440 :
    ltS65_boxOk 4 ⟨13961, 14473, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_441 :
    ltS65_boxOk 4 ⟨28946, 29833, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_442 :
    ltS65_boxOk 4 ⟨29833, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1364 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      5 1 (ltS65_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_59 <|
  hr
private theorem ltS65_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1457 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1364 256 (ltS65_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_119 <|
  hr
private theorem ltS65_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1693 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1457 256 (ltS65_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_179 <|
  hr
private theorem ltS65_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1903 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1693 256 (ltS65_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_239 <|
  hr
private theorem ltS65_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      2033 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      1903 256 (ltS65_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_299 <|
  hr
private theorem ltS65_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      2553 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      2033 256 (ltS65_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_359 <|
  hr
private theorem ltS65_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      6793 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      2553 256 (ltS65_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_419 <|
  hr
private theorem ltS65_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      6793 256 ltS65_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp4_442 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      4 60 1
      5 1 ltS65_sp4_boxes = true :=
  ltS65_sp4_ok_s0 <|
  ltS65_sp4_ok_s1 <|
  ltS65_sp4_ok_s2 <|
  ltS65_sp4_ok_s3 <|
  ltS65_sp4_ok_s4 <|
  ltS65_sp4_ok_s5 <|
  ltS65_sp4_ok_s6 <|
  ltS65_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
