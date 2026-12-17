/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS54Core

/-!
# Single Spin Chunk 1 for `[0.5140, 0.5145] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS54` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS54_sp4_0 :
    ltS54_boxOk 4 ⟨1280, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_1 :
    ltS54_boxOk 4 ⟨1281, 1282, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_2 :
    ltS54_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_3 :
    ltS54_boxOk 4 ⟨1283, 1284, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_4 :
    ltS54_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_5 :
    ltS54_boxOk 4 ⟨1285, 1286, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_6 :
    ltS54_boxOk 4 ⟨1286, 1287, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_7 :
    ltS54_boxOk 4 ⟨1287, 1288, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_8 :
    ltS54_boxOk 4 ⟨1288, 1289, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_9 :
    ltS54_boxOk 4 ⟨1289, 1290, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_10 :
    ltS54_boxOk 4 ⟨1290, 1291, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_11 :
    ltS54_boxOk 4 ⟨1291, 1292, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_12 :
    ltS54_boxOk 4 ⟨1292, 1293, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_13 :
    ltS54_boxOk 4 ⟨1293, 1294, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_14 :
    ltS54_boxOk 4 ⟨1294, 1295, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_15 :
    ltS54_boxOk 4 ⟨1295, 1296, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_16 :
    ltS54_boxOk 4 ⟨1296, 1297, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_17 :
    ltS54_boxOk 4 ⟨1297, 1298, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_18 :
    ltS54_boxOk 4 ⟨1298, 1299, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_19 :
    ltS54_boxOk 4 ⟨1299, 1300, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_20 :
    ltS54_boxOk 4 ⟨1300, 1301, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_21 :
    ltS54_boxOk 4 ⟨1301, 1302, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_22 :
    ltS54_boxOk 4 ⟨1302, 1303, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_23 :
    ltS54_boxOk 4 ⟨1303, 1304, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_24 :
    ltS54_boxOk 4 ⟨1304, 1305, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_25 :
    ltS54_boxOk 4 ⟨1305, 1306, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_26 :
    ltS54_boxOk 4 ⟨1306, 1307, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_27 :
    ltS54_boxOk 4 ⟨1307, 1308, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_28 :
    ltS54_boxOk 4 ⟨1308, 1309, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_29 :
    ltS54_boxOk 4 ⟨1309, 1310, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_30 :
    ltS54_boxOk 4 ⟨1310, 1311, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_31 :
    ltS54_boxOk 4 ⟨1311, 1312, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_32 :
    ltS54_boxOk 4 ⟨1312, 1313, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_33 :
    ltS54_boxOk 4 ⟨1313, 1314, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_34 :
    ltS54_boxOk 4 ⟨1314, 1315, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_35 :
    ltS54_boxOk 4 ⟨1315, 1316, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_36 :
    ltS54_boxOk 4 ⟨1316, 1317, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_37 :
    ltS54_boxOk 4 ⟨1317, 1318, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_38 :
    ltS54_boxOk 4 ⟨1318, 1319, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_39 :
    ltS54_boxOk 4 ⟨1319, 1320, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_40 :
    ltS54_boxOk 4 ⟨1320, 1321, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_41 :
    ltS54_boxOk 4 ⟨1321, 1322, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_42 :
    ltS54_boxOk 4 ⟨1322, 1323, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_43 :
    ltS54_boxOk 4 ⟨1323, 1324, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_44 :
    ltS54_boxOk 4 ⟨1324, 1325, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_45 :
    ltS54_boxOk 4 ⟨1325, 1326, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_46 :
    ltS54_boxOk 4 ⟨1326, 1327, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_47 :
    ltS54_boxOk 4 ⟨1327, 1328, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_48 :
    ltS54_boxOk 4 ⟨1328, 1329, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_49 :
    ltS54_boxOk 4 ⟨1329, 1330, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_50 :
    ltS54_boxOk 4 ⟨1330, 1331, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_51 :
    ltS54_boxOk 4 ⟨1331, 1332, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_52 :
    ltS54_boxOk 4 ⟨1332, 1333, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_53 :
    ltS54_boxOk 4 ⟨1333, 1334, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_54 :
    ltS54_boxOk 4 ⟨1334, 1335, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_55 :
    ltS54_boxOk 4 ⟨1335, 1336, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_56 :
    ltS54_boxOk 4 ⟨1336, 1337, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_57 :
    ltS54_boxOk 4 ⟨1337, 1338, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_58 :
    ltS54_boxOk 4 ⟨1338, 1339, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_59 :
    ltS54_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_60 :
    ltS54_boxOk 4 ⟨1340, 1341, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_61 :
    ltS54_boxOk 4 ⟨1341, 1343, 256, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_62 :
    ltS54_boxOk 4 ⟨1343, 1345, 256, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_63 :
    ltS54_boxOk 4 ⟨1345, 1347, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_64 :
    ltS54_boxOk 4 ⟨1347, 1349, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_65 :
    ltS54_boxOk 4 ⟨1349, 1351, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_66 :
    ltS54_boxOk 4 ⟨1351, 1353, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_67 :
    ltS54_boxOk 4 ⟨1353, 1355, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_68 :
    ltS54_boxOk 4 ⟨1355, 1357, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_69 :
    ltS54_boxOk 4 ⟨1357, 1359, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_70 :
    ltS54_boxOk 4 ⟨1359, 1361, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_71 :
    ltS54_boxOk 4 ⟨1361, 1363, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_72 :
    ltS54_boxOk 4 ⟨1363, 1365, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_73 :
    ltS54_boxOk 4 ⟨1365, 1367, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_74 :
    ltS54_boxOk 4 ⟨1367, 1369, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_75 :
    ltS54_boxOk 4 ⟨1369, 1371, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_76 :
    ltS54_boxOk 4 ⟨1371, 1373, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_77 :
    ltS54_boxOk 4 ⟨1373, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_78 :
    ltS54_boxOk 4 ⟨1375, 1377, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_79 :
    ltS54_boxOk 4 ⟨1377, 1379, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_80 :
    ltS54_boxOk 4 ⟨1379, 1381, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_81 :
    ltS54_boxOk 4 ⟨1381, 1383, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_82 :
    ltS54_boxOk 4 ⟨1383, 1385, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_83 :
    ltS54_boxOk 4 ⟨1385, 1387, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_84 :
    ltS54_boxOk 4 ⟨1387, 1389, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_85 :
    ltS54_boxOk 4 ⟨1389, 1391, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_86 :
    ltS54_boxOk 4 ⟨1391, 1393, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_87 :
    ltS54_boxOk 4 ⟨1393, 1395, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_88 :
    ltS54_boxOk 4 ⟨1395, 1397, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_89 :
    ltS54_boxOk 4 ⟨1397, 1399, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_90 :
    ltS54_boxOk 4 ⟨1399, 1401, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_91 :
    ltS54_boxOk 4 ⟨1401, 1403, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_92 :
    ltS54_boxOk 4 ⟨1403, 1405, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_93 :
    ltS54_boxOk 4 ⟨1405, 1407, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_94 :
    ltS54_boxOk 4 ⟨1407, 1409, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_95 :
    ltS54_boxOk 4 ⟨1409, 1411, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_96 :
    ltS54_boxOk 4 ⟨1411, 1413, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_97 :
    ltS54_boxOk 4 ⟨1413, 1415, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_98 :
    ltS54_boxOk 4 ⟨1415, 1417, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_99 :
    ltS54_boxOk 4 ⟨1417, 1419, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_100 :
    ltS54_boxOk 4 ⟨1419, 1421, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_101 :
    ltS54_boxOk 4 ⟨1421, 1423, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_102 :
    ltS54_boxOk 4 ⟨1423, 1425, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_103 :
    ltS54_boxOk 4 ⟨1425, 1427, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_104 :
    ltS54_boxOk 4 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_105 :
    ltS54_boxOk 4 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_106 :
    ltS54_boxOk 4 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_107 :
    ltS54_boxOk 4 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_108 :
    ltS54_boxOk 4 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_109 :
    ltS54_boxOk 4 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_110 :
    ltS54_boxOk 4 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_111 :
    ltS54_boxOk 4 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_112 :
    ltS54_boxOk 4 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_113 :
    ltS54_boxOk 4 ⟨1445, 1447, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_114 :
    ltS54_boxOk 4 ⟨1447, 1449, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_115 :
    ltS54_boxOk 4 ⟨1449, 1451, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_116 :
    ltS54_boxOk 4 ⟨1451, 1453, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_117 :
    ltS54_boxOk 4 ⟨1453, 1455, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_118 :
    ltS54_boxOk 4 ⟨1455, 1457, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_119 :
    ltS54_boxOk 4 ⟨1457, 1459, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_120 :
    ltS54_boxOk 4 ⟨1459, 1461, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_121 :
    ltS54_boxOk 4 ⟨1461, 1463, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_122 :
    ltS54_boxOk 4 ⟨1463, 1465, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_123 :
    ltS54_boxOk 4 ⟨1465, 1467, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_124 :
    ltS54_boxOk 4 ⟨1467, 1469, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_125 :
    ltS54_boxOk 4 ⟨1469, 1471, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_126 :
    ltS54_boxOk 4 ⟨1471, 1473, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_127 :
    ltS54_boxOk 4 ⟨1473, 1475, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_128 :
    ltS54_boxOk 4 ⟨1475, 1477, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_129 :
    ltS54_boxOk 4 ⟨1477, 1479, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_130 :
    ltS54_boxOk 4 ⟨1479, 1481, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_131 :
    ltS54_boxOk 4 ⟨1481, 1483, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_132 :
    ltS54_boxOk 4 ⟨1483, 1485, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_133 :
    ltS54_boxOk 4 ⟨1485, 1487, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_134 :
    ltS54_boxOk 4 ⟨1487, 1489, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_135 :
    ltS54_boxOk 4 ⟨1489, 1491, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_136 :
    ltS54_boxOk 4 ⟨1491, 1493, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_137 :
    ltS54_boxOk 4 ⟨1493, 1495, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_138 :
    ltS54_boxOk 4 ⟨1495, 1497, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_139 :
    ltS54_boxOk 4 ⟨1497, 1499, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_140 :
    ltS54_boxOk 4 ⟨1499, 1501, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_141 :
    ltS54_boxOk 4 ⟨1501, 1503, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_142 :
    ltS54_boxOk 4 ⟨1503, 1505, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_143 :
    ltS54_boxOk 4 ⟨1505, 1507, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_144 :
    ltS54_boxOk 4 ⟨1507, 1509, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_145 :
    ltS54_boxOk 4 ⟨1509, 1511, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_146 :
    ltS54_boxOk 4 ⟨1511, 1513, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_147 :
    ltS54_boxOk 4 ⟨1513, 1515, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_148 :
    ltS54_boxOk 4 ⟨1515, 1517, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_149 :
    ltS54_boxOk 4 ⟨1517, 1519, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_150 :
    ltS54_boxOk 4 ⟨1519, 1521, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_151 :
    ltS54_boxOk 4 ⟨1521, 1523, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_152 :
    ltS54_boxOk 4 ⟨1523, 1525, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_153 :
    ltS54_boxOk 4 ⟨1525, 1527, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_154 :
    ltS54_boxOk 4 ⟨1527, 1529, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_155 :
    ltS54_boxOk 4 ⟨1529, 1531, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_156 :
    ltS54_boxOk 4 ⟨1531, 1535, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_157 :
    ltS54_boxOk 4 ⟨1535, 1539, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_158 :
    ltS54_boxOk 4 ⟨1539, 1543, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_159 :
    ltS54_boxOk 4 ⟨1543, 1547, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_160 :
    ltS54_boxOk 4 ⟨1547, 1551, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_161 :
    ltS54_boxOk 4 ⟨1551, 1555, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_162 :
    ltS54_boxOk 4 ⟨1555, 1559, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_163 :
    ltS54_boxOk 4 ⟨1559, 1563, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_164 :
    ltS54_boxOk 4 ⟨1563, 1567, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_165 :
    ltS54_boxOk 4 ⟨1567, 1571, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_166 :
    ltS54_boxOk 4 ⟨1571, 1575, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_167 :
    ltS54_boxOk 4 ⟨1575, 1579, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_168 :
    ltS54_boxOk 4 ⟨1579, 1583, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_169 :
    ltS54_boxOk 4 ⟨1583, 1587, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_170 :
    ltS54_boxOk 4 ⟨1587, 1591, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_171 :
    ltS54_boxOk 4 ⟨1591, 1595, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_172 :
    ltS54_boxOk 4 ⟨1595, 1599, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_173 :
    ltS54_boxOk 4 ⟨1599, 1603, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_174 :
    ltS54_boxOk 4 ⟨1603, 1607, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_175 :
    ltS54_boxOk 4 ⟨1607, 1611, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_176 :
    ltS54_boxOk 4 ⟨1611, 1615, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_177 :
    ltS54_boxOk 4 ⟨1615, 1619, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_178 :
    ltS54_boxOk 4 ⟨1619, 1623, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_179 :
    ltS54_boxOk 4 ⟨1623, 1627, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_180 :
    ltS54_boxOk 4 ⟨1627, 1631, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_181 :
    ltS54_boxOk 4 ⟨1631, 1635, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_182 :
    ltS54_boxOk 4 ⟨1635, 1639, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_183 :
    ltS54_boxOk 4 ⟨1639, 1643, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_184 :
    ltS54_boxOk 4 ⟨1643, 1647, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_185 :
    ltS54_boxOk 4 ⟨1647, 1651, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_186 :
    ltS54_boxOk 4 ⟨1651, 1655, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_187 :
    ltS54_boxOk 4 ⟨1655, 1659, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_188 :
    ltS54_boxOk 4 ⟨1659, 1663, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_189 :
    ltS54_boxOk 4 ⟨1663, 1667, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_190 :
    ltS54_boxOk 4 ⟨1667, 1671, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_191 :
    ltS54_boxOk 4 ⟨1671, 1675, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_192 :
    ltS54_boxOk 4 ⟨1675, 1679, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_193 :
    ltS54_boxOk 4 ⟨1679, 1683, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_194 :
    ltS54_boxOk 4 ⟨1683, 1687, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_195 :
    ltS54_boxOk 4 ⟨1687, 1691, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_196 :
    ltS54_boxOk 4 ⟨1691, 1695, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_197 :
    ltS54_boxOk 4 ⟨1695, 1699, 256, 27, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_198 :
    ltS54_boxOk 4 ⟨1699, 1701, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_199 :
    ltS54_boxOk 4 ⟨1701, 1703, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_200 :
    ltS54_boxOk 4 ⟨1703, 1705, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_201 :
    ltS54_boxOk 4 ⟨1705, 1707, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_202 :
    ltS54_boxOk 4 ⟨1707, 1709, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_203 :
    ltS54_boxOk 4 ⟨1709, 1711, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_204 :
    ltS54_boxOk 4 ⟨1711, 1713, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_205 :
    ltS54_boxOk 4 ⟨1713, 1715, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_206 :
    ltS54_boxOk 4 ⟨1715, 1717, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_207 :
    ltS54_boxOk 4 ⟨1717, 1719, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_208 :
    ltS54_boxOk 4 ⟨1719, 1721, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_209 :
    ltS54_boxOk 4 ⟨1721, 1723, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_210 :
    ltS54_boxOk 4 ⟨1723, 1725, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_211 :
    ltS54_boxOk 4 ⟨1725, 1727, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_212 :
    ltS54_boxOk 4 ⟨1727, 1729, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_213 :
    ltS54_boxOk 4 ⟨1729, 1731, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_214 :
    ltS54_boxOk 4 ⟨1731, 1733, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_215 :
    ltS54_boxOk 4 ⟨1733, 1735, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_216 :
    ltS54_boxOk 4 ⟨1735, 1737, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_217 :
    ltS54_boxOk 4 ⟨1737, 1739, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_218 :
    ltS54_boxOk 4 ⟨1739, 1741, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_219 :
    ltS54_boxOk 4 ⟨1741, 1743, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_220 :
    ltS54_boxOk 4 ⟨1743, 1745, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_221 :
    ltS54_boxOk 4 ⟨1745, 1747, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_222 :
    ltS54_boxOk 4 ⟨1747, 1749, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_223 :
    ltS54_boxOk 4 ⟨1749, 1751, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_224 :
    ltS54_boxOk 4 ⟨1751, 1753, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_225 :
    ltS54_boxOk 4 ⟨1753, 1755, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_226 :
    ltS54_boxOk 4 ⟨1755, 1757, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_227 :
    ltS54_boxOk 4 ⟨1757, 1759, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_228 :
    ltS54_boxOk 4 ⟨1759, 1761, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_229 :
    ltS54_boxOk 4 ⟨1761, 1763, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_230 :
    ltS54_boxOk 4 ⟨1763, 1765, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_231 :
    ltS54_boxOk 4 ⟨1765, 1767, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_232 :
    ltS54_boxOk 4 ⟨1767, 1769, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_233 :
    ltS54_boxOk 4 ⟨1769, 1771, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_234 :
    ltS54_boxOk 4 ⟨1771, 1773, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_235 :
    ltS54_boxOk 4 ⟨1773, 1775, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_236 :
    ltS54_boxOk 4 ⟨1775, 1777, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_237 :
    ltS54_boxOk 4 ⟨1777, 1779, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_238 :
    ltS54_boxOk 4 ⟨1779, 1781, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_239 :
    ltS54_boxOk 4 ⟨1781, 1783, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_240 :
    ltS54_boxOk 4 ⟨1783, 1785, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_241 :
    ltS54_boxOk 4 ⟨1785, 1787, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_242 :
    ltS54_boxOk 4 ⟨1787, 1789, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_243 :
    ltS54_boxOk 4 ⟨1789, 1791, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_244 :
    ltS54_boxOk 4 ⟨1791, 1793, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_245 :
    ltS54_boxOk 4 ⟨1793, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_246 :
    ltS54_boxOk 4 ⟨1795, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_247 :
    ltS54_boxOk 4 ⟨1797, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_248 :
    ltS54_boxOk 4 ⟨1799, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_249 :
    ltS54_boxOk 4 ⟨1801, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_250 :
    ltS54_boxOk 4 ⟨1803, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_251 :
    ltS54_boxOk 4 ⟨1805, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_252 :
    ltS54_boxOk 4 ⟨1807, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_253 :
    ltS54_boxOk 4 ⟨1809, 1811, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_254 :
    ltS54_boxOk 4 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_255 :
    ltS54_boxOk 4 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_256 :
    ltS54_boxOk 4 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_257 :
    ltS54_boxOk 4 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_258 :
    ltS54_boxOk 4 ⟨1819, 1821, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_259 :
    ltS54_boxOk 4 ⟨1821, 1823, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_260 :
    ltS54_boxOk 4 ⟨1823, 1825, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_261 :
    ltS54_boxOk 4 ⟨1825, 1827, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_262 :
    ltS54_boxOk 4 ⟨1827, 1829, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_263 :
    ltS54_boxOk 4 ⟨1829, 1831, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_264 :
    ltS54_boxOk 4 ⟨1831, 1833, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_265 :
    ltS54_boxOk 4 ⟨1833, 1835, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_266 :
    ltS54_boxOk 4 ⟨1835, 1837, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_267 :
    ltS54_boxOk 4 ⟨1837, 1839, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_268 :
    ltS54_boxOk 4 ⟨1839, 1841, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_269 :
    ltS54_boxOk 4 ⟨1841, 1843, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_270 :
    ltS54_boxOk 4 ⟨1843, 1845, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_271 :
    ltS54_boxOk 4 ⟨1845, 1847, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_272 :
    ltS54_boxOk 4 ⟨1847, 1849, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_273 :
    ltS54_boxOk 4 ⟨1849, 1851, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_274 :
    ltS54_boxOk 4 ⟨1851, 1853, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_275 :
    ltS54_boxOk 4 ⟨1853, 1855, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_276 :
    ltS54_boxOk 4 ⟨1855, 1857, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_277 :
    ltS54_boxOk 4 ⟨1857, 1859, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_278 :
    ltS54_boxOk 4 ⟨1859, 1861, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_279 :
    ltS54_boxOk 4 ⟨1861, 1863, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_280 :
    ltS54_boxOk 4 ⟨1863, 1865, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_281 :
    ltS54_boxOk 4 ⟨1865, 1867, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_282 :
    ltS54_boxOk 4 ⟨1867, 1871, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_283 :
    ltS54_boxOk 4 ⟨1871, 1875, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_284 :
    ltS54_boxOk 4 ⟨1875, 1879, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_285 :
    ltS54_boxOk 4 ⟨1879, 1883, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_286 :
    ltS54_boxOk 4 ⟨1883, 1887, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_287 :
    ltS54_boxOk 4 ⟨1887, 1891, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_288 :
    ltS54_boxOk 4 ⟨1891, 1895, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_289 :
    ltS54_boxOk 4 ⟨1895, 1899, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_290 :
    ltS54_boxOk 4 ⟨1899, 1903, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_291 :
    ltS54_boxOk 4 ⟨1903, 1907, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_292 :
    ltS54_boxOk 4 ⟨1907, 1911, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_293 :
    ltS54_boxOk 4 ⟨1911, 1915, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_294 :
    ltS54_boxOk 4 ⟨1915, 1919, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_295 :
    ltS54_boxOk 4 ⟨1919, 1923, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_296 :
    ltS54_boxOk 4 ⟨1923, 1927, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_297 :
    ltS54_boxOk 4 ⟨1927, 1931, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_298 :
    ltS54_boxOk 4 ⟨1931, 1935, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_299 :
    ltS54_boxOk 4 ⟨1935, 1939, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_300 :
    ltS54_boxOk 4 ⟨1939, 1943, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_301 :
    ltS54_boxOk 4 ⟨1943, 1947, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_302 :
    ltS54_boxOk 4 ⟨1947, 1951, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_303 :
    ltS54_boxOk 4 ⟨1951, 1955, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_304 :
    ltS54_boxOk 4 ⟨1955, 1959, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_305 :
    ltS54_boxOk 4 ⟨1959, 1963, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_306 :
    ltS54_boxOk 4 ⟨1963, 1967, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_307 :
    ltS54_boxOk 4 ⟨1967, 1971, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_308 :
    ltS54_boxOk 4 ⟨1971, 1975, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_309 :
    ltS54_boxOk 4 ⟨1975, 1979, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_310 :
    ltS54_boxOk 4 ⟨1979, 1983, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_311 :
    ltS54_boxOk 4 ⟨1983, 1987, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_312 :
    ltS54_boxOk 4 ⟨1987, 1991, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_313 :
    ltS54_boxOk 4 ⟨1991, 1999, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_314 :
    ltS54_boxOk 4 ⟨1999, 2007, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_315 :
    ltS54_boxOk 4 ⟨2007, 2015, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_316 :
    ltS54_boxOk 4 ⟨2015, 2023, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_317 :
    ltS54_boxOk 4 ⟨2023, 2031, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_318 :
    ltS54_boxOk 4 ⟨2031, 2039, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_319 :
    ltS54_boxOk 4 ⟨2039, 2047, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_320 :
    ltS54_boxOk 4 ⟨2047, 2055, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_321 :
    ltS54_boxOk 4 ⟨2055, 2063, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_322 :
    ltS54_boxOk 4 ⟨2063, 2071, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_323 :
    ltS54_boxOk 4 ⟨2071, 2079, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_324 :
    ltS54_boxOk 4 ⟨2079, 2087, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_325 :
    ltS54_boxOk 4 ⟨2087, 2095, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_326 :
    ltS54_boxOk 4 ⟨2095, 2103, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_327 :
    ltS54_boxOk 4 ⟨2103, 2111, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_328 :
    ltS54_boxOk 4 ⟨2111, 2119, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_329 :
    ltS54_boxOk 4 ⟨2119, 2127, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_330 :
    ltS54_boxOk 4 ⟨2127, 2135, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_331 :
    ltS54_boxOk 4 ⟨2135, 2143, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_332 :
    ltS54_boxOk 4 ⟨2143, 2151, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_333 :
    ltS54_boxOk 4 ⟨2151, 2159, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_334 :
    ltS54_boxOk 4 ⟨2159, 2167, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_335 :
    ltS54_boxOk 4 ⟨2167, 2175, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_336 :
    ltS54_boxOk 4 ⟨2175, 2183, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_337 :
    ltS54_boxOk 4 ⟨2183, 2191, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_338 :
    ltS54_boxOk 4 ⟨2191, 2207, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_339 :
    ltS54_boxOk 4 ⟨2207, 2223, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_340 :
    ltS54_boxOk 4 ⟨2223, 2239, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_341 :
    ltS54_boxOk 4 ⟨2239, 2255, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_342 :
    ltS54_boxOk 4 ⟨2255, 2271, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_343 :
    ltS54_boxOk 4 ⟨2271, 2287, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_344 :
    ltS54_boxOk 4 ⟨2287, 2303, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_345 :
    ltS54_boxOk 4 ⟨2303, 2319, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_346 :
    ltS54_boxOk 4 ⟨2319, 2335, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_347 :
    ltS54_boxOk 4 ⟨2335, 2351, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_348 :
    ltS54_boxOk 4 ⟨2351, 2367, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_349 :
    ltS54_boxOk 4 ⟨2367, 2383, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_350 :
    ltS54_boxOk 4 ⟨2383, 2399, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_351 :
    ltS54_boxOk 4 ⟨2399, 2415, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_352 :
    ltS54_boxOk 4 ⟨2415, 2431, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_353 :
    ltS54_boxOk 4 ⟨2431, 2447, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_354 :
    ltS54_boxOk 4 ⟨2447, 2463, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_355 :
    ltS54_boxOk 4 ⟨2463, 2479, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_356 :
    ltS54_boxOk 4 ⟨2479, 2495, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_357 :
    ltS54_boxOk 4 ⟨2495, 2511, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_358 :
    ltS54_boxOk 4 ⟨2511, 2543, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_359 :
    ltS54_boxOk 4 ⟨2543, 2575, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_360 :
    ltS54_boxOk 4 ⟨2575, 2607, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_361 :
    ltS54_boxOk 4 ⟨2607, 2639, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_362 :
    ltS54_boxOk 4 ⟨2639, 2671, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_363 :
    ltS54_boxOk 4 ⟨2671, 2703, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_364 :
    ltS54_boxOk 4 ⟨2703, 2735, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_365 :
    ltS54_boxOk 4 ⟨2735, 2767, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_366 :
    ltS54_boxOk 4 ⟨2767, 2799, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_367 :
    ltS54_boxOk 4 ⟨2799, 2831, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_368 :
    ltS54_boxOk 4 ⟨2831, 2863, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_369 :
    ltS54_boxOk 4 ⟨2863, 2895, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_370 :
    ltS54_boxOk 4 ⟨2895, 2927, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_371 :
    ltS54_boxOk 4 ⟨2927, 2959, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_372 :
    ltS54_boxOk 4 ⟨2959, 2991, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_373 :
    ltS54_boxOk 4 ⟨2991, 3023, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_374 :
    ltS54_boxOk 4 ⟨3023, 3055, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_375 :
    ltS54_boxOk 4 ⟨3055, 3119, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_376 :
    ltS54_boxOk 4 ⟨3119, 3183, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_377 :
    ltS54_boxOk 4 ⟨3183, 3247, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_378 :
    ltS54_boxOk 4 ⟨3247, 3311, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_379 :
    ltS54_boxOk 4 ⟨3311, 3375, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_380 :
    ltS54_boxOk 4 ⟨3375, 3439, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_381 :
    ltS54_boxOk 4 ⟨3439, 3503, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_382 :
    ltS54_boxOk 4 ⟨3503, 3567, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_383 :
    ltS54_boxOk 4 ⟨3567, 3631, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_384 :
    ltS54_boxOk 4 ⟨3631, 3695, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_385 :
    ltS54_boxOk 4 ⟨3695, 3759, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_386 :
    ltS54_boxOk 4 ⟨3759, 3823, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_387 :
    ltS54_boxOk 4 ⟨3823, 3887, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_388 :
    ltS54_boxOk 4 ⟨3887, 3951, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_389 :
    ltS54_boxOk 4 ⟨3951, 4079, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_390 :
    ltS54_boxOk 4 ⟨4079, 4207, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_391 :
    ltS54_boxOk 4 ⟨4207, 4335, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_392 :
    ltS54_boxOk 4 ⟨4335, 4463, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_393 :
    ltS54_boxOk 4 ⟨4463, 4591, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_394 :
    ltS54_boxOk 4 ⟨4591, 4719, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_395 :
    ltS54_boxOk 4 ⟨4719, 4847, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_396 :
    ltS54_boxOk 4 ⟨4847, 4975, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_397 :
    ltS54_boxOk 4 ⟨4975, 5103, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_398 :
    ltS54_boxOk 4 ⟨5103, 5231, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_399 :
    ltS54_boxOk 4 ⟨5231, 5359, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_400 :
    ltS54_boxOk 4 ⟨5359, 5487, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_401 :
    ltS54_boxOk 4 ⟨5487, 5615, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_402 :
    ltS54_boxOk 4 ⟨5615, 5871, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_403 :
    ltS54_boxOk 4 ⟨5871, 6127, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_404 :
    ltS54_boxOk 4 ⟨6127, 6383, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_405 :
    ltS54_boxOk 4 ⟨6383, 6639, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_406 :
    ltS54_boxOk 4 ⟨6639, 6895, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_407 :
    ltS54_boxOk 4 ⟨6895, 7151, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_408 :
    ltS54_boxOk 4 ⟨7151, 7407, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_409 :
    ltS54_boxOk 4 ⟨7407, 7663, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_410 :
    ltS54_boxOk 4 ⟨7663, 7919, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_411 :
    ltS54_boxOk 4 ⟨7919, 8175, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_412 :
    ltS54_boxOk 4 ⟨8175, 8431, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_413 :
    ltS54_boxOk 4 ⟨8431, 8943, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_414 :
    ltS54_boxOk 4 ⟨8943, 9455, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_415 :
    ltS54_boxOk 4 ⟨9455, 9967, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_416 :
    ltS54_boxOk 4 ⟨9967, 10479, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_417 :
    ltS54_boxOk 4 ⟨10479, 10991, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_418 :
    ltS54_boxOk 4 ⟨10991, 11503, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_419 :
    ltS54_boxOk 4 ⟨11503, 12015, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_420 :
    ltS54_boxOk 4 ⟨12015, 12527, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_421 :
    ltS54_boxOk 4 ⟨12527, 13039, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_422 :
    ltS54_boxOk 4 ⟨13039, 13551, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_423 :
    ltS54_boxOk 4 ⟨13551, 14063, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_424 :
    ltS54_boxOk 4 ⟨14063, 15087, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_425 :
    ltS54_boxOk 4 ⟨15087, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1340 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      5 1 (ltS54_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_59 <|
  hr
private theorem ltS54_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1459 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1340 256 (ltS54_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_119 <|
  hr
private theorem ltS54_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1627 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1459 256 (ltS54_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_179 <|
  hr
private theorem ltS54_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1783 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1627 256 (ltS54_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_239 <|
  hr
private theorem ltS54_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1939 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1783 256 (ltS54_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_299 <|
  hr
private theorem ltS54_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      2575 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      1939 256 (ltS54_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_359 <|
  hr
private theorem ltS54_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      12015 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      2575 256 (ltS54_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_419 <|
  hr
private theorem ltS54_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      12015 256 ltS54_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp4_425 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS54_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      4 60 1
      5 1 ltS54_sp4_boxes = true :=
  ltS54_sp4_ok_s0 <|
  ltS54_sp4_ok_s1 <|
  ltS54_sp4_ok_s2 <|
  ltS54_sp4_ok_s3 <|
  ltS54_sp4_ok_s4 <|
  ltS54_sp4_ok_s5 <|
  ltS54_sp4_ok_s6 <|
  ltS54_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
