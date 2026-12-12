/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS53Core

/-!
# Single Spin Chunk 1 for `[0.5135, 0.5140] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS53` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS53_sp4_0 :
    ltS53_boxOk 4 ⟨1280, 1281, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_1 :
    ltS53_boxOk 4 ⟨1281, 1282, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_2 :
    ltS53_boxOk 4 ⟨1282, 1283, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_3 :
    ltS53_boxOk 4 ⟨1283, 1284, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_4 :
    ltS53_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_5 :
    ltS53_boxOk 4 ⟨1285, 1286, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_6 :
    ltS53_boxOk 4 ⟨1286, 1287, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_7 :
    ltS53_boxOk 4 ⟨1287, 1288, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_8 :
    ltS53_boxOk 4 ⟨1288, 1289, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_9 :
    ltS53_boxOk 4 ⟨1289, 1290, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_10 :
    ltS53_boxOk 4 ⟨1290, 1291, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_11 :
    ltS53_boxOk 4 ⟨1291, 1292, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_12 :
    ltS53_boxOk 4 ⟨1292, 1293, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_13 :
    ltS53_boxOk 4 ⟨1293, 1294, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_14 :
    ltS53_boxOk 4 ⟨1294, 1295, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_15 :
    ltS53_boxOk 4 ⟨1295, 1296, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_16 :
    ltS53_boxOk 4 ⟨1296, 1297, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_17 :
    ltS53_boxOk 4 ⟨1297, 1298, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_18 :
    ltS53_boxOk 4 ⟨1298, 1299, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_19 :
    ltS53_boxOk 4 ⟨1299, 1300, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_20 :
    ltS53_boxOk 4 ⟨1300, 1301, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_21 :
    ltS53_boxOk 4 ⟨1301, 1302, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_22 :
    ltS53_boxOk 4 ⟨1302, 1303, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_23 :
    ltS53_boxOk 4 ⟨1303, 1304, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_24 :
    ltS53_boxOk 4 ⟨1304, 1305, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_25 :
    ltS53_boxOk 4 ⟨1305, 1306, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_26 :
    ltS53_boxOk 4 ⟨1306, 1307, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_27 :
    ltS53_boxOk 4 ⟨1307, 1308, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_28 :
    ltS53_boxOk 4 ⟨1308, 1309, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_29 :
    ltS53_boxOk 4 ⟨1309, 1310, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_30 :
    ltS53_boxOk 4 ⟨1310, 1311, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_31 :
    ltS53_boxOk 4 ⟨1311, 1312, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_32 :
    ltS53_boxOk 4 ⟨1312, 1313, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_33 :
    ltS53_boxOk 4 ⟨1313, 1314, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_34 :
    ltS53_boxOk 4 ⟨1314, 1315, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_35 :
    ltS53_boxOk 4 ⟨1315, 1316, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_36 :
    ltS53_boxOk 4 ⟨1316, 1317, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_37 :
    ltS53_boxOk 4 ⟨1317, 1318, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_38 :
    ltS53_boxOk 4 ⟨1318, 1319, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_39 :
    ltS53_boxOk 4 ⟨1319, 1320, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_40 :
    ltS53_boxOk 4 ⟨1320, 1321, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_41 :
    ltS53_boxOk 4 ⟨1321, 1322, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_42 :
    ltS53_boxOk 4 ⟨1322, 1323, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_43 :
    ltS53_boxOk 4 ⟨1323, 1324, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_44 :
    ltS53_boxOk 4 ⟨1324, 1325, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_45 :
    ltS53_boxOk 4 ⟨1325, 1326, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_46 :
    ltS53_boxOk 4 ⟨1326, 1327, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_47 :
    ltS53_boxOk 4 ⟨1327, 1328, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_48 :
    ltS53_boxOk 4 ⟨1328, 1329, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_49 :
    ltS53_boxOk 4 ⟨1329, 1330, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_50 :
    ltS53_boxOk 4 ⟨1330, 1331, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_51 :
    ltS53_boxOk 4 ⟨1331, 1332, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_52 :
    ltS53_boxOk 4 ⟨1332, 1333, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_53 :
    ltS53_boxOk 4 ⟨1333, 1334, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_54 :
    ltS53_boxOk 4 ⟨1334, 1335, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_55 :
    ltS53_boxOk 4 ⟨1335, 1336, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_56 :
    ltS53_boxOk 4 ⟨1336, 1337, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_57 :
    ltS53_boxOk 4 ⟨1337, 1338, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_58 :
    ltS53_boxOk 4 ⟨1338, 1339, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_59 :
    ltS53_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_60 :
    ltS53_boxOk 4 ⟨1340, 1341, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_61 :
    ltS53_boxOk 4 ⟨1341, 1343, 256, 28, 12, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_62 :
    ltS53_boxOk 4 ⟨1343, 1345, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_63 :
    ltS53_boxOk 4 ⟨1345, 1347, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_64 :
    ltS53_boxOk 4 ⟨1347, 1349, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_65 :
    ltS53_boxOk 4 ⟨1349, 1351, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_66 :
    ltS53_boxOk 4 ⟨1351, 1353, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_67 :
    ltS53_boxOk 4 ⟨1353, 1355, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_68 :
    ltS53_boxOk 4 ⟨1355, 1357, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_69 :
    ltS53_boxOk 4 ⟨1357, 1359, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_70 :
    ltS53_boxOk 4 ⟨1359, 1361, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_71 :
    ltS53_boxOk 4 ⟨1361, 1363, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_72 :
    ltS53_boxOk 4 ⟨1363, 1365, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_73 :
    ltS53_boxOk 4 ⟨1365, 1367, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_74 :
    ltS53_boxOk 4 ⟨1367, 1369, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_75 :
    ltS53_boxOk 4 ⟨1369, 1371, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_76 :
    ltS53_boxOk 4 ⟨1371, 1373, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_77 :
    ltS53_boxOk 4 ⟨1373, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_78 :
    ltS53_boxOk 4 ⟨1375, 1377, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_79 :
    ltS53_boxOk 4 ⟨1377, 1379, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_80 :
    ltS53_boxOk 4 ⟨1379, 1381, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_81 :
    ltS53_boxOk 4 ⟨1381, 1383, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_82 :
    ltS53_boxOk 4 ⟨1383, 1385, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_83 :
    ltS53_boxOk 4 ⟨1385, 1387, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_84 :
    ltS53_boxOk 4 ⟨1387, 1389, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_85 :
    ltS53_boxOk 4 ⟨1389, 1391, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_86 :
    ltS53_boxOk 4 ⟨1391, 1393, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_87 :
    ltS53_boxOk 4 ⟨1393, 1395, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_88 :
    ltS53_boxOk 4 ⟨1395, 1397, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_89 :
    ltS53_boxOk 4 ⟨1397, 1399, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_90 :
    ltS53_boxOk 4 ⟨1399, 1401, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_91 :
    ltS53_boxOk 4 ⟨1401, 1403, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_92 :
    ltS53_boxOk 4 ⟨1403, 1405, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_93 :
    ltS53_boxOk 4 ⟨1405, 1407, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_94 :
    ltS53_boxOk 4 ⟨1407, 1409, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_95 :
    ltS53_boxOk 4 ⟨1409, 1411, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_96 :
    ltS53_boxOk 4 ⟨1411, 1413, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_97 :
    ltS53_boxOk 4 ⟨1413, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_98 :
    ltS53_boxOk 4 ⟨1415, 1417, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_99 :
    ltS53_boxOk 4 ⟨1417, 1419, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_100 :
    ltS53_boxOk 4 ⟨1419, 1421, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_101 :
    ltS53_boxOk 4 ⟨1421, 1423, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_102 :
    ltS53_boxOk 4 ⟨1423, 1425, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_103 :
    ltS53_boxOk 4 ⟨1425, 1427, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_104 :
    ltS53_boxOk 4 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_105 :
    ltS53_boxOk 4 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_106 :
    ltS53_boxOk 4 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_107 :
    ltS53_boxOk 4 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_108 :
    ltS53_boxOk 4 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_109 :
    ltS53_boxOk 4 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_110 :
    ltS53_boxOk 4 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_111 :
    ltS53_boxOk 4 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_112 :
    ltS53_boxOk 4 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_113 :
    ltS53_boxOk 4 ⟨1445, 1447, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_114 :
    ltS53_boxOk 4 ⟨1447, 1449, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_115 :
    ltS53_boxOk 4 ⟨1449, 1451, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_116 :
    ltS53_boxOk 4 ⟨1451, 1453, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_117 :
    ltS53_boxOk 4 ⟨1453, 1455, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_118 :
    ltS53_boxOk 4 ⟨1455, 1457, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_119 :
    ltS53_boxOk 4 ⟨1457, 1459, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_120 :
    ltS53_boxOk 4 ⟨1459, 1461, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_121 :
    ltS53_boxOk 4 ⟨1461, 1463, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_122 :
    ltS53_boxOk 4 ⟨1463, 1465, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_123 :
    ltS53_boxOk 4 ⟨1465, 1467, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_124 :
    ltS53_boxOk 4 ⟨1467, 1469, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_125 :
    ltS53_boxOk 4 ⟨1469, 1471, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_126 :
    ltS53_boxOk 4 ⟨1471, 1473, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_127 :
    ltS53_boxOk 4 ⟨1473, 1475, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_128 :
    ltS53_boxOk 4 ⟨1475, 1477, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_129 :
    ltS53_boxOk 4 ⟨1477, 1479, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_130 :
    ltS53_boxOk 4 ⟨1479, 1481, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_131 :
    ltS53_boxOk 4 ⟨1481, 1483, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_132 :
    ltS53_boxOk 4 ⟨1483, 1485, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_133 :
    ltS53_boxOk 4 ⟨1485, 1487, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_134 :
    ltS53_boxOk 4 ⟨1487, 1489, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_135 :
    ltS53_boxOk 4 ⟨1489, 1491, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_136 :
    ltS53_boxOk 4 ⟨1491, 1493, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_137 :
    ltS53_boxOk 4 ⟨1493, 1495, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_138 :
    ltS53_boxOk 4 ⟨1495, 1497, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_139 :
    ltS53_boxOk 4 ⟨1497, 1499, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_140 :
    ltS53_boxOk 4 ⟨1499, 1501, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_141 :
    ltS53_boxOk 4 ⟨1501, 1503, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_142 :
    ltS53_boxOk 4 ⟨1503, 1505, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_143 :
    ltS53_boxOk 4 ⟨1505, 1507, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_144 :
    ltS53_boxOk 4 ⟨1507, 1509, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_145 :
    ltS53_boxOk 4 ⟨1509, 1513, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_146 :
    ltS53_boxOk 4 ⟨1513, 1517, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_147 :
    ltS53_boxOk 4 ⟨1517, 1521, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_148 :
    ltS53_boxOk 4 ⟨1521, 1525, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_149 :
    ltS53_boxOk 4 ⟨1525, 1529, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_150 :
    ltS53_boxOk 4 ⟨1529, 1533, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_151 :
    ltS53_boxOk 4 ⟨1533, 1537, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_152 :
    ltS53_boxOk 4 ⟨1537, 1541, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_153 :
    ltS53_boxOk 4 ⟨1541, 1545, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_154 :
    ltS53_boxOk 4 ⟨1545, 1549, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_155 :
    ltS53_boxOk 4 ⟨1549, 1553, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_156 :
    ltS53_boxOk 4 ⟨1553, 1557, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_157 :
    ltS53_boxOk 4 ⟨1557, 1561, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_158 :
    ltS53_boxOk 4 ⟨1561, 1565, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_159 :
    ltS53_boxOk 4 ⟨1565, 1569, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_160 :
    ltS53_boxOk 4 ⟨1569, 1573, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_161 :
    ltS53_boxOk 4 ⟨1573, 1577, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_162 :
    ltS53_boxOk 4 ⟨1577, 1581, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_163 :
    ltS53_boxOk 4 ⟨1581, 1585, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_164 :
    ltS53_boxOk 4 ⟨1585, 1589, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_165 :
    ltS53_boxOk 4 ⟨1589, 1593, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_166 :
    ltS53_boxOk 4 ⟨1593, 1597, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_167 :
    ltS53_boxOk 4 ⟨1597, 1601, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_168 :
    ltS53_boxOk 4 ⟨1601, 1605, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_169 :
    ltS53_boxOk 4 ⟨1605, 1609, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_170 :
    ltS53_boxOk 4 ⟨1609, 1613, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_171 :
    ltS53_boxOk 4 ⟨1613, 1617, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_172 :
    ltS53_boxOk 4 ⟨1617, 1621, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_173 :
    ltS53_boxOk 4 ⟨1621, 1625, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_174 :
    ltS53_boxOk 4 ⟨1625, 1629, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_175 :
    ltS53_boxOk 4 ⟨1629, 1633, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_176 :
    ltS53_boxOk 4 ⟨1633, 1637, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_177 :
    ltS53_boxOk 4 ⟨1637, 1641, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_178 :
    ltS53_boxOk 4 ⟨1641, 1645, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_179 :
    ltS53_boxOk 4 ⟨1645, 1649, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_180 :
    ltS53_boxOk 4 ⟨1649, 1653, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_181 :
    ltS53_boxOk 4 ⟨1653, 1657, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_182 :
    ltS53_boxOk 4 ⟨1657, 1661, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_183 :
    ltS53_boxOk 4 ⟨1661, 1665, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_184 :
    ltS53_boxOk 4 ⟨1665, 1669, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_185 :
    ltS53_boxOk 4 ⟨1669, 1673, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_186 :
    ltS53_boxOk 4 ⟨1673, 1677, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_187 :
    ltS53_boxOk 4 ⟨1677, 1681, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_188 :
    ltS53_boxOk 4 ⟨1681, 1685, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_189 :
    ltS53_boxOk 4 ⟨1685, 1689, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_190 :
    ltS53_boxOk 4 ⟨1689, 1693, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_191 :
    ltS53_boxOk 4 ⟨1693, 1697, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_192 :
    ltS53_boxOk 4 ⟨1697, 1701, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_193 :
    ltS53_boxOk 4 ⟨1701, 1705, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_194 :
    ltS53_boxOk 4 ⟨1705, 1709, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_195 :
    ltS53_boxOk 4 ⟨1709, 1713, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_196 :
    ltS53_boxOk 4 ⟨1713, 1717, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_197 :
    ltS53_boxOk 4 ⟨1717, 1721, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_198 :
    ltS53_boxOk 4 ⟨1721, 1725, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_199 :
    ltS53_boxOk 4 ⟨1725, 1729, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_200 :
    ltS53_boxOk 4 ⟨1729, 1733, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_201 :
    ltS53_boxOk 4 ⟨1733, 1737, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_202 :
    ltS53_boxOk 4 ⟨1737, 1741, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_203 :
    ltS53_boxOk 4 ⟨1741, 1745, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_204 :
    ltS53_boxOk 4 ⟨1745, 1749, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_205 :
    ltS53_boxOk 4 ⟨1749, 1753, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_206 :
    ltS53_boxOk 4 ⟨1753, 1757, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_207 :
    ltS53_boxOk 4 ⟨1757, 1761, 256, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_208 :
    ltS53_boxOk 4 ⟨1761, 1763, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_209 :
    ltS53_boxOk 4 ⟨1763, 1765, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_210 :
    ltS53_boxOk 4 ⟨1765, 1767, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_211 :
    ltS53_boxOk 4 ⟨1767, 1769, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_212 :
    ltS53_boxOk 4 ⟨1769, 1771, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_213 :
    ltS53_boxOk 4 ⟨1771, 1773, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_214 :
    ltS53_boxOk 4 ⟨1773, 1775, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_215 :
    ltS53_boxOk 4 ⟨1775, 1777, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_216 :
    ltS53_boxOk 4 ⟨1777, 1779, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_217 :
    ltS53_boxOk 4 ⟨1779, 1781, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_218 :
    ltS53_boxOk 4 ⟨1781, 1783, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_219 :
    ltS53_boxOk 4 ⟨1783, 1785, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_220 :
    ltS53_boxOk 4 ⟨1785, 1787, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_221 :
    ltS53_boxOk 4 ⟨1787, 1789, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_222 :
    ltS53_boxOk 4 ⟨1789, 1791, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_223 :
    ltS53_boxOk 4 ⟨1791, 1793, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_224 :
    ltS53_boxOk 4 ⟨1793, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_225 :
    ltS53_boxOk 4 ⟨1795, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_226 :
    ltS53_boxOk 4 ⟨1797, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_227 :
    ltS53_boxOk 4 ⟨1799, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_228 :
    ltS53_boxOk 4 ⟨1801, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_229 :
    ltS53_boxOk 4 ⟨1803, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_230 :
    ltS53_boxOk 4 ⟨1805, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_231 :
    ltS53_boxOk 4 ⟨1807, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_232 :
    ltS53_boxOk 4 ⟨1809, 1811, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_233 :
    ltS53_boxOk 4 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_234 :
    ltS53_boxOk 4 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_235 :
    ltS53_boxOk 4 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_236 :
    ltS53_boxOk 4 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_237 :
    ltS53_boxOk 4 ⟨1819, 1821, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_238 :
    ltS53_boxOk 4 ⟨1821, 1823, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_239 :
    ltS53_boxOk 4 ⟨1823, 1825, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_240 :
    ltS53_boxOk 4 ⟨1825, 1827, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_241 :
    ltS53_boxOk 4 ⟨1827, 1829, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_242 :
    ltS53_boxOk 4 ⟨1829, 1833, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_243 :
    ltS53_boxOk 4 ⟨1833, 1837, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_244 :
    ltS53_boxOk 4 ⟨1837, 1841, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_245 :
    ltS53_boxOk 4 ⟨1841, 1845, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_246 :
    ltS53_boxOk 4 ⟨1845, 1849, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_247 :
    ltS53_boxOk 4 ⟨1849, 1853, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_248 :
    ltS53_boxOk 4 ⟨1853, 1857, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_249 :
    ltS53_boxOk 4 ⟨1857, 1861, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_250 :
    ltS53_boxOk 4 ⟨1861, 1865, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_251 :
    ltS53_boxOk 4 ⟨1865, 1869, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_252 :
    ltS53_boxOk 4 ⟨1869, 1873, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_253 :
    ltS53_boxOk 4 ⟨1873, 1877, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_254 :
    ltS53_boxOk 4 ⟨1877, 1881, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_255 :
    ltS53_boxOk 4 ⟨1881, 1885, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_256 :
    ltS53_boxOk 4 ⟨1885, 1889, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_257 :
    ltS53_boxOk 4 ⟨1889, 1893, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_258 :
    ltS53_boxOk 4 ⟨1893, 1897, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_259 :
    ltS53_boxOk 4 ⟨1897, 1901, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_260 :
    ltS53_boxOk 4 ⟨1901, 1905, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_261 :
    ltS53_boxOk 4 ⟨1905, 1909, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_262 :
    ltS53_boxOk 4 ⟨1909, 1913, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_263 :
    ltS53_boxOk 4 ⟨1913, 1917, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_264 :
    ltS53_boxOk 4 ⟨1917, 1921, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_265 :
    ltS53_boxOk 4 ⟨1921, 1925, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_266 :
    ltS53_boxOk 4 ⟨1925, 1929, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_267 :
    ltS53_boxOk 4 ⟨1929, 1933, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_268 :
    ltS53_boxOk 4 ⟨1933, 1937, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_269 :
    ltS53_boxOk 4 ⟨1937, 1941, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_270 :
    ltS53_boxOk 4 ⟨1941, 1945, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_271 :
    ltS53_boxOk 4 ⟨1945, 1949, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_272 :
    ltS53_boxOk 4 ⟨1949, 1953, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_273 :
    ltS53_boxOk 4 ⟨1953, 1957, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_274 :
    ltS53_boxOk 4 ⟨1957, 1961, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_275 :
    ltS53_boxOk 4 ⟨1961, 1965, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_276 :
    ltS53_boxOk 4 ⟨1965, 1969, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_277 :
    ltS53_boxOk 4 ⟨1969, 1973, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_278 :
    ltS53_boxOk 4 ⟨1973, 1977, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_279 :
    ltS53_boxOk 4 ⟨1977, 1981, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_280 :
    ltS53_boxOk 4 ⟨1981, 1985, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_281 :
    ltS53_boxOk 4 ⟨1985, 1993, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_282 :
    ltS53_boxOk 4 ⟨1993, 2001, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_283 :
    ltS53_boxOk 4 ⟨2001, 2009, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_284 :
    ltS53_boxOk 4 ⟨2009, 2017, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_285 :
    ltS53_boxOk 4 ⟨2017, 2025, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_286 :
    ltS53_boxOk 4 ⟨2025, 2033, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_287 :
    ltS53_boxOk 4 ⟨2033, 2041, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_288 :
    ltS53_boxOk 4 ⟨2041, 2049, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_289 :
    ltS53_boxOk 4 ⟨2049, 2057, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_290 :
    ltS53_boxOk 4 ⟨2057, 2065, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_291 :
    ltS53_boxOk 4 ⟨2065, 2073, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_292 :
    ltS53_boxOk 4 ⟨2073, 2081, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_293 :
    ltS53_boxOk 4 ⟨2081, 2089, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_294 :
    ltS53_boxOk 4 ⟨2089, 2097, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_295 :
    ltS53_boxOk 4 ⟨2097, 2105, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_296 :
    ltS53_boxOk 4 ⟨2105, 2113, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_297 :
    ltS53_boxOk 4 ⟨2113, 2121, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_298 :
    ltS53_boxOk 4 ⟨2121, 2129, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_299 :
    ltS53_boxOk 4 ⟨2129, 2137, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_300 :
    ltS53_boxOk 4 ⟨2137, 2145, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_301 :
    ltS53_boxOk 4 ⟨2145, 2153, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_302 :
    ltS53_boxOk 4 ⟨2153, 2161, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_303 :
    ltS53_boxOk 4 ⟨2161, 2169, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_304 :
    ltS53_boxOk 4 ⟨2169, 2177, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_305 :
    ltS53_boxOk 4 ⟨2177, 2185, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_306 :
    ltS53_boxOk 4 ⟨2185, 2201, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_307 :
    ltS53_boxOk 4 ⟨2201, 2217, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_308 :
    ltS53_boxOk 4 ⟨2217, 2233, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_309 :
    ltS53_boxOk 4 ⟨2233, 2249, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_310 :
    ltS53_boxOk 4 ⟨2249, 2265, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_311 :
    ltS53_boxOk 4 ⟨2265, 2281, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_312 :
    ltS53_boxOk 4 ⟨2281, 2297, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_313 :
    ltS53_boxOk 4 ⟨2297, 2313, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_314 :
    ltS53_boxOk 4 ⟨2313, 2329, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_315 :
    ltS53_boxOk 4 ⟨2329, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_316 :
    ltS53_boxOk 4 ⟨2345, 2361, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_317 :
    ltS53_boxOk 4 ⟨2361, 2377, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_318 :
    ltS53_boxOk 4 ⟨2377, 2393, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_319 :
    ltS53_boxOk 4 ⟨2393, 2409, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_320 :
    ltS53_boxOk 4 ⟨2409, 2425, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_321 :
    ltS53_boxOk 4 ⟨2425, 2441, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_322 :
    ltS53_boxOk 4 ⟨2441, 2457, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_323 :
    ltS53_boxOk 4 ⟨2457, 2473, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_324 :
    ltS53_boxOk 4 ⟨2473, 2489, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_325 :
    ltS53_boxOk 4 ⟨2489, 2505, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_326 :
    ltS53_boxOk 4 ⟨2505, 2537, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_327 :
    ltS53_boxOk 4 ⟨2537, 2569, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_328 :
    ltS53_boxOk 4 ⟨2569, 2601, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_329 :
    ltS53_boxOk 4 ⟨2601, 2633, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_330 :
    ltS53_boxOk 4 ⟨2633, 2665, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_331 :
    ltS53_boxOk 4 ⟨2665, 2697, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_332 :
    ltS53_boxOk 4 ⟨2697, 2729, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_333 :
    ltS53_boxOk 4 ⟨2729, 2761, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_334 :
    ltS53_boxOk 4 ⟨2761, 2793, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_335 :
    ltS53_boxOk 4 ⟨2793, 2825, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_336 :
    ltS53_boxOk 4 ⟨2825, 2857, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_337 :
    ltS53_boxOk 4 ⟨2857, 2889, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_338 :
    ltS53_boxOk 4 ⟨2889, 2921, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_339 :
    ltS53_boxOk 4 ⟨2921, 2953, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_340 :
    ltS53_boxOk 4 ⟨2953, 2985, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_341 :
    ltS53_boxOk 4 ⟨2985, 3017, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_342 :
    ltS53_boxOk 4 ⟨3017, 3049, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_343 :
    ltS53_boxOk 4 ⟨3049, 3113, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_344 :
    ltS53_boxOk 4 ⟨3113, 3177, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_345 :
    ltS53_boxOk 4 ⟨3177, 3241, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_346 :
    ltS53_boxOk 4 ⟨3241, 3305, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_347 :
    ltS53_boxOk 4 ⟨3305, 3369, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_348 :
    ltS53_boxOk 4 ⟨3369, 3433, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_349 :
    ltS53_boxOk 4 ⟨3433, 3497, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_350 :
    ltS53_boxOk 4 ⟨3497, 3561, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_351 :
    ltS53_boxOk 4 ⟨3561, 3625, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_352 :
    ltS53_boxOk 4 ⟨3625, 3689, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_353 :
    ltS53_boxOk 4 ⟨3689, 3753, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_354 :
    ltS53_boxOk 4 ⟨3753, 3817, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_355 :
    ltS53_boxOk 4 ⟨3817, 3881, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_356 :
    ltS53_boxOk 4 ⟨3881, 3945, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_357 :
    ltS53_boxOk 4 ⟨3945, 4073, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_358 :
    ltS53_boxOk 4 ⟨4073, 4201, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_359 :
    ltS53_boxOk 4 ⟨4201, 4329, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_360 :
    ltS53_boxOk 4 ⟨4329, 4457, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_361 :
    ltS53_boxOk 4 ⟨4457, 4585, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_362 :
    ltS53_boxOk 4 ⟨4585, 4713, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_363 :
    ltS53_boxOk 4 ⟨4713, 4841, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_364 :
    ltS53_boxOk 4 ⟨4841, 4969, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_365 :
    ltS53_boxOk 4 ⟨4969, 5097, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_366 :
    ltS53_boxOk 4 ⟨5097, 5225, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_367 :
    ltS53_boxOk 4 ⟨5225, 5353, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_368 :
    ltS53_boxOk 4 ⟨5353, 5481, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_369 :
    ltS53_boxOk 4 ⟨5481, 5609, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_370 :
    ltS53_boxOk 4 ⟨5609, 5865, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_371 :
    ltS53_boxOk 4 ⟨5865, 6121, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_372 :
    ltS53_boxOk 4 ⟨6121, 6377, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_373 :
    ltS53_boxOk 4 ⟨6377, 6633, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_374 :
    ltS53_boxOk 4 ⟨6633, 6889, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_375 :
    ltS53_boxOk 4 ⟨6889, 7145, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_376 :
    ltS53_boxOk 4 ⟨7145, 7401, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_377 :
    ltS53_boxOk 4 ⟨7401, 7657, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_378 :
    ltS53_boxOk 4 ⟨7657, 7913, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_379 :
    ltS53_boxOk 4 ⟨7913, 8169, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_380 :
    ltS53_boxOk 4 ⟨8169, 8425, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_381 :
    ltS53_boxOk 4 ⟨8425, 8937, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_382 :
    ltS53_boxOk 4 ⟨8937, 9449, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_383 :
    ltS53_boxOk 4 ⟨9449, 9961, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_384 :
    ltS53_boxOk 4 ⟨9961, 10473, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_385 :
    ltS53_boxOk 4 ⟨10473, 10985, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_386 :
    ltS53_boxOk 4 ⟨10985, 11497, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_387 :
    ltS53_boxOk 4 ⟨11497, 12009, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_388 :
    ltS53_boxOk 4 ⟨12009, 12521, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_389 :
    ltS53_boxOk 4 ⟨12521, 13033, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_390 :
    ltS53_boxOk 4 ⟨13033, 13545, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_391 :
    ltS53_boxOk 4 ⟨13545, 14057, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_392 :
    ltS53_boxOk 4 ⟨14057, 15081, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_393 :
    ltS53_boxOk 4 ⟨15081, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1340 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      5 1 (ltS53_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_59 <|
  hr
private theorem ltS53_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1459 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1340 256 (ltS53_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_119 <|
  hr
private theorem ltS53_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1649 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1459 256 (ltS53_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_179 <|
  hr
private theorem ltS53_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1825 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1649 256 (ltS53_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_239 <|
  hr
private theorem ltS53_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      2137 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      1825 256 (ltS53_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_299 <|
  hr
private theorem ltS53_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      4329 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      2137 256 (ltS53_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_359 <|
  hr
private theorem ltS53_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      4329 256 ltS53_sp4_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp4_393 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS53_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      4 60 1
      5 1 ltS53_sp4_boxes = true :=
  ltS53_sp4_ok_s0 <|
  ltS53_sp4_ok_s1 <|
  ltS53_sp4_ok_s2 <|
  ltS53_sp4_ok_s3 <|
  ltS53_sp4_ok_s4 <|
  ltS53_sp4_ok_s5 <|
  ltS53_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
