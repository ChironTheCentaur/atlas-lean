/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS63Core

/-!
# Single Spin Chunk 1 for `[0.51590, 0.51620] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS63` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS63_sp4_0 :
    ltS63_boxOk 4 ⟨1280, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_1 :
    ltS63_boxOk 4 ⟨1281, 1282, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_2 :
    ltS63_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_3 :
    ltS63_boxOk 4 ⟨1283, 1284, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_4 :
    ltS63_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_5 :
    ltS63_boxOk 4 ⟨1285, 1286, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_6 :
    ltS63_boxOk 4 ⟨1286, 1287, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_7 :
    ltS63_boxOk 4 ⟨1287, 1288, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_8 :
    ltS63_boxOk 4 ⟨644, 645, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_9 :
    ltS63_boxOk 4 ⟨645, 646, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_10 :
    ltS63_boxOk 4 ⟨646, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_11 :
    ltS63_boxOk 4 ⟨647, 648, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_12 :
    ltS63_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_13 :
    ltS63_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_14 :
    ltS63_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_15 :
    ltS63_boxOk 4 ⟨651, 652, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_16 :
    ltS63_boxOk 4 ⟨652, 653, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_17 :
    ltS63_boxOk 4 ⟨653, 654, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_18 :
    ltS63_boxOk 4 ⟨654, 655, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_19 :
    ltS63_boxOk 4 ⟨655, 656, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_20 :
    ltS63_boxOk 4 ⟨656, 657, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_21 :
    ltS63_boxOk 4 ⟨657, 658, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_22 :
    ltS63_boxOk 4 ⟨658, 659, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_23 :
    ltS63_boxOk 4 ⟨659, 660, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_24 :
    ltS63_boxOk 4 ⟨660, 661, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_25 :
    ltS63_boxOk 4 ⟨661, 662, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_26 :
    ltS63_boxOk 4 ⟨662, 663, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_27 :
    ltS63_boxOk 4 ⟨663, 664, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_28 :
    ltS63_boxOk 4 ⟨1328, 1329, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_29 :
    ltS63_boxOk 4 ⟨1329, 1330, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_30 :
    ltS63_boxOk 4 ⟨1330, 1331, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_31 :
    ltS63_boxOk 4 ⟨1331, 1332, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_32 :
    ltS63_boxOk 4 ⟨1332, 1333, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_33 :
    ltS63_boxOk 4 ⟨1333, 1334, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_34 :
    ltS63_boxOk 4 ⟨1334, 1335, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_35 :
    ltS63_boxOk 4 ⟨1335, 1336, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_36 :
    ltS63_boxOk 4 ⟨1336, 1337, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_37 :
    ltS63_boxOk 4 ⟨1337, 1338, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_38 :
    ltS63_boxOk 4 ⟨1338, 1339, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_39 :
    ltS63_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_40 :
    ltS63_boxOk 4 ⟨1340, 1341, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_41 :
    ltS63_boxOk 4 ⟨1341, 1342, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_42 :
    ltS63_boxOk 4 ⟨1342, 1343, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_43 :
    ltS63_boxOk 4 ⟨1343, 1344, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_44 :
    ltS63_boxOk 4 ⟨1344, 1345, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_45 :
    ltS63_boxOk 4 ⟨1345, 1346, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_46 :
    ltS63_boxOk 4 ⟨1346, 1347, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_47 :
    ltS63_boxOk 4 ⟨1347, 1348, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_48 :
    ltS63_boxOk 4 ⟨1348, 1349, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_49 :
    ltS63_boxOk 4 ⟨1349, 1350, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_50 :
    ltS63_boxOk 4 ⟨1350, 1351, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_51 :
    ltS63_boxOk 4 ⟨1351, 1352, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_52 :
    ltS63_boxOk 4 ⟨1352, 1353, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_53 :
    ltS63_boxOk 4 ⟨1353, 1354, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_54 :
    ltS63_boxOk 4 ⟨1354, 1355, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_55 :
    ltS63_boxOk 4 ⟨1355, 1356, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_56 :
    ltS63_boxOk 4 ⟨1356, 1357, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_57 :
    ltS63_boxOk 4 ⟨1357, 1358, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_58 :
    ltS63_boxOk 4 ⟨1358, 1359, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_59 :
    ltS63_boxOk 4 ⟨1359, 1360, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_60 :
    ltS63_boxOk 4 ⟨1360, 1361, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_61 :
    ltS63_boxOk 4 ⟨1361, 1362, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_62 :
    ltS63_boxOk 4 ⟨1362, 1363, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_63 :
    ltS63_boxOk 4 ⟨1363, 1364, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_64 :
    ltS63_boxOk 4 ⟨1364, 1365, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_65 :
    ltS63_boxOk 4 ⟨1365, 1366, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_66 :
    ltS63_boxOk 4 ⟨1366, 1367, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_67 :
    ltS63_boxOk 4 ⟨1367, 1368, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_68 :
    ltS63_boxOk 4 ⟨1368, 1369, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_69 :
    ltS63_boxOk 4 ⟨1369, 1370, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_70 :
    ltS63_boxOk 4 ⟨1370, 1371, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_71 :
    ltS63_boxOk 4 ⟨1371, 1372, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_72 :
    ltS63_boxOk 4 ⟨1372, 1373, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_73 :
    ltS63_boxOk 4 ⟨1373, 1374, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_74 :
    ltS63_boxOk 4 ⟨1374, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_75 :
    ltS63_boxOk 4 ⟨1375, 1376, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_76 :
    ltS63_boxOk 4 ⟨1376, 1377, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_77 :
    ltS63_boxOk 4 ⟨1377, 1378, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_78 :
    ltS63_boxOk 4 ⟨1378, 1379, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_79 :
    ltS63_boxOk 4 ⟨1379, 1380, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_80 :
    ltS63_boxOk 4 ⟨1380, 1381, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_81 :
    ltS63_boxOk 4 ⟨1381, 1382, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_82 :
    ltS63_boxOk 4 ⟨1382, 1383, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_83 :
    ltS63_boxOk 4 ⟨1383, 1384, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_84 :
    ltS63_boxOk 4 ⟨1384, 1385, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_85 :
    ltS63_boxOk 4 ⟨1385, 1386, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_86 :
    ltS63_boxOk 4 ⟨1386, 1387, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_87 :
    ltS63_boxOk 4 ⟨1387, 1389, 256, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_88 :
    ltS63_boxOk 4 ⟨1389, 1391, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_89 :
    ltS63_boxOk 4 ⟨1391, 1393, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_90 :
    ltS63_boxOk 4 ⟨1393, 1395, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_91 :
    ltS63_boxOk 4 ⟨1395, 1397, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_92 :
    ltS63_boxOk 4 ⟨1397, 1399, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_93 :
    ltS63_boxOk 4 ⟨1399, 1401, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_94 :
    ltS63_boxOk 4 ⟨1401, 1403, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_95 :
    ltS63_boxOk 4 ⟨1403, 1405, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_96 :
    ltS63_boxOk 4 ⟨1405, 1407, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_97 :
    ltS63_boxOk 4 ⟨1407, 1409, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_98 :
    ltS63_boxOk 4 ⟨1409, 1411, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_99 :
    ltS63_boxOk 4 ⟨1411, 1413, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_100 :
    ltS63_boxOk 4 ⟨1413, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_101 :
    ltS63_boxOk 4 ⟨1415, 1417, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_102 :
    ltS63_boxOk 4 ⟨1417, 1419, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_103 :
    ltS63_boxOk 4 ⟨1419, 1421, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_104 :
    ltS63_boxOk 4 ⟨1421, 1423, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_105 :
    ltS63_boxOk 4 ⟨1423, 1425, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_106 :
    ltS63_boxOk 4 ⟨1425, 1427, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_107 :
    ltS63_boxOk 4 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_108 :
    ltS63_boxOk 4 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_109 :
    ltS63_boxOk 4 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_110 :
    ltS63_boxOk 4 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_111 :
    ltS63_boxOk 4 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_112 :
    ltS63_boxOk 4 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_113 :
    ltS63_boxOk 4 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_114 :
    ltS63_boxOk 4 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_115 :
    ltS63_boxOk 4 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_116 :
    ltS63_boxOk 4 ⟨1445, 1447, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_117 :
    ltS63_boxOk 4 ⟨1447, 1449, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_118 :
    ltS63_boxOk 4 ⟨1449, 1451, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_119 :
    ltS63_boxOk 4 ⟨1451, 1453, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_120 :
    ltS63_boxOk 4 ⟨1453, 1455, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_121 :
    ltS63_boxOk 4 ⟨1455, 1457, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_122 :
    ltS63_boxOk 4 ⟨1457, 1461, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_123 :
    ltS63_boxOk 4 ⟨1461, 1465, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_124 :
    ltS63_boxOk 4 ⟨1465, 1469, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_125 :
    ltS63_boxOk 4 ⟨1469, 1473, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_126 :
    ltS63_boxOk 4 ⟨1473, 1477, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_127 :
    ltS63_boxOk 4 ⟨1477, 1481, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_128 :
    ltS63_boxOk 4 ⟨1481, 1485, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_129 :
    ltS63_boxOk 4 ⟨1485, 1489, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_130 :
    ltS63_boxOk 4 ⟨1489, 1493, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_131 :
    ltS63_boxOk 4 ⟨1493, 1497, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_132 :
    ltS63_boxOk 4 ⟨1497, 1501, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_133 :
    ltS63_boxOk 4 ⟨1501, 1505, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_134 :
    ltS63_boxOk 4 ⟨1505, 1509, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_135 :
    ltS63_boxOk 4 ⟨1509, 1513, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_136 :
    ltS63_boxOk 4 ⟨1513, 1517, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_137 :
    ltS63_boxOk 4 ⟨1517, 1521, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_138 :
    ltS63_boxOk 4 ⟨1521, 1525, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_139 :
    ltS63_boxOk 4 ⟨1525, 1529, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_140 :
    ltS63_boxOk 4 ⟨1529, 1533, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_141 :
    ltS63_boxOk 4 ⟨1533, 1537, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_142 :
    ltS63_boxOk 4 ⟨1537, 1541, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_143 :
    ltS63_boxOk 4 ⟨1541, 1545, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_144 :
    ltS63_boxOk 4 ⟨1545, 1549, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_145 :
    ltS63_boxOk 4 ⟨1549, 1553, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_146 :
    ltS63_boxOk 4 ⟨1553, 1557, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_147 :
    ltS63_boxOk 4 ⟨1557, 1561, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_148 :
    ltS63_boxOk 4 ⟨1561, 1565, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_149 :
    ltS63_boxOk 4 ⟨1565, 1569, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_150 :
    ltS63_boxOk 4 ⟨1569, 1573, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_151 :
    ltS63_boxOk 4 ⟨1573, 1577, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_152 :
    ltS63_boxOk 4 ⟨1577, 1581, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_153 :
    ltS63_boxOk 4 ⟨1581, 1585, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_154 :
    ltS63_boxOk 4 ⟨1585, 1589, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_155 :
    ltS63_boxOk 4 ⟨1589, 1593, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_156 :
    ltS63_boxOk 4 ⟨1593, 1597, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_157 :
    ltS63_boxOk 4 ⟨1597, 1601, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_158 :
    ltS63_boxOk 4 ⟨1601, 1605, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_159 :
    ltS63_boxOk 4 ⟨1605, 1609, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_160 :
    ltS63_boxOk 4 ⟨1609, 1613, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_161 :
    ltS63_boxOk 4 ⟨1613, 1617, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_162 :
    ltS63_boxOk 4 ⟨1617, 1621, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_163 :
    ltS63_boxOk 4 ⟨1621, 1625, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_164 :
    ltS63_boxOk 4 ⟨1625, 1629, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_165 :
    ltS63_boxOk 4 ⟨1629, 1633, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_166 :
    ltS63_boxOk 4 ⟨1633, 1637, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_167 :
    ltS63_boxOk 4 ⟨1637, 1641, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_168 :
    ltS63_boxOk 4 ⟨1641, 1645, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_169 :
    ltS63_boxOk 4 ⟨1645, 1649, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_170 :
    ltS63_boxOk 4 ⟨1649, 1653, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_171 :
    ltS63_boxOk 4 ⟨1653, 1657, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_172 :
    ltS63_boxOk 4 ⟨1657, 1661, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_173 :
    ltS63_boxOk 4 ⟨1661, 1665, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_174 :
    ltS63_boxOk 4 ⟨1665, 1669, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_175 :
    ltS63_boxOk 4 ⟨1669, 1673, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_176 :
    ltS63_boxOk 4 ⟨1673, 1677, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_177 :
    ltS63_boxOk 4 ⟨1677, 1681, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_178 :
    ltS63_boxOk 4 ⟨1681, 1685, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_179 :
    ltS63_boxOk 4 ⟨1685, 1689, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_180 :
    ltS63_boxOk 4 ⟨1689, 1693, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_181 :
    ltS63_boxOk 4 ⟨1693, 1697, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_182 :
    ltS63_boxOk 4 ⟨1697, 1701, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_183 :
    ltS63_boxOk 4 ⟨1701, 1705, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_184 :
    ltS63_boxOk 4 ⟨1705, 1709, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_185 :
    ltS63_boxOk 4 ⟨1709, 1713, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_186 :
    ltS63_boxOk 4 ⟨1713, 1717, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_187 :
    ltS63_boxOk 4 ⟨1717, 1721, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_188 :
    ltS63_boxOk 4 ⟨1721, 1725, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_189 :
    ltS63_boxOk 4 ⟨1725, 1729, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_190 :
    ltS63_boxOk 4 ⟨1729, 1733, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_191 :
    ltS63_boxOk 4 ⟨1733, 1737, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_192 :
    ltS63_boxOk 4 ⟨1737, 1741, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_193 :
    ltS63_boxOk 4 ⟨1741, 1745, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_194 :
    ltS63_boxOk 4 ⟨1745, 1749, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_195 :
    ltS63_boxOk 4 ⟨1749, 1753, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_196 :
    ltS63_boxOk 4 ⟨1753, 1757, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_197 :
    ltS63_boxOk 4 ⟨1757, 1761, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_198 :
    ltS63_boxOk 4 ⟨1761, 1765, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_199 :
    ltS63_boxOk 4 ⟨1765, 1769, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_200 :
    ltS63_boxOk 4 ⟨1769, 1773, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_201 :
    ltS63_boxOk 4 ⟨1773, 1777, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_202 :
    ltS63_boxOk 4 ⟨1777, 1781, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_203 :
    ltS63_boxOk 4 ⟨1781, 1785, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_204 :
    ltS63_boxOk 4 ⟨1785, 1789, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_205 :
    ltS63_boxOk 4 ⟨1789, 1793, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_206 :
    ltS63_boxOk 4 ⟨1793, 1797, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_207 :
    ltS63_boxOk 4 ⟨1797, 1801, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_208 :
    ltS63_boxOk 4 ⟨1801, 1805, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_209 :
    ltS63_boxOk 4 ⟨1805, 1809, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_210 :
    ltS63_boxOk 4 ⟨1809, 1813, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_211 :
    ltS63_boxOk 4 ⟨1813, 1817, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_212 :
    ltS63_boxOk 4 ⟨1817, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_213 :
    ltS63_boxOk 4 ⟨1821, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_214 :
    ltS63_boxOk 4 ⟨1825, 1829, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_215 :
    ltS63_boxOk 4 ⟨1829, 1833, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_216 :
    ltS63_boxOk 4 ⟨1833, 1837, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_217 :
    ltS63_boxOk 4 ⟨1837, 1841, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_218 :
    ltS63_boxOk 4 ⟨1841, 1845, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_219 :
    ltS63_boxOk 4 ⟨1845, 1849, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_220 :
    ltS63_boxOk 4 ⟨1849, 1853, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_221 :
    ltS63_boxOk 4 ⟨1853, 1857, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_222 :
    ltS63_boxOk 4 ⟨1857, 1861, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_223 :
    ltS63_boxOk 4 ⟨1861, 1865, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_224 :
    ltS63_boxOk 4 ⟨1865, 1869, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_225 :
    ltS63_boxOk 4 ⟨1869, 1873, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_226 :
    ltS63_boxOk 4 ⟨1873, 1877, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_227 :
    ltS63_boxOk 4 ⟨1877, 1881, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_228 :
    ltS63_boxOk 4 ⟨1881, 1885, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_229 :
    ltS63_boxOk 4 ⟨1885, 1889, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_230 :
    ltS63_boxOk 4 ⟨1889, 1893, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_231 :
    ltS63_boxOk 4 ⟨1893, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_232 :
    ltS63_boxOk 4 ⟨1895, 1897, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_233 :
    ltS63_boxOk 4 ⟨1897, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_234 :
    ltS63_boxOk 4 ⟨1899, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_235 :
    ltS63_boxOk 4 ⟨1901, 1903, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_236 :
    ltS63_boxOk 4 ⟨1903, 1905, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_237 :
    ltS63_boxOk 4 ⟨1905, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_238 :
    ltS63_boxOk 4 ⟨1907, 1909, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_239 :
    ltS63_boxOk 4 ⟨1909, 1911, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_240 :
    ltS63_boxOk 4 ⟨1911, 1913, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_241 :
    ltS63_boxOk 4 ⟨1913, 1915, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_242 :
    ltS63_boxOk 4 ⟨1915, 1917, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_243 :
    ltS63_boxOk 4 ⟨1917, 1919, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_244 :
    ltS63_boxOk 4 ⟨1919, 1921, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_245 :
    ltS63_boxOk 4 ⟨1921, 1923, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_246 :
    ltS63_boxOk 4 ⟨1923, 1925, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_247 :
    ltS63_boxOk 4 ⟨1925, 1927, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_248 :
    ltS63_boxOk 4 ⟨1927, 1929, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_249 :
    ltS63_boxOk 4 ⟨1929, 1931, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_250 :
    ltS63_boxOk 4 ⟨1931, 1933, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_251 :
    ltS63_boxOk 4 ⟨1933, 1935, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_252 :
    ltS63_boxOk 4 ⟨1935, 1937, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_253 :
    ltS63_boxOk 4 ⟨1937, 1939, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_254 :
    ltS63_boxOk 4 ⟨1939, 1941, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_255 :
    ltS63_boxOk 4 ⟨1941, 1943, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_256 :
    ltS63_boxOk 4 ⟨1943, 1945, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_257 :
    ltS63_boxOk 4 ⟨1945, 1947, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_258 :
    ltS63_boxOk 4 ⟨1947, 1949, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_259 :
    ltS63_boxOk 4 ⟨1949, 1951, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_260 :
    ltS63_boxOk 4 ⟨1951, 1953, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_261 :
    ltS63_boxOk 4 ⟨1953, 1955, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_262 :
    ltS63_boxOk 4 ⟨1955, 1957, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_263 :
    ltS63_boxOk 4 ⟨1957, 1959, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_264 :
    ltS63_boxOk 4 ⟨1959, 1961, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_265 :
    ltS63_boxOk 4 ⟨1961, 1963, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_266 :
    ltS63_boxOk 4 ⟨1963, 1965, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_267 :
    ltS63_boxOk 4 ⟨1965, 1967, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_268 :
    ltS63_boxOk 4 ⟨1967, 1969, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_269 :
    ltS63_boxOk 4 ⟨1969, 1971, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_270 :
    ltS63_boxOk 4 ⟨1971, 1973, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_271 :
    ltS63_boxOk 4 ⟨1973, 1975, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_272 :
    ltS63_boxOk 4 ⟨1975, 1977, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_273 :
    ltS63_boxOk 4 ⟨1977, 1979, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_274 :
    ltS63_boxOk 4 ⟨1979, 1981, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_275 :
    ltS63_boxOk 4 ⟨1981, 1983, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_276 :
    ltS63_boxOk 4 ⟨1983, 1985, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_277 :
    ltS63_boxOk 4 ⟨1985, 1987, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_278 :
    ltS63_boxOk 4 ⟨1987, 1989, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_279 :
    ltS63_boxOk 4 ⟨1989, 1991, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_280 :
    ltS63_boxOk 4 ⟨1991, 1993, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_281 :
    ltS63_boxOk 4 ⟨1993, 1995, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_282 :
    ltS63_boxOk 4 ⟨1995, 1997, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_283 :
    ltS63_boxOk 4 ⟨1997, 2001, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_284 :
    ltS63_boxOk 4 ⟨2001, 2005, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_285 :
    ltS63_boxOk 4 ⟨2005, 2009, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_286 :
    ltS63_boxOk 4 ⟨2009, 2013, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_287 :
    ltS63_boxOk 4 ⟨2013, 2017, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_288 :
    ltS63_boxOk 4 ⟨2017, 2021, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_289 :
    ltS63_boxOk 4 ⟨2021, 2025, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_290 :
    ltS63_boxOk 4 ⟨2025, 2029, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_291 :
    ltS63_boxOk 4 ⟨2029, 2033, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_292 :
    ltS63_boxOk 4 ⟨2033, 2037, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_293 :
    ltS63_boxOk 4 ⟨2037, 2041, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_294 :
    ltS63_boxOk 4 ⟨2041, 2045, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_295 :
    ltS63_boxOk 4 ⟨2045, 2049, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_296 :
    ltS63_boxOk 4 ⟨2049, 2053, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_297 :
    ltS63_boxOk 4 ⟨2053, 2057, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_298 :
    ltS63_boxOk 4 ⟨2057, 2061, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_299 :
    ltS63_boxOk 4 ⟨2061, 2065, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_300 :
    ltS63_boxOk 4 ⟨2065, 2069, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_301 :
    ltS63_boxOk 4 ⟨2069, 2073, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_302 :
    ltS63_boxOk 4 ⟨2073, 2077, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_303 :
    ltS63_boxOk 4 ⟨2077, 2081, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_304 :
    ltS63_boxOk 4 ⟨2081, 2085, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_305 :
    ltS63_boxOk 4 ⟨2085, 2089, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_306 :
    ltS63_boxOk 4 ⟨2089, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_307 :
    ltS63_boxOk 4 ⟨2093, 2097, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_308 :
    ltS63_boxOk 4 ⟨2097, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_309 :
    ltS63_boxOk 4 ⟨2101, 2105, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_310 :
    ltS63_boxOk 4 ⟨2105, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_311 :
    ltS63_boxOk 4 ⟨2109, 2117, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_312 :
    ltS63_boxOk 4 ⟨2117, 2125, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_313 :
    ltS63_boxOk 4 ⟨2125, 2133, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_314 :
    ltS63_boxOk 4 ⟨2133, 2141, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_315 :
    ltS63_boxOk 4 ⟨2141, 2149, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_316 :
    ltS63_boxOk 4 ⟨2149, 2157, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_317 :
    ltS63_boxOk 4 ⟨2157, 2165, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_318 :
    ltS63_boxOk 4 ⟨2165, 2173, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_319 :
    ltS63_boxOk 4 ⟨2173, 2181, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_320 :
    ltS63_boxOk 4 ⟨2181, 2189, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_321 :
    ltS63_boxOk 4 ⟨2189, 2197, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_322 :
    ltS63_boxOk 4 ⟨2197, 2205, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_323 :
    ltS63_boxOk 4 ⟨2205, 2213, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_324 :
    ltS63_boxOk 4 ⟨2213, 2221, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_325 :
    ltS63_boxOk 4 ⟨2221, 2229, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_326 :
    ltS63_boxOk 4 ⟨2229, 2237, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_327 :
    ltS63_boxOk 4 ⟨2237, 2245, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_328 :
    ltS63_boxOk 4 ⟨2245, 2253, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_329 :
    ltS63_boxOk 4 ⟨2253, 2261, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_330 :
    ltS63_boxOk 4 ⟨2261, 2269, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_331 :
    ltS63_boxOk 4 ⟨2269, 2277, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_332 :
    ltS63_boxOk 4 ⟨2277, 2285, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_333 :
    ltS63_boxOk 4 ⟨2285, 2293, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_334 :
    ltS63_boxOk 4 ⟨2293, 2301, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_335 :
    ltS63_boxOk 4 ⟨2301, 2309, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_336 :
    ltS63_boxOk 4 ⟨2309, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_337 :
    ltS63_boxOk 4 ⟨2325, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_338 :
    ltS63_boxOk 4 ⟨2341, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_339 :
    ltS63_boxOk 4 ⟨2357, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_340 :
    ltS63_boxOk 4 ⟨2373, 2389, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_341 :
    ltS63_boxOk 4 ⟨2389, 2405, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_342 :
    ltS63_boxOk 4 ⟨2405, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_343 :
    ltS63_boxOk 4 ⟨2421, 2437, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_344 :
    ltS63_boxOk 4 ⟨2437, 2453, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_345 :
    ltS63_boxOk 4 ⟨2453, 2469, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_346 :
    ltS63_boxOk 4 ⟨2469, 2485, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_347 :
    ltS63_boxOk 4 ⟨2485, 2501, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_348 :
    ltS63_boxOk 4 ⟨2501, 2517, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_349 :
    ltS63_boxOk 4 ⟨2517, 2533, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_350 :
    ltS63_boxOk 4 ⟨2533, 2549, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_351 :
    ltS63_boxOk 4 ⟨2549, 2565, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_352 :
    ltS63_boxOk 4 ⟨2565, 2581, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_353 :
    ltS63_boxOk 4 ⟨2581, 2597, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_354 :
    ltS63_boxOk 4 ⟨2597, 2613, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_355 :
    ltS63_boxOk 4 ⟨2613, 2629, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_356 :
    ltS63_boxOk 4 ⟨2629, 2645, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_357 :
    ltS63_boxOk 4 ⟨2645, 2661, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_358 :
    ltS63_boxOk 4 ⟨2661, 2693, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_359 :
    ltS63_boxOk 4 ⟨2693, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_360 :
    ltS63_boxOk 4 ⟨2725, 2757, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_361 :
    ltS63_boxOk 4 ⟨2757, 2789, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_362 :
    ltS63_boxOk 4 ⟨2789, 2821, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_363 :
    ltS63_boxOk 4 ⟨2821, 2853, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_364 :
    ltS63_boxOk 4 ⟨2853, 2885, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_365 :
    ltS63_boxOk 4 ⟨2885, 2917, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_366 :
    ltS63_boxOk 4 ⟨2917, 2949, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_367 :
    ltS63_boxOk 4 ⟨2949, 2981, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_368 :
    ltS63_boxOk 4 ⟨2981, 3013, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_369 :
    ltS63_boxOk 4 ⟨3013, 3045, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_370 :
    ltS63_boxOk 4 ⟨3045, 3077, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_371 :
    ltS63_boxOk 4 ⟨3077, 3109, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_372 :
    ltS63_boxOk 4 ⟨3109, 3141, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_373 :
    ltS63_boxOk 4 ⟨3141, 3173, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_374 :
    ltS63_boxOk 4 ⟨3173, 3205, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_375 :
    ltS63_boxOk 4 ⟨3205, 3237, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_376 :
    ltS63_boxOk 4 ⟨3237, 3269, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_377 :
    ltS63_boxOk 4 ⟨3269, 3333, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_378 :
    ltS63_boxOk 4 ⟨3333, 3397, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_379 :
    ltS63_boxOk 4 ⟨3397, 3461, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_380 :
    ltS63_boxOk 4 ⟨3461, 3525, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_381 :
    ltS63_boxOk 4 ⟨3525, 3589, 256, 24, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_382 :
    ltS63_boxOk 4 ⟨3589, 3653, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_383 :
    ltS63_boxOk 4 ⟨3653, 3717, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_384 :
    ltS63_boxOk 4 ⟨3717, 3781, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_385 :
    ltS63_boxOk 4 ⟨3781, 3845, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_386 :
    ltS63_boxOk 4 ⟨3845, 3909, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_387 :
    ltS63_boxOk 4 ⟨3909, 3973, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_388 :
    ltS63_boxOk 4 ⟨3973, 4037, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_389 :
    ltS63_boxOk 4 ⟨4037, 4101, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_390 :
    ltS63_boxOk 4 ⟨4101, 4165, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_391 :
    ltS63_boxOk 4 ⟨4165, 4229, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_392 :
    ltS63_boxOk 4 ⟨4229, 4293, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_393 :
    ltS63_boxOk 4 ⟨4293, 4357, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_394 :
    ltS63_boxOk 4 ⟨4357, 4485, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_395 :
    ltS63_boxOk 4 ⟨4485, 4613, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_396 :
    ltS63_boxOk 4 ⟨4613, 4741, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_397 :
    ltS63_boxOk 4 ⟨4741, 4869, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_398 :
    ltS63_boxOk 4 ⟨4869, 4997, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_399 :
    ltS63_boxOk 4 ⟨4997, 5125, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_400 :
    ltS63_boxOk 4 ⟨5125, 5253, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_401 :
    ltS63_boxOk 4 ⟨5253, 5381, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_402 :
    ltS63_boxOk 4 ⟨5381, 5509, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_403 :
    ltS63_boxOk 4 ⟨5509, 5637, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_404 :
    ltS63_boxOk 4 ⟨5637, 5765, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_405 :
    ltS63_boxOk 4 ⟨5765, 5893, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_406 :
    ltS63_boxOk 4 ⟨5893, 6021, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_407 :
    ltS63_boxOk 4 ⟨6021, 6149, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_408 :
    ltS63_boxOk 4 ⟨6149, 6277, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_409 :
    ltS63_boxOk 4 ⟨6277, 6533, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_410 :
    ltS63_boxOk 4 ⟨6533, 6789, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_411 :
    ltS63_boxOk 4 ⟨6789, 7045, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_412 :
    ltS63_boxOk 4 ⟨7045, 7301, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_413 :
    ltS63_boxOk 4 ⟨7301, 7557, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_414 :
    ltS63_boxOk 4 ⟨7557, 7813, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_415 :
    ltS63_boxOk 4 ⟨7813, 8069, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_416 :
    ltS63_boxOk 4 ⟨8069, 8325, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_417 :
    ltS63_boxOk 4 ⟨8325, 8581, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_418 :
    ltS63_boxOk 4 ⟨8581, 8837, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_419 :
    ltS63_boxOk 4 ⟨8837, 9093, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_420 :
    ltS63_boxOk 4 ⟨9093, 9349, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_421 :
    ltS63_boxOk 4 ⟨9349, 9605, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_422 :
    ltS63_boxOk 4 ⟨9605, 9861, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_423 :
    ltS63_boxOk 4 ⟨9861, 10373, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_424 :
    ltS63_boxOk 4 ⟨10373, 10885, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_425 :
    ltS63_boxOk 4 ⟨10885, 11397, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_426 :
    ltS63_boxOk 4 ⟨11397, 11909, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_427 :
    ltS63_boxOk 4 ⟨11909, 12421, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_428 :
    ltS63_boxOk 4 ⟨12421, 12933, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_429 :
    ltS63_boxOk 4 ⟨12933, 13445, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_430 :
    ltS63_boxOk 4 ⟨13445, 13957, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_431 :
    ltS63_boxOk 4 ⟨13957, 14469, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_432 :
    ltS63_boxOk 4 ⟨28938, 29829, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_433 :
    ltS63_boxOk 4 ⟨29829, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1360 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      5 1 (ltS63_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_59 <|
  hr
private theorem ltS63_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1453 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1360 256 (ltS63_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_119 <|
  hr
private theorem ltS63_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1689 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1453 256 (ltS63_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_179 <|
  hr
private theorem ltS63_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1911 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1689 256 (ltS63_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_239 <|
  hr
private theorem ltS63_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      2065 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      1911 256 (ltS63_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_299 <|
  hr
private theorem ltS63_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      2725 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      2065 256 (ltS63_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_359 <|
  hr
private theorem ltS63_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      9093 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      2725 256 (ltS63_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_419 <|
  hr
private theorem ltS63_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      9093 256 ltS63_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp4_433 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS63_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      4 60 1
      5 1 ltS63_sp4_boxes = true :=
  ltS63_sp4_ok_s0 <|
  ltS63_sp4_ok_s1 <|
  ltS63_sp4_ok_s2 <|
  ltS63_sp4_ok_s3 <|
  ltS63_sp4_ok_s4 <|
  ltS63_sp4_ok_s5 <|
  ltS63_sp4_ok_s6 <|
  ltS63_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
