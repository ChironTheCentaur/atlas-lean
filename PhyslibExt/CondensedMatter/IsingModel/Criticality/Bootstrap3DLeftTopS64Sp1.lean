/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Core

/-!
# Single Spin Chunk 1 for `[0.51620, 0.51650] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS64` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS64_sp4_0 :
    ltS64_boxOk 4 ⟨1280, 1281, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_1 :
    ltS64_boxOk 4 ⟨1281, 1282, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_2 :
    ltS64_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_3 :
    ltS64_boxOk 4 ⟨1283, 1284, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_4 :
    ltS64_boxOk 4 ⟨1284, 1285, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_5 :
    ltS64_boxOk 4 ⟨1285, 1286, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_6 :
    ltS64_boxOk 4 ⟨643, 644, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_7 :
    ltS64_boxOk 4 ⟨644, 645, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_8 :
    ltS64_boxOk 4 ⟨645, 646, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_9 :
    ltS64_boxOk 4 ⟨646, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_10 :
    ltS64_boxOk 4 ⟨647, 648, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_11 :
    ltS64_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_12 :
    ltS64_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_13 :
    ltS64_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_14 :
    ltS64_boxOk 4 ⟨651, 652, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_15 :
    ltS64_boxOk 4 ⟨652, 653, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_16 :
    ltS64_boxOk 4 ⟨653, 654, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_17 :
    ltS64_boxOk 4 ⟨654, 655, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_18 :
    ltS64_boxOk 4 ⟨655, 656, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_19 :
    ltS64_boxOk 4 ⟨656, 657, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_20 :
    ltS64_boxOk 4 ⟨657, 658, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_21 :
    ltS64_boxOk 4 ⟨658, 659, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_22 :
    ltS64_boxOk 4 ⟨659, 660, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_23 :
    ltS64_boxOk 4 ⟨660, 661, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_24 :
    ltS64_boxOk 4 ⟨661, 662, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_25 :
    ltS64_boxOk 4 ⟨662, 663, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_26 :
    ltS64_boxOk 4 ⟨663, 664, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_27 :
    ltS64_boxOk 4 ⟨664, 665, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_28 :
    ltS64_boxOk 4 ⟨1330, 1331, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_29 :
    ltS64_boxOk 4 ⟨1331, 1332, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_30 :
    ltS64_boxOk 4 ⟨1332, 1333, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_31 :
    ltS64_boxOk 4 ⟨1333, 1334, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_32 :
    ltS64_boxOk 4 ⟨1334, 1335, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_33 :
    ltS64_boxOk 4 ⟨1335, 1336, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_34 :
    ltS64_boxOk 4 ⟨1336, 1337, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_35 :
    ltS64_boxOk 4 ⟨1337, 1338, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_36 :
    ltS64_boxOk 4 ⟨1338, 1339, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_37 :
    ltS64_boxOk 4 ⟨1339, 1340, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_38 :
    ltS64_boxOk 4 ⟨1340, 1341, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_39 :
    ltS64_boxOk 4 ⟨1341, 1342, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_40 :
    ltS64_boxOk 4 ⟨1342, 1343, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_41 :
    ltS64_boxOk 4 ⟨1343, 1344, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_42 :
    ltS64_boxOk 4 ⟨1344, 1345, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_43 :
    ltS64_boxOk 4 ⟨1345, 1346, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_44 :
    ltS64_boxOk 4 ⟨1346, 1347, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_45 :
    ltS64_boxOk 4 ⟨1347, 1348, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_46 :
    ltS64_boxOk 4 ⟨1348, 1349, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_47 :
    ltS64_boxOk 4 ⟨1349, 1350, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_48 :
    ltS64_boxOk 4 ⟨1350, 1351, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_49 :
    ltS64_boxOk 4 ⟨1351, 1352, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_50 :
    ltS64_boxOk 4 ⟨1352, 1353, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_51 :
    ltS64_boxOk 4 ⟨1353, 1354, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_52 :
    ltS64_boxOk 4 ⟨1354, 1355, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_53 :
    ltS64_boxOk 4 ⟨1355, 1356, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_54 :
    ltS64_boxOk 4 ⟨1356, 1357, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_55 :
    ltS64_boxOk 4 ⟨1357, 1358, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_56 :
    ltS64_boxOk 4 ⟨1358, 1359, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_57 :
    ltS64_boxOk 4 ⟨1359, 1360, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_58 :
    ltS64_boxOk 4 ⟨1360, 1361, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_59 :
    ltS64_boxOk 4 ⟨1361, 1362, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_60 :
    ltS64_boxOk 4 ⟨1362, 1363, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_61 :
    ltS64_boxOk 4 ⟨1363, 1364, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_62 :
    ltS64_boxOk 4 ⟨1364, 1365, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_63 :
    ltS64_boxOk 4 ⟨1365, 1366, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_64 :
    ltS64_boxOk 4 ⟨1366, 1367, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_65 :
    ltS64_boxOk 4 ⟨1367, 1368, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_66 :
    ltS64_boxOk 4 ⟨1368, 1369, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_67 :
    ltS64_boxOk 4 ⟨1369, 1370, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_68 :
    ltS64_boxOk 4 ⟨1370, 1371, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_69 :
    ltS64_boxOk 4 ⟨1371, 1372, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_70 :
    ltS64_boxOk 4 ⟨1372, 1373, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_71 :
    ltS64_boxOk 4 ⟨1373, 1374, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_72 :
    ltS64_boxOk 4 ⟨1374, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_73 :
    ltS64_boxOk 4 ⟨1375, 1376, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_74 :
    ltS64_boxOk 4 ⟨1376, 1377, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_75 :
    ltS64_boxOk 4 ⟨1377, 1378, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_76 :
    ltS64_boxOk 4 ⟨1378, 1379, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_77 :
    ltS64_boxOk 4 ⟨1379, 1380, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_78 :
    ltS64_boxOk 4 ⟨1380, 1381, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_79 :
    ltS64_boxOk 4 ⟨1381, 1382, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_80 :
    ltS64_boxOk 4 ⟨1382, 1383, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_81 :
    ltS64_boxOk 4 ⟨1383, 1384, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_82 :
    ltS64_boxOk 4 ⟨1384, 1385, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_83 :
    ltS64_boxOk 4 ⟨1385, 1386, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_84 :
    ltS64_boxOk 4 ⟨1386, 1387, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_85 :
    ltS64_boxOk 4 ⟨1387, 1388, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_86 :
    ltS64_boxOk 4 ⟨1388, 1389, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_87 :
    ltS64_boxOk 4 ⟨1389, 1391, 256, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_88 :
    ltS64_boxOk 4 ⟨1391, 1393, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_89 :
    ltS64_boxOk 4 ⟨1393, 1395, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_90 :
    ltS64_boxOk 4 ⟨1395, 1397, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_91 :
    ltS64_boxOk 4 ⟨1397, 1399, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_92 :
    ltS64_boxOk 4 ⟨1399, 1401, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_93 :
    ltS64_boxOk 4 ⟨1401, 1403, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_94 :
    ltS64_boxOk 4 ⟨1403, 1405, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_95 :
    ltS64_boxOk 4 ⟨1405, 1407, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_96 :
    ltS64_boxOk 4 ⟨1407, 1409, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_97 :
    ltS64_boxOk 4 ⟨1409, 1411, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_98 :
    ltS64_boxOk 4 ⟨1411, 1413, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_99 :
    ltS64_boxOk 4 ⟨1413, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_100 :
    ltS64_boxOk 4 ⟨1415, 1417, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_101 :
    ltS64_boxOk 4 ⟨1417, 1419, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_102 :
    ltS64_boxOk 4 ⟨1419, 1421, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_103 :
    ltS64_boxOk 4 ⟨1421, 1423, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_104 :
    ltS64_boxOk 4 ⟨1423, 1425, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_105 :
    ltS64_boxOk 4 ⟨1425, 1427, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_106 :
    ltS64_boxOk 4 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_107 :
    ltS64_boxOk 4 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_108 :
    ltS64_boxOk 4 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_109 :
    ltS64_boxOk 4 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_110 :
    ltS64_boxOk 4 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_111 :
    ltS64_boxOk 4 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_112 :
    ltS64_boxOk 4 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_113 :
    ltS64_boxOk 4 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_114 :
    ltS64_boxOk 4 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_115 :
    ltS64_boxOk 4 ⟨1445, 1447, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_116 :
    ltS64_boxOk 4 ⟨1447, 1449, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_117 :
    ltS64_boxOk 4 ⟨1449, 1451, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_118 :
    ltS64_boxOk 4 ⟨1451, 1453, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_119 :
    ltS64_boxOk 4 ⟨1453, 1455, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_120 :
    ltS64_boxOk 4 ⟨1455, 1457, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_121 :
    ltS64_boxOk 4 ⟨1457, 1459, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_122 :
    ltS64_boxOk 4 ⟨1459, 1463, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_123 :
    ltS64_boxOk 4 ⟨1463, 1467, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_124 :
    ltS64_boxOk 4 ⟨1467, 1471, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_125 :
    ltS64_boxOk 4 ⟨1471, 1475, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_126 :
    ltS64_boxOk 4 ⟨1475, 1479, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_127 :
    ltS64_boxOk 4 ⟨1479, 1483, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_128 :
    ltS64_boxOk 4 ⟨1483, 1487, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_129 :
    ltS64_boxOk 4 ⟨1487, 1491, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_130 :
    ltS64_boxOk 4 ⟨1491, 1495, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_131 :
    ltS64_boxOk 4 ⟨1495, 1499, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_132 :
    ltS64_boxOk 4 ⟨1499, 1503, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_133 :
    ltS64_boxOk 4 ⟨1503, 1507, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_134 :
    ltS64_boxOk 4 ⟨1507, 1511, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_135 :
    ltS64_boxOk 4 ⟨1511, 1515, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_136 :
    ltS64_boxOk 4 ⟨1515, 1519, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_137 :
    ltS64_boxOk 4 ⟨1519, 1523, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_138 :
    ltS64_boxOk 4 ⟨1523, 1527, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_139 :
    ltS64_boxOk 4 ⟨1527, 1531, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_140 :
    ltS64_boxOk 4 ⟨1531, 1535, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_141 :
    ltS64_boxOk 4 ⟨1535, 1539, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_142 :
    ltS64_boxOk 4 ⟨1539, 1543, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_143 :
    ltS64_boxOk 4 ⟨1543, 1547, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_144 :
    ltS64_boxOk 4 ⟨1547, 1551, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_145 :
    ltS64_boxOk 4 ⟨1551, 1555, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_146 :
    ltS64_boxOk 4 ⟨1555, 1559, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_147 :
    ltS64_boxOk 4 ⟨1559, 1563, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_148 :
    ltS64_boxOk 4 ⟨1563, 1567, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_149 :
    ltS64_boxOk 4 ⟨1567, 1571, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_150 :
    ltS64_boxOk 4 ⟨1571, 1575, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_151 :
    ltS64_boxOk 4 ⟨1575, 1579, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_152 :
    ltS64_boxOk 4 ⟨1579, 1583, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_153 :
    ltS64_boxOk 4 ⟨1583, 1587, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_154 :
    ltS64_boxOk 4 ⟨1587, 1591, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_155 :
    ltS64_boxOk 4 ⟨1591, 1595, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_156 :
    ltS64_boxOk 4 ⟨1595, 1599, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_157 :
    ltS64_boxOk 4 ⟨1599, 1603, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_158 :
    ltS64_boxOk 4 ⟨1603, 1607, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_159 :
    ltS64_boxOk 4 ⟨1607, 1611, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_160 :
    ltS64_boxOk 4 ⟨1611, 1615, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_161 :
    ltS64_boxOk 4 ⟨1615, 1619, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_162 :
    ltS64_boxOk 4 ⟨1619, 1623, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_163 :
    ltS64_boxOk 4 ⟨1623, 1627, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_164 :
    ltS64_boxOk 4 ⟨1627, 1631, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_165 :
    ltS64_boxOk 4 ⟨1631, 1635, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_166 :
    ltS64_boxOk 4 ⟨1635, 1639, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_167 :
    ltS64_boxOk 4 ⟨1639, 1643, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_168 :
    ltS64_boxOk 4 ⟨1643, 1647, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_169 :
    ltS64_boxOk 4 ⟨1647, 1651, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_170 :
    ltS64_boxOk 4 ⟨1651, 1655, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_171 :
    ltS64_boxOk 4 ⟨1655, 1659, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_172 :
    ltS64_boxOk 4 ⟨1659, 1663, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_173 :
    ltS64_boxOk 4 ⟨1663, 1667, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_174 :
    ltS64_boxOk 4 ⟨1667, 1671, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_175 :
    ltS64_boxOk 4 ⟨1671, 1675, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_176 :
    ltS64_boxOk 4 ⟨1675, 1679, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_177 :
    ltS64_boxOk 4 ⟨1679, 1683, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_178 :
    ltS64_boxOk 4 ⟨1683, 1687, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_179 :
    ltS64_boxOk 4 ⟨1687, 1691, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_180 :
    ltS64_boxOk 4 ⟨1691, 1695, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_181 :
    ltS64_boxOk 4 ⟨1695, 1699, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_182 :
    ltS64_boxOk 4 ⟨1699, 1703, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_183 :
    ltS64_boxOk 4 ⟨1703, 1707, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_184 :
    ltS64_boxOk 4 ⟨1707, 1711, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_185 :
    ltS64_boxOk 4 ⟨1711, 1715, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_186 :
    ltS64_boxOk 4 ⟨1715, 1719, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_187 :
    ltS64_boxOk 4 ⟨1719, 1723, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_188 :
    ltS64_boxOk 4 ⟨1723, 1727, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_189 :
    ltS64_boxOk 4 ⟨1727, 1731, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_190 :
    ltS64_boxOk 4 ⟨1731, 1735, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_191 :
    ltS64_boxOk 4 ⟨1735, 1739, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_192 :
    ltS64_boxOk 4 ⟨1739, 1743, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_193 :
    ltS64_boxOk 4 ⟨1743, 1747, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_194 :
    ltS64_boxOk 4 ⟨1747, 1751, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_195 :
    ltS64_boxOk 4 ⟨1751, 1755, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_196 :
    ltS64_boxOk 4 ⟨1755, 1759, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_197 :
    ltS64_boxOk 4 ⟨1759, 1763, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_198 :
    ltS64_boxOk 4 ⟨1763, 1767, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_199 :
    ltS64_boxOk 4 ⟨1767, 1771, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_200 :
    ltS64_boxOk 4 ⟨1771, 1775, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_201 :
    ltS64_boxOk 4 ⟨1775, 1779, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_202 :
    ltS64_boxOk 4 ⟨1779, 1783, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_203 :
    ltS64_boxOk 4 ⟨1783, 1787, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_204 :
    ltS64_boxOk 4 ⟨1787, 1791, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_205 :
    ltS64_boxOk 4 ⟨1791, 1795, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_206 :
    ltS64_boxOk 4 ⟨1795, 1799, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_207 :
    ltS64_boxOk 4 ⟨1799, 1803, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_208 :
    ltS64_boxOk 4 ⟨1803, 1807, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_209 :
    ltS64_boxOk 4 ⟨1807, 1811, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_210 :
    ltS64_boxOk 4 ⟨1811, 1815, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_211 :
    ltS64_boxOk 4 ⟨1815, 1819, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_212 :
    ltS64_boxOk 4 ⟨1819, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_213 :
    ltS64_boxOk 4 ⟨1823, 1827, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_214 :
    ltS64_boxOk 4 ⟨1827, 1831, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_215 :
    ltS64_boxOk 4 ⟨1831, 1835, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_216 :
    ltS64_boxOk 4 ⟨1835, 1839, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_217 :
    ltS64_boxOk 4 ⟨1839, 1843, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_218 :
    ltS64_boxOk 4 ⟨1843, 1847, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_219 :
    ltS64_boxOk 4 ⟨1847, 1851, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_220 :
    ltS64_boxOk 4 ⟨1851, 1855, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_221 :
    ltS64_boxOk 4 ⟨1855, 1859, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_222 :
    ltS64_boxOk 4 ⟨1859, 1863, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_223 :
    ltS64_boxOk 4 ⟨1863, 1867, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_224 :
    ltS64_boxOk 4 ⟨1867, 1871, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_225 :
    ltS64_boxOk 4 ⟨1871, 1875, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_226 :
    ltS64_boxOk 4 ⟨1875, 1879, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_227 :
    ltS64_boxOk 4 ⟨1879, 1883, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_228 :
    ltS64_boxOk 4 ⟨1883, 1885, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_229 :
    ltS64_boxOk 4 ⟨1885, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_230 :
    ltS64_boxOk 4 ⟨1887, 1889, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_231 :
    ltS64_boxOk 4 ⟨1889, 1891, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_232 :
    ltS64_boxOk 4 ⟨1891, 1893, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_233 :
    ltS64_boxOk 4 ⟨1893, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_234 :
    ltS64_boxOk 4 ⟨1895, 1897, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_235 :
    ltS64_boxOk 4 ⟨1897, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_236 :
    ltS64_boxOk 4 ⟨1899, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_237 :
    ltS64_boxOk 4 ⟨1901, 1903, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_238 :
    ltS64_boxOk 4 ⟨1903, 1905, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_239 :
    ltS64_boxOk 4 ⟨1905, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_240 :
    ltS64_boxOk 4 ⟨1907, 1909, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_241 :
    ltS64_boxOk 4 ⟨1909, 1911, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_242 :
    ltS64_boxOk 4 ⟨1911, 1913, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_243 :
    ltS64_boxOk 4 ⟨1913, 1915, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_244 :
    ltS64_boxOk 4 ⟨1915, 1917, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_245 :
    ltS64_boxOk 4 ⟨1917, 1919, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_246 :
    ltS64_boxOk 4 ⟨1919, 1921, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_247 :
    ltS64_boxOk 4 ⟨1921, 1923, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_248 :
    ltS64_boxOk 4 ⟨1923, 1925, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_249 :
    ltS64_boxOk 4 ⟨1925, 1927, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_250 :
    ltS64_boxOk 4 ⟨1927, 1929, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_251 :
    ltS64_boxOk 4 ⟨1929, 1931, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_252 :
    ltS64_boxOk 4 ⟨1931, 1933, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_253 :
    ltS64_boxOk 4 ⟨1933, 1935, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_254 :
    ltS64_boxOk 4 ⟨1935, 1937, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_255 :
    ltS64_boxOk 4 ⟨1937, 1939, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_256 :
    ltS64_boxOk 4 ⟨1939, 1941, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_257 :
    ltS64_boxOk 4 ⟨1941, 1943, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_258 :
    ltS64_boxOk 4 ⟨1943, 1945, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_259 :
    ltS64_boxOk 4 ⟨1945, 1947, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_260 :
    ltS64_boxOk 4 ⟨1947, 1949, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_261 :
    ltS64_boxOk 4 ⟨1949, 1951, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_262 :
    ltS64_boxOk 4 ⟨1951, 1953, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_263 :
    ltS64_boxOk 4 ⟨1953, 1955, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_264 :
    ltS64_boxOk 4 ⟨1955, 1957, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_265 :
    ltS64_boxOk 4 ⟨1957, 1959, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_266 :
    ltS64_boxOk 4 ⟨1959, 1961, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_267 :
    ltS64_boxOk 4 ⟨1961, 1963, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_268 :
    ltS64_boxOk 4 ⟨1963, 1965, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_269 :
    ltS64_boxOk 4 ⟨1965, 1967, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_270 :
    ltS64_boxOk 4 ⟨1967, 1969, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_271 :
    ltS64_boxOk 4 ⟨1969, 1971, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_272 :
    ltS64_boxOk 4 ⟨1971, 1973, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_273 :
    ltS64_boxOk 4 ⟨1973, 1975, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_274 :
    ltS64_boxOk 4 ⟨1975, 1977, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_275 :
    ltS64_boxOk 4 ⟨1977, 1979, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_276 :
    ltS64_boxOk 4 ⟨1979, 1981, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_277 :
    ltS64_boxOk 4 ⟨1981, 1983, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_278 :
    ltS64_boxOk 4 ⟨1983, 1985, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_279 :
    ltS64_boxOk 4 ⟨1985, 1987, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_280 :
    ltS64_boxOk 4 ⟨1987, 1989, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_281 :
    ltS64_boxOk 4 ⟨1989, 1991, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_282 :
    ltS64_boxOk 4 ⟨1991, 1993, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_283 :
    ltS64_boxOk 4 ⟨1993, 1995, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_284 :
    ltS64_boxOk 4 ⟨1995, 1997, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_285 :
    ltS64_boxOk 4 ⟨1997, 1999, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_286 :
    ltS64_boxOk 4 ⟨1999, 2001, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_287 :
    ltS64_boxOk 4 ⟨2001, 2003, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_288 :
    ltS64_boxOk 4 ⟨2003, 2005, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_289 :
    ltS64_boxOk 4 ⟨2005, 2009, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_290 :
    ltS64_boxOk 4 ⟨2009, 2013, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_291 :
    ltS64_boxOk 4 ⟨2013, 2017, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_292 :
    ltS64_boxOk 4 ⟨2017, 2021, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_293 :
    ltS64_boxOk 4 ⟨2021, 2025, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_294 :
    ltS64_boxOk 4 ⟨2025, 2029, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_295 :
    ltS64_boxOk 4 ⟨2029, 2033, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_296 :
    ltS64_boxOk 4 ⟨2033, 2037, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_297 :
    ltS64_boxOk 4 ⟨2037, 2041, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_298 :
    ltS64_boxOk 4 ⟨2041, 2045, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_299 :
    ltS64_boxOk 4 ⟨2045, 2049, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_300 :
    ltS64_boxOk 4 ⟨2049, 2053, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_301 :
    ltS64_boxOk 4 ⟨2053, 2057, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_302 :
    ltS64_boxOk 4 ⟨2057, 2061, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_303 :
    ltS64_boxOk 4 ⟨2061, 2065, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_304 :
    ltS64_boxOk 4 ⟨2065, 2069, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_305 :
    ltS64_boxOk 4 ⟨2069, 2073, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_306 :
    ltS64_boxOk 4 ⟨2073, 2077, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_307 :
    ltS64_boxOk 4 ⟨2077, 2081, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_308 :
    ltS64_boxOk 4 ⟨2081, 2085, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_309 :
    ltS64_boxOk 4 ⟨2085, 2089, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_310 :
    ltS64_boxOk 4 ⟨2089, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_311 :
    ltS64_boxOk 4 ⟨2093, 2097, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_312 :
    ltS64_boxOk 4 ⟨2097, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_313 :
    ltS64_boxOk 4 ⟨2101, 2105, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_314 :
    ltS64_boxOk 4 ⟨2105, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_315 :
    ltS64_boxOk 4 ⟨2109, 2113, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_316 :
    ltS64_boxOk 4 ⟨2113, 2121, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_317 :
    ltS64_boxOk 4 ⟨2121, 2129, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_318 :
    ltS64_boxOk 4 ⟨2129, 2137, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_319 :
    ltS64_boxOk 4 ⟨2137, 2145, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_320 :
    ltS64_boxOk 4 ⟨2145, 2153, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_321 :
    ltS64_boxOk 4 ⟨2153, 2161, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_322 :
    ltS64_boxOk 4 ⟨2161, 2169, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_323 :
    ltS64_boxOk 4 ⟨2169, 2177, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_324 :
    ltS64_boxOk 4 ⟨2177, 2185, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_325 :
    ltS64_boxOk 4 ⟨2185, 2193, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_326 :
    ltS64_boxOk 4 ⟨2193, 2201, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_327 :
    ltS64_boxOk 4 ⟨2201, 2209, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_328 :
    ltS64_boxOk 4 ⟨2209, 2217, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_329 :
    ltS64_boxOk 4 ⟨2217, 2225, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_330 :
    ltS64_boxOk 4 ⟨2225, 2233, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_331 :
    ltS64_boxOk 4 ⟨2233, 2241, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_332 :
    ltS64_boxOk 4 ⟨2241, 2249, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_333 :
    ltS64_boxOk 4 ⟨2249, 2257, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_334 :
    ltS64_boxOk 4 ⟨2257, 2265, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_335 :
    ltS64_boxOk 4 ⟨2265, 2273, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_336 :
    ltS64_boxOk 4 ⟨2273, 2281, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_337 :
    ltS64_boxOk 4 ⟨2281, 2289, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_338 :
    ltS64_boxOk 4 ⟨2289, 2297, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_339 :
    ltS64_boxOk 4 ⟨2297, 2305, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_340 :
    ltS64_boxOk 4 ⟨2305, 2321, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_341 :
    ltS64_boxOk 4 ⟨2321, 2337, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_342 :
    ltS64_boxOk 4 ⟨2337, 2353, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_343 :
    ltS64_boxOk 4 ⟨2353, 2369, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_344 :
    ltS64_boxOk 4 ⟨2369, 2385, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_345 :
    ltS64_boxOk 4 ⟨2385, 2401, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_346 :
    ltS64_boxOk 4 ⟨2401, 2417, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_347 :
    ltS64_boxOk 4 ⟨2417, 2433, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_348 :
    ltS64_boxOk 4 ⟨2433, 2449, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_349 :
    ltS64_boxOk 4 ⟨2449, 2465, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_350 :
    ltS64_boxOk 4 ⟨2465, 2481, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_351 :
    ltS64_boxOk 4 ⟨2481, 2497, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_352 :
    ltS64_boxOk 4 ⟨2497, 2513, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_353 :
    ltS64_boxOk 4 ⟨2513, 2529, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_354 :
    ltS64_boxOk 4 ⟨2529, 2545, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_355 :
    ltS64_boxOk 4 ⟨2545, 2561, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_356 :
    ltS64_boxOk 4 ⟨2561, 2577, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_357 :
    ltS64_boxOk 4 ⟨2577, 2593, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_358 :
    ltS64_boxOk 4 ⟨2593, 2609, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_359 :
    ltS64_boxOk 4 ⟨2609, 2625, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_360 :
    ltS64_boxOk 4 ⟨2625, 2641, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_361 :
    ltS64_boxOk 4 ⟨2641, 2657, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_362 :
    ltS64_boxOk 4 ⟨2657, 2689, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_363 :
    ltS64_boxOk 4 ⟨2689, 2721, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_364 :
    ltS64_boxOk 4 ⟨2721, 2753, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_365 :
    ltS64_boxOk 4 ⟨2753, 2785, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_366 :
    ltS64_boxOk 4 ⟨2785, 2817, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_367 :
    ltS64_boxOk 4 ⟨2817, 2849, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_368 :
    ltS64_boxOk 4 ⟨2849, 2881, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_369 :
    ltS64_boxOk 4 ⟨2881, 2913, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_370 :
    ltS64_boxOk 4 ⟨2913, 2945, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_371 :
    ltS64_boxOk 4 ⟨2945, 2977, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_372 :
    ltS64_boxOk 4 ⟨2977, 3009, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_373 :
    ltS64_boxOk 4 ⟨3009, 3041, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_374 :
    ltS64_boxOk 4 ⟨3041, 3073, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_375 :
    ltS64_boxOk 4 ⟨3073, 3105, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_376 :
    ltS64_boxOk 4 ⟨3105, 3137, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_377 :
    ltS64_boxOk 4 ⟨3137, 3169, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_378 :
    ltS64_boxOk 4 ⟨3169, 3201, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_379 :
    ltS64_boxOk 4 ⟨3201, 3233, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_380 :
    ltS64_boxOk 4 ⟨3233, 3265, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_381 :
    ltS64_boxOk 4 ⟨3265, 3329, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_382 :
    ltS64_boxOk 4 ⟨3329, 3393, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_383 :
    ltS64_boxOk 4 ⟨3393, 3457, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_384 :
    ltS64_boxOk 4 ⟨3457, 3521, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_385 :
    ltS64_boxOk 4 ⟨3521, 3585, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_386 :
    ltS64_boxOk 4 ⟨3585, 3649, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_387 :
    ltS64_boxOk 4 ⟨3649, 3713, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_388 :
    ltS64_boxOk 4 ⟨3713, 3777, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_389 :
    ltS64_boxOk 4 ⟨3777, 3841, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_390 :
    ltS64_boxOk 4 ⟨3841, 3905, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_391 :
    ltS64_boxOk 4 ⟨3905, 3969, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_392 :
    ltS64_boxOk 4 ⟨3969, 4033, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_393 :
    ltS64_boxOk 4 ⟨4033, 4097, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_394 :
    ltS64_boxOk 4 ⟨4097, 4161, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_395 :
    ltS64_boxOk 4 ⟨4161, 4225, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_396 :
    ltS64_boxOk 4 ⟨4225, 4289, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_397 :
    ltS64_boxOk 4 ⟨4289, 4353, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_398 :
    ltS64_boxOk 4 ⟨4353, 4481, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_399 :
    ltS64_boxOk 4 ⟨4481, 4609, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_400 :
    ltS64_boxOk 4 ⟨4609, 4737, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_401 :
    ltS64_boxOk 4 ⟨4737, 4865, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_402 :
    ltS64_boxOk 4 ⟨4865, 4993, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_403 :
    ltS64_boxOk 4 ⟨4993, 5121, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_404 :
    ltS64_boxOk 4 ⟨5121, 5249, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_405 :
    ltS64_boxOk 4 ⟨5249, 5377, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_406 :
    ltS64_boxOk 4 ⟨5377, 5505, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_407 :
    ltS64_boxOk 4 ⟨5505, 5633, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_408 :
    ltS64_boxOk 4 ⟨5633, 5761, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_409 :
    ltS64_boxOk 4 ⟨5761, 5889, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_410 :
    ltS64_boxOk 4 ⟨5889, 6017, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_411 :
    ltS64_boxOk 4 ⟨6017, 6145, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_412 :
    ltS64_boxOk 4 ⟨6145, 6273, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_413 :
    ltS64_boxOk 4 ⟨6273, 6529, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_414 :
    ltS64_boxOk 4 ⟨6529, 6785, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_415 :
    ltS64_boxOk 4 ⟨6785, 7041, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_416 :
    ltS64_boxOk 4 ⟨7041, 7297, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_417 :
    ltS64_boxOk 4 ⟨7297, 7553, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_418 :
    ltS64_boxOk 4 ⟨7553, 7809, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_419 :
    ltS64_boxOk 4 ⟨7809, 8065, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_420 :
    ltS64_boxOk 4 ⟨8065, 8321, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_421 :
    ltS64_boxOk 4 ⟨8321, 8577, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_422 :
    ltS64_boxOk 4 ⟨8577, 8833, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_423 :
    ltS64_boxOk 4 ⟨8833, 9089, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_424 :
    ltS64_boxOk 4 ⟨9089, 9345, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_425 :
    ltS64_boxOk 4 ⟨9345, 9601, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_426 :
    ltS64_boxOk 4 ⟨9601, 9857, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_427 :
    ltS64_boxOk 4 ⟨9857, 10369, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_428 :
    ltS64_boxOk 4 ⟨10369, 10881, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_429 :
    ltS64_boxOk 4 ⟨10881, 11393, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_430 :
    ltS64_boxOk 4 ⟨11393, 11905, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_431 :
    ltS64_boxOk 4 ⟨11905, 12417, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_432 :
    ltS64_boxOk 4 ⟨12417, 12929, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_433 :
    ltS64_boxOk 4 ⟨12929, 13441, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_434 :
    ltS64_boxOk 4 ⟨13441, 13953, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_435 :
    ltS64_boxOk 4 ⟨13953, 14465, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_436 :
    ltS64_boxOk 4 ⟨28930, 29825, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_437 :
    ltS64_boxOk 4 ⟨29825, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1362 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      5 1 (ltS64_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_59 <|
  hr
private theorem ltS64_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1455 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1362 256 (ltS64_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_119 <|
  hr
private theorem ltS64_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1691 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1455 256 (ltS64_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_179 <|
  hr
private theorem ltS64_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1907 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1691 256 (ltS64_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_239 <|
  hr
private theorem ltS64_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      2049 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      1907 256 (ltS64_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_299 <|
  hr
private theorem ltS64_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      2625 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      2049 256 (ltS64_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_359 <|
  hr
private theorem ltS64_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      8065 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      2625 256 (ltS64_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_419 <|
  hr
private theorem ltS64_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      8065 256 ltS64_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp4_437 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS64_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      4 60 1
      5 1 ltS64_sp4_boxes = true :=
  ltS64_sp4_ok_s0 <|
  ltS64_sp4_ok_s1 <|
  ltS64_sp4_ok_s2 <|
  ltS64_sp4_ok_s3 <|
  ltS64_sp4_ok_s4 <|
  ltS64_sp4_ok_s5 <|
  ltS64_sp4_ok_s6 <|
  ltS64_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
