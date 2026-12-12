/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66Core

/-!
# Single Spin Chunk 1 for `[0.51680, 0.51700] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS66` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS66_sp4_0 :
    ltS66_boxOk 4 ⟨1280, 1281, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_1 :
    ltS66_boxOk 4 ⟨1281, 1282, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_2 :
    ltS66_boxOk 4 ⟨1282, 1283, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_3 :
    ltS66_boxOk 4 ⟨1283, 1284, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_4 :
    ltS66_boxOk 4 ⟨642, 643, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_5 :
    ltS66_boxOk 4 ⟨643, 644, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_6 :
    ltS66_boxOk 4 ⟨644, 645, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_7 :
    ltS66_boxOk 4 ⟨645, 646, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_8 :
    ltS66_boxOk 4 ⟨646, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_9 :
    ltS66_boxOk 4 ⟨647, 648, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_10 :
    ltS66_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_11 :
    ltS66_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_12 :
    ltS66_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_13 :
    ltS66_boxOk 4 ⟨651, 652, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_14 :
    ltS66_boxOk 4 ⟨652, 653, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_15 :
    ltS66_boxOk 4 ⟨653, 654, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_16 :
    ltS66_boxOk 4 ⟨654, 655, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_17 :
    ltS66_boxOk 4 ⟨655, 656, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_18 :
    ltS66_boxOk 4 ⟨656, 657, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_19 :
    ltS66_boxOk 4 ⟨657, 658, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_20 :
    ltS66_boxOk 4 ⟨658, 659, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_21 :
    ltS66_boxOk 4 ⟨659, 660, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_22 :
    ltS66_boxOk 4 ⟨660, 661, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_23 :
    ltS66_boxOk 4 ⟨661, 662, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_24 :
    ltS66_boxOk 4 ⟨662, 663, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_25 :
    ltS66_boxOk 4 ⟨663, 664, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_26 :
    ltS66_boxOk 4 ⟨664, 665, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_27 :
    ltS66_boxOk 4 ⟨665, 666, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_28 :
    ltS66_boxOk 4 ⟨666, 667, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_29 :
    ltS66_boxOk 4 ⟨1334, 1335, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_30 :
    ltS66_boxOk 4 ⟨1335, 1336, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_31 :
    ltS66_boxOk 4 ⟨1336, 1337, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_32 :
    ltS66_boxOk 4 ⟨1337, 1338, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_33 :
    ltS66_boxOk 4 ⟨1338, 1339, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_34 :
    ltS66_boxOk 4 ⟨1339, 1340, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_35 :
    ltS66_boxOk 4 ⟨1340, 1341, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_36 :
    ltS66_boxOk 4 ⟨1341, 1342, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_37 :
    ltS66_boxOk 4 ⟨1342, 1343, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_38 :
    ltS66_boxOk 4 ⟨1343, 1344, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_39 :
    ltS66_boxOk 4 ⟨1344, 1345, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_40 :
    ltS66_boxOk 4 ⟨1345, 1346, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_41 :
    ltS66_boxOk 4 ⟨1346, 1347, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_42 :
    ltS66_boxOk 4 ⟨1347, 1348, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_43 :
    ltS66_boxOk 4 ⟨1348, 1349, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_44 :
    ltS66_boxOk 4 ⟨1349, 1350, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_45 :
    ltS66_boxOk 4 ⟨1350, 1351, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_46 :
    ltS66_boxOk 4 ⟨1351, 1352, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_47 :
    ltS66_boxOk 4 ⟨1352, 1353, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_48 :
    ltS66_boxOk 4 ⟨1353, 1354, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_49 :
    ltS66_boxOk 4 ⟨1354, 1355, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_50 :
    ltS66_boxOk 4 ⟨1355, 1356, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_51 :
    ltS66_boxOk 4 ⟨1356, 1357, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_52 :
    ltS66_boxOk 4 ⟨1357, 1358, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_53 :
    ltS66_boxOk 4 ⟨1358, 1359, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_54 :
    ltS66_boxOk 4 ⟨1359, 1360, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_55 :
    ltS66_boxOk 4 ⟨1360, 1361, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_56 :
    ltS66_boxOk 4 ⟨1361, 1362, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_57 :
    ltS66_boxOk 4 ⟨1362, 1363, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_58 :
    ltS66_boxOk 4 ⟨1363, 1364, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_59 :
    ltS66_boxOk 4 ⟨1364, 1365, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_60 :
    ltS66_boxOk 4 ⟨1365, 1366, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_61 :
    ltS66_boxOk 4 ⟨1366, 1367, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_62 :
    ltS66_boxOk 4 ⟨1367, 1368, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_63 :
    ltS66_boxOk 4 ⟨1368, 1369, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_64 :
    ltS66_boxOk 4 ⟨1369, 1370, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_65 :
    ltS66_boxOk 4 ⟨1370, 1371, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_66 :
    ltS66_boxOk 4 ⟨1371, 1372, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_67 :
    ltS66_boxOk 4 ⟨1372, 1373, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_68 :
    ltS66_boxOk 4 ⟨1373, 1374, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_69 :
    ltS66_boxOk 4 ⟨1374, 1375, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_70 :
    ltS66_boxOk 4 ⟨1375, 1376, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_71 :
    ltS66_boxOk 4 ⟨1376, 1377, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_72 :
    ltS66_boxOk 4 ⟨1377, 1378, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_73 :
    ltS66_boxOk 4 ⟨1378, 1379, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_74 :
    ltS66_boxOk 4 ⟨1379, 1380, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_75 :
    ltS66_boxOk 4 ⟨1380, 1381, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_76 :
    ltS66_boxOk 4 ⟨1381, 1382, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_77 :
    ltS66_boxOk 4 ⟨1382, 1383, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_78 :
    ltS66_boxOk 4 ⟨1383, 1384, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_79 :
    ltS66_boxOk 4 ⟨1384, 1385, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_80 :
    ltS66_boxOk 4 ⟨1385, 1386, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_81 :
    ltS66_boxOk 4 ⟨1386, 1387, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_82 :
    ltS66_boxOk 4 ⟨1387, 1388, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_83 :
    ltS66_boxOk 4 ⟨1388, 1389, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_84 :
    ltS66_boxOk 4 ⟨1389, 1390, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_85 :
    ltS66_boxOk 4 ⟨1390, 1391, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_86 :
    ltS66_boxOk 4 ⟨1391, 1392, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_87 :
    ltS66_boxOk 4 ⟨1392, 1393, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_88 :
    ltS66_boxOk 4 ⟨1393, 1395, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_89 :
    ltS66_boxOk 4 ⟨1395, 1397, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_90 :
    ltS66_boxOk 4 ⟨1397, 1399, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_91 :
    ltS66_boxOk 4 ⟨1399, 1401, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_92 :
    ltS66_boxOk 4 ⟨1401, 1403, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_93 :
    ltS66_boxOk 4 ⟨1403, 1405, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_94 :
    ltS66_boxOk 4 ⟨1405, 1407, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_95 :
    ltS66_boxOk 4 ⟨1407, 1409, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_96 :
    ltS66_boxOk 4 ⟨1409, 1411, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_97 :
    ltS66_boxOk 4 ⟨1411, 1413, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_98 :
    ltS66_boxOk 4 ⟨1413, 1415, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_99 :
    ltS66_boxOk 4 ⟨1415, 1417, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_100 :
    ltS66_boxOk 4 ⟨1417, 1419, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_101 :
    ltS66_boxOk 4 ⟨1419, 1421, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_102 :
    ltS66_boxOk 4 ⟨1421, 1423, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_103 :
    ltS66_boxOk 4 ⟨1423, 1425, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_104 :
    ltS66_boxOk 4 ⟨1425, 1427, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_105 :
    ltS66_boxOk 4 ⟨1427, 1429, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_106 :
    ltS66_boxOk 4 ⟨1429, 1431, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_107 :
    ltS66_boxOk 4 ⟨1431, 1433, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_108 :
    ltS66_boxOk 4 ⟨1433, 1435, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_109 :
    ltS66_boxOk 4 ⟨1435, 1437, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_110 :
    ltS66_boxOk 4 ⟨1437, 1439, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_111 :
    ltS66_boxOk 4 ⟨1439, 1441, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_112 :
    ltS66_boxOk 4 ⟨1441, 1443, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_113 :
    ltS66_boxOk 4 ⟨1443, 1445, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_114 :
    ltS66_boxOk 4 ⟨1445, 1447, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_115 :
    ltS66_boxOk 4 ⟨1447, 1449, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_116 :
    ltS66_boxOk 4 ⟨1449, 1451, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_117 :
    ltS66_boxOk 4 ⟨1451, 1453, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_118 :
    ltS66_boxOk 4 ⟨1453, 1455, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_119 :
    ltS66_boxOk 4 ⟨1455, 1457, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_120 :
    ltS66_boxOk 4 ⟨1457, 1459, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_121 :
    ltS66_boxOk 4 ⟨1459, 1461, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_122 :
    ltS66_boxOk 4 ⟨1461, 1463, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_123 :
    ltS66_boxOk 4 ⟨1463, 1467, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_124 :
    ltS66_boxOk 4 ⟨1467, 1471, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_125 :
    ltS66_boxOk 4 ⟨1471, 1475, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_126 :
    ltS66_boxOk 4 ⟨1475, 1479, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_127 :
    ltS66_boxOk 4 ⟨1479, 1483, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_128 :
    ltS66_boxOk 4 ⟨1483, 1487, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_129 :
    ltS66_boxOk 4 ⟨1487, 1491, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_130 :
    ltS66_boxOk 4 ⟨1491, 1495, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_131 :
    ltS66_boxOk 4 ⟨1495, 1499, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_132 :
    ltS66_boxOk 4 ⟨1499, 1503, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_133 :
    ltS66_boxOk 4 ⟨1503, 1507, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_134 :
    ltS66_boxOk 4 ⟨1507, 1511, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_135 :
    ltS66_boxOk 4 ⟨1511, 1515, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_136 :
    ltS66_boxOk 4 ⟨1515, 1519, 256, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_137 :
    ltS66_boxOk 4 ⟨1519, 1523, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_138 :
    ltS66_boxOk 4 ⟨1523, 1527, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_139 :
    ltS66_boxOk 4 ⟨1527, 1531, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_140 :
    ltS66_boxOk 4 ⟨1531, 1535, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_141 :
    ltS66_boxOk 4 ⟨1535, 1539, 256, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_142 :
    ltS66_boxOk 4 ⟨1539, 1543, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_143 :
    ltS66_boxOk 4 ⟨1543, 1547, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_144 :
    ltS66_boxOk 4 ⟨1547, 1551, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_145 :
    ltS66_boxOk 4 ⟨1551, 1555, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_146 :
    ltS66_boxOk 4 ⟨1555, 1559, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_147 :
    ltS66_boxOk 4 ⟨1559, 1563, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_148 :
    ltS66_boxOk 4 ⟨1563, 1567, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_149 :
    ltS66_boxOk 4 ⟨1567, 1571, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_150 :
    ltS66_boxOk 4 ⟨1571, 1575, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_151 :
    ltS66_boxOk 4 ⟨1575, 1579, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_152 :
    ltS66_boxOk 4 ⟨1579, 1583, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_153 :
    ltS66_boxOk 4 ⟨1583, 1587, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_154 :
    ltS66_boxOk 4 ⟨1587, 1591, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_155 :
    ltS66_boxOk 4 ⟨1591, 1595, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_156 :
    ltS66_boxOk 4 ⟨1595, 1599, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_157 :
    ltS66_boxOk 4 ⟨1599, 1603, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_158 :
    ltS66_boxOk 4 ⟨1603, 1607, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_159 :
    ltS66_boxOk 4 ⟨1607, 1611, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_160 :
    ltS66_boxOk 4 ⟨1611, 1615, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_161 :
    ltS66_boxOk 4 ⟨1615, 1619, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_162 :
    ltS66_boxOk 4 ⟨1619, 1623, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_163 :
    ltS66_boxOk 4 ⟨1623, 1627, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_164 :
    ltS66_boxOk 4 ⟨1627, 1631, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_165 :
    ltS66_boxOk 4 ⟨1631, 1635, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_166 :
    ltS66_boxOk 4 ⟨1635, 1639, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_167 :
    ltS66_boxOk 4 ⟨1639, 1643, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_168 :
    ltS66_boxOk 4 ⟨1643, 1647, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_169 :
    ltS66_boxOk 4 ⟨1647, 1651, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_170 :
    ltS66_boxOk 4 ⟨1651, 1655, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_171 :
    ltS66_boxOk 4 ⟨1655, 1659, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_172 :
    ltS66_boxOk 4 ⟨1659, 1663, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_173 :
    ltS66_boxOk 4 ⟨1663, 1667, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_174 :
    ltS66_boxOk 4 ⟨1667, 1671, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_175 :
    ltS66_boxOk 4 ⟨1671, 1675, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_176 :
    ltS66_boxOk 4 ⟨1675, 1679, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_177 :
    ltS66_boxOk 4 ⟨1679, 1683, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_178 :
    ltS66_boxOk 4 ⟨1683, 1687, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_179 :
    ltS66_boxOk 4 ⟨1687, 1691, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_180 :
    ltS66_boxOk 4 ⟨1691, 1695, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_181 :
    ltS66_boxOk 4 ⟨1695, 1699, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_182 :
    ltS66_boxOk 4 ⟨1699, 1703, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_183 :
    ltS66_boxOk 4 ⟨1703, 1707, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_184 :
    ltS66_boxOk 4 ⟨1707, 1711, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_185 :
    ltS66_boxOk 4 ⟨1711, 1715, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_186 :
    ltS66_boxOk 4 ⟨1715, 1719, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_187 :
    ltS66_boxOk 4 ⟨1719, 1723, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_188 :
    ltS66_boxOk 4 ⟨1723, 1727, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_189 :
    ltS66_boxOk 4 ⟨1727, 1731, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_190 :
    ltS66_boxOk 4 ⟨1731, 1735, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_191 :
    ltS66_boxOk 4 ⟨1735, 1739, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_192 :
    ltS66_boxOk 4 ⟨1739, 1743, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_193 :
    ltS66_boxOk 4 ⟨1743, 1747, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_194 :
    ltS66_boxOk 4 ⟨1747, 1751, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_195 :
    ltS66_boxOk 4 ⟨1751, 1755, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_196 :
    ltS66_boxOk 4 ⟨1755, 1759, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_197 :
    ltS66_boxOk 4 ⟨1759, 1763, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_198 :
    ltS66_boxOk 4 ⟨1763, 1767, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_199 :
    ltS66_boxOk 4 ⟨1767, 1771, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_200 :
    ltS66_boxOk 4 ⟨1771, 1775, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_201 :
    ltS66_boxOk 4 ⟨1775, 1779, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_202 :
    ltS66_boxOk 4 ⟨1779, 1783, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_203 :
    ltS66_boxOk 4 ⟨1783, 1787, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_204 :
    ltS66_boxOk 4 ⟨1787, 1791, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_205 :
    ltS66_boxOk 4 ⟨1791, 1795, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_206 :
    ltS66_boxOk 4 ⟨1795, 1799, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_207 :
    ltS66_boxOk 4 ⟨1799, 1803, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_208 :
    ltS66_boxOk 4 ⟨1803, 1807, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_209 :
    ltS66_boxOk 4 ⟨1807, 1811, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_210 :
    ltS66_boxOk 4 ⟨1811, 1815, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_211 :
    ltS66_boxOk 4 ⟨1815, 1819, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_212 :
    ltS66_boxOk 4 ⟨1819, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_213 :
    ltS66_boxOk 4 ⟨1823, 1827, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_214 :
    ltS66_boxOk 4 ⟨1827, 1831, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_215 :
    ltS66_boxOk 4 ⟨1831, 1835, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_216 :
    ltS66_boxOk 4 ⟨1835, 1839, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_217 :
    ltS66_boxOk 4 ⟨1839, 1843, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_218 :
    ltS66_boxOk 4 ⟨1843, 1847, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_219 :
    ltS66_boxOk 4 ⟨1847, 1851, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_220 :
    ltS66_boxOk 4 ⟨1851, 1855, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_221 :
    ltS66_boxOk 4 ⟨1855, 1859, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_222 :
    ltS66_boxOk 4 ⟨1859, 1863, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_223 :
    ltS66_boxOk 4 ⟨1863, 1867, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_224 :
    ltS66_boxOk 4 ⟨1867, 1869, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_225 :
    ltS66_boxOk 4 ⟨1869, 1871, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_226 :
    ltS66_boxOk 4 ⟨1871, 1873, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_227 :
    ltS66_boxOk 4 ⟨1873, 1875, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_228 :
    ltS66_boxOk 4 ⟨1875, 1877, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_229 :
    ltS66_boxOk 4 ⟨1877, 1879, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_230 :
    ltS66_boxOk 4 ⟨1879, 1881, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_231 :
    ltS66_boxOk 4 ⟨1881, 1883, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_232 :
    ltS66_boxOk 4 ⟨1883, 1885, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_233 :
    ltS66_boxOk 4 ⟨1885, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_234 :
    ltS66_boxOk 4 ⟨1887, 1889, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_235 :
    ltS66_boxOk 4 ⟨1889, 1891, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_236 :
    ltS66_boxOk 4 ⟨1891, 1893, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_237 :
    ltS66_boxOk 4 ⟨1893, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_238 :
    ltS66_boxOk 4 ⟨1895, 1897, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_239 :
    ltS66_boxOk 4 ⟨1897, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_240 :
    ltS66_boxOk 4 ⟨1899, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_241 :
    ltS66_boxOk 4 ⟨1901, 1903, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_242 :
    ltS66_boxOk 4 ⟨1903, 1905, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_243 :
    ltS66_boxOk 4 ⟨1905, 1907, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_244 :
    ltS66_boxOk 4 ⟨1907, 1909, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_245 :
    ltS66_boxOk 4 ⟨1909, 1911, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_246 :
    ltS66_boxOk 4 ⟨1911, 1913, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_247 :
    ltS66_boxOk 4 ⟨1913, 1915, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_248 :
    ltS66_boxOk 4 ⟨1915, 1917, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_249 :
    ltS66_boxOk 4 ⟨1917, 1919, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_250 :
    ltS66_boxOk 4 ⟨1919, 1921, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_251 :
    ltS66_boxOk 4 ⟨1921, 1923, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_252 :
    ltS66_boxOk 4 ⟨1923, 1925, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_253 :
    ltS66_boxOk 4 ⟨1925, 1927, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_254 :
    ltS66_boxOk 4 ⟨1927, 1929, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_255 :
    ltS66_boxOk 4 ⟨1929, 1931, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_256 :
    ltS66_boxOk 4 ⟨1931, 1933, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_257 :
    ltS66_boxOk 4 ⟨1933, 1934, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_258 :
    ltS66_boxOk 4 ⟨1934, 1935, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_259 :
    ltS66_boxOk 4 ⟨1935, 1936, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_260 :
    ltS66_boxOk 4 ⟨1936, 1937, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_261 :
    ltS66_boxOk 4 ⟨1937, 1938, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_262 :
    ltS66_boxOk 4 ⟨1938, 1939, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_263 :
    ltS66_boxOk 4 ⟨1939, 1940, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_264 :
    ltS66_boxOk 4 ⟨1940, 1941, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_265 :
    ltS66_boxOk 4 ⟨1941, 1942, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_266 :
    ltS66_boxOk 4 ⟨1942, 1943, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_267 :
    ltS66_boxOk 4 ⟨1943, 1944, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_268 :
    ltS66_boxOk 4 ⟨1944, 1945, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_269 :
    ltS66_boxOk 4 ⟨1945, 1946, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_270 :
    ltS66_boxOk 4 ⟨1946, 1947, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_271 :
    ltS66_boxOk 4 ⟨1947, 1948, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_272 :
    ltS66_boxOk 4 ⟨1948, 1949, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_273 :
    ltS66_boxOk 4 ⟨1949, 1950, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_274 :
    ltS66_boxOk 4 ⟨1950, 1951, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_275 :
    ltS66_boxOk 4 ⟨1951, 1952, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_276 :
    ltS66_boxOk 4 ⟨1952, 1953, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_277 :
    ltS66_boxOk 4 ⟨1953, 1954, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_278 :
    ltS66_boxOk 4 ⟨1954, 1955, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_279 :
    ltS66_boxOk 4 ⟨1955, 1956, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_280 :
    ltS66_boxOk 4 ⟨1956, 1957, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_281 :
    ltS66_boxOk 4 ⟨1957, 1958, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_282 :
    ltS66_boxOk 4 ⟨1958, 1959, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_283 :
    ltS66_boxOk 4 ⟨1959, 1960, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_284 :
    ltS66_boxOk 4 ⟨1960, 1961, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_285 :
    ltS66_boxOk 4 ⟨1961, 1962, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_286 :
    ltS66_boxOk 4 ⟨1962, 1963, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_287 :
    ltS66_boxOk 4 ⟨1963, 1964, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_288 :
    ltS66_boxOk 4 ⟨1964, 1965, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_289 :
    ltS66_boxOk 4 ⟨1965, 1966, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_290 :
    ltS66_boxOk 4 ⟨1966, 1967, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_291 :
    ltS66_boxOk 4 ⟨1967, 1968, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_292 :
    ltS66_boxOk 4 ⟨1968, 1969, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_293 :
    ltS66_boxOk 4 ⟨1969, 1970, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_294 :
    ltS66_boxOk 4 ⟨1970, 1971, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_295 :
    ltS66_boxOk 4 ⟨1971, 1973, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_296 :
    ltS66_boxOk 4 ⟨1973, 1975, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_297 :
    ltS66_boxOk 4 ⟨1975, 1977, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_298 :
    ltS66_boxOk 4 ⟨1977, 1979, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_299 :
    ltS66_boxOk 4 ⟨1979, 1981, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_300 :
    ltS66_boxOk 4 ⟨1981, 1983, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_301 :
    ltS66_boxOk 4 ⟨1983, 1985, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_302 :
    ltS66_boxOk 4 ⟨1985, 1987, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_303 :
    ltS66_boxOk 4 ⟨1987, 1989, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_304 :
    ltS66_boxOk 4 ⟨1989, 1991, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_305 :
    ltS66_boxOk 4 ⟨1991, 1993, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_306 :
    ltS66_boxOk 4 ⟨1993, 1995, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_307 :
    ltS66_boxOk 4 ⟨1995, 1997, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_308 :
    ltS66_boxOk 4 ⟨1997, 1999, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_309 :
    ltS66_boxOk 4 ⟨1999, 2001, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_310 :
    ltS66_boxOk 4 ⟨2001, 2003, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_311 :
    ltS66_boxOk 4 ⟨2003, 2005, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_312 :
    ltS66_boxOk 4 ⟨2005, 2007, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_313 :
    ltS66_boxOk 4 ⟨2007, 2009, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_314 :
    ltS66_boxOk 4 ⟨2009, 2011, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_315 :
    ltS66_boxOk 4 ⟨2011, 2013, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_316 :
    ltS66_boxOk 4 ⟨2013, 2015, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_317 :
    ltS66_boxOk 4 ⟨2015, 2017, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_318 :
    ltS66_boxOk 4 ⟨2017, 2021, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_319 :
    ltS66_boxOk 4 ⟨2021, 2025, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_320 :
    ltS66_boxOk 4 ⟨2025, 2029, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_321 :
    ltS66_boxOk 4 ⟨2029, 2033, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_322 :
    ltS66_boxOk 4 ⟨2033, 2037, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_323 :
    ltS66_boxOk 4 ⟨2037, 2041, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_324 :
    ltS66_boxOk 4 ⟨2041, 2045, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_325 :
    ltS66_boxOk 4 ⟨2045, 2049, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_326 :
    ltS66_boxOk 4 ⟨2049, 2053, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_327 :
    ltS66_boxOk 4 ⟨2053, 2057, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_328 :
    ltS66_boxOk 4 ⟨2057, 2061, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_329 :
    ltS66_boxOk 4 ⟨2061, 2065, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_330 :
    ltS66_boxOk 4 ⟨2065, 2069, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_331 :
    ltS66_boxOk 4 ⟨2069, 2073, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_332 :
    ltS66_boxOk 4 ⟨2073, 2077, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_333 :
    ltS66_boxOk 4 ⟨2077, 2081, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_334 :
    ltS66_boxOk 4 ⟨2081, 2085, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_335 :
    ltS66_boxOk 4 ⟨2085, 2089, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_336 :
    ltS66_boxOk 4 ⟨2089, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_337 :
    ltS66_boxOk 4 ⟨2093, 2097, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_338 :
    ltS66_boxOk 4 ⟨2097, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_339 :
    ltS66_boxOk 4 ⟨2101, 2105, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_340 :
    ltS66_boxOk 4 ⟨2105, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_341 :
    ltS66_boxOk 4 ⟨2109, 2113, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_342 :
    ltS66_boxOk 4 ⟨2113, 2117, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_343 :
    ltS66_boxOk 4 ⟨2117, 2125, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_344 :
    ltS66_boxOk 4 ⟨2125, 2133, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_345 :
    ltS66_boxOk 4 ⟨2133, 2141, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_346 :
    ltS66_boxOk 4 ⟨2141, 2149, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_347 :
    ltS66_boxOk 4 ⟨2149, 2157, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_348 :
    ltS66_boxOk 4 ⟨2157, 2165, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_349 :
    ltS66_boxOk 4 ⟨2165, 2173, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_350 :
    ltS66_boxOk 4 ⟨2173, 2181, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_351 :
    ltS66_boxOk 4 ⟨2181, 2189, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_352 :
    ltS66_boxOk 4 ⟨2189, 2197, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_353 :
    ltS66_boxOk 4 ⟨2197, 2205, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_354 :
    ltS66_boxOk 4 ⟨2205, 2213, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_355 :
    ltS66_boxOk 4 ⟨2213, 2221, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_356 :
    ltS66_boxOk 4 ⟨2221, 2229, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_357 :
    ltS66_boxOk 4 ⟨2229, 2237, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_358 :
    ltS66_boxOk 4 ⟨2237, 2245, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_359 :
    ltS66_boxOk 4 ⟨2245, 2253, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_360 :
    ltS66_boxOk 4 ⟨2253, 2261, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_361 :
    ltS66_boxOk 4 ⟨2261, 2269, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_362 :
    ltS66_boxOk 4 ⟨2269, 2277, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_363 :
    ltS66_boxOk 4 ⟨2277, 2285, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_364 :
    ltS66_boxOk 4 ⟨2285, 2293, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_365 :
    ltS66_boxOk 4 ⟨2293, 2301, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_366 :
    ltS66_boxOk 4 ⟨2301, 2309, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_367 :
    ltS66_boxOk 4 ⟨2309, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_368 :
    ltS66_boxOk 4 ⟨2325, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_369 :
    ltS66_boxOk 4 ⟨2341, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_370 :
    ltS66_boxOk 4 ⟨2357, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_371 :
    ltS66_boxOk 4 ⟨2373, 2389, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_372 :
    ltS66_boxOk 4 ⟨2389, 2405, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_373 :
    ltS66_boxOk 4 ⟨2405, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_374 :
    ltS66_boxOk 4 ⟨2421, 2437, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_375 :
    ltS66_boxOk 4 ⟨2437, 2453, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_376 :
    ltS66_boxOk 4 ⟨2453, 2469, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_377 :
    ltS66_boxOk 4 ⟨2469, 2485, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_378 :
    ltS66_boxOk 4 ⟨2485, 2501, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_379 :
    ltS66_boxOk 4 ⟨2501, 2517, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_380 :
    ltS66_boxOk 4 ⟨2517, 2533, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_381 :
    ltS66_boxOk 4 ⟨2533, 2549, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_382 :
    ltS66_boxOk 4 ⟨2549, 2565, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_383 :
    ltS66_boxOk 4 ⟨2565, 2581, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_384 :
    ltS66_boxOk 4 ⟨2581, 2597, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_385 :
    ltS66_boxOk 4 ⟨2597, 2613, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_386 :
    ltS66_boxOk 4 ⟨2613, 2629, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_387 :
    ltS66_boxOk 4 ⟨2629, 2645, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_388 :
    ltS66_boxOk 4 ⟨2645, 2661, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_389 :
    ltS66_boxOk 4 ⟨2661, 2693, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_390 :
    ltS66_boxOk 4 ⟨2693, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_391 :
    ltS66_boxOk 4 ⟨2725, 2757, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_392 :
    ltS66_boxOk 4 ⟨2757, 2789, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_393 :
    ltS66_boxOk 4 ⟨2789, 2821, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_394 :
    ltS66_boxOk 4 ⟨2821, 2853, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_395 :
    ltS66_boxOk 4 ⟨2853, 2885, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_396 :
    ltS66_boxOk 4 ⟨2885, 2917, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_397 :
    ltS66_boxOk 4 ⟨2917, 2949, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_398 :
    ltS66_boxOk 4 ⟨2949, 2981, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_399 :
    ltS66_boxOk 4 ⟨2981, 3013, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_400 :
    ltS66_boxOk 4 ⟨3013, 3045, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_401 :
    ltS66_boxOk 4 ⟨3045, 3077, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_402 :
    ltS66_boxOk 4 ⟨3077, 3109, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_403 :
    ltS66_boxOk 4 ⟨3109, 3141, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_404 :
    ltS66_boxOk 4 ⟨3141, 3173, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_405 :
    ltS66_boxOk 4 ⟨3173, 3205, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_406 :
    ltS66_boxOk 4 ⟨3205, 3237, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_407 :
    ltS66_boxOk 4 ⟨3237, 3269, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_408 :
    ltS66_boxOk 4 ⟨3269, 3333, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_409 :
    ltS66_boxOk 4 ⟨3333, 3397, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_410 :
    ltS66_boxOk 4 ⟨3397, 3461, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_411 :
    ltS66_boxOk 4 ⟨3461, 3525, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_412 :
    ltS66_boxOk 4 ⟨3525, 3589, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_413 :
    ltS66_boxOk 4 ⟨3589, 3653, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_414 :
    ltS66_boxOk 4 ⟨3653, 3717, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_415 :
    ltS66_boxOk 4 ⟨3717, 3781, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_416 :
    ltS66_boxOk 4 ⟨3781, 3845, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_417 :
    ltS66_boxOk 4 ⟨3845, 3909, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_418 :
    ltS66_boxOk 4 ⟨3909, 3973, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_419 :
    ltS66_boxOk 4 ⟨3973, 4037, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_420 :
    ltS66_boxOk 4 ⟨4037, 4101, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_421 :
    ltS66_boxOk 4 ⟨4101, 4165, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_422 :
    ltS66_boxOk 4 ⟨4165, 4229, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_423 :
    ltS66_boxOk 4 ⟨4229, 4293, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_424 :
    ltS66_boxOk 4 ⟨4293, 4357, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_425 :
    ltS66_boxOk 4 ⟨4357, 4485, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_426 :
    ltS66_boxOk 4 ⟨4485, 4613, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_427 :
    ltS66_boxOk 4 ⟨4613, 4741, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_428 :
    ltS66_boxOk 4 ⟨4741, 4869, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_429 :
    ltS66_boxOk 4 ⟨4869, 4997, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_430 :
    ltS66_boxOk 4 ⟨4997, 5125, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_431 :
    ltS66_boxOk 4 ⟨5125, 5253, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_432 :
    ltS66_boxOk 4 ⟨5253, 5381, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_433 :
    ltS66_boxOk 4 ⟨5381, 5509, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_434 :
    ltS66_boxOk 4 ⟨5509, 5637, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_435 :
    ltS66_boxOk 4 ⟨5637, 5765, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_436 :
    ltS66_boxOk 4 ⟨5765, 5893, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_437 :
    ltS66_boxOk 4 ⟨5893, 6021, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_438 :
    ltS66_boxOk 4 ⟨6021, 6149, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_439 :
    ltS66_boxOk 4 ⟨6149, 6277, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_440 :
    ltS66_boxOk 4 ⟨6277, 6533, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_441 :
    ltS66_boxOk 4 ⟨6533, 6789, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_442 :
    ltS66_boxOk 4 ⟨6789, 7045, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_443 :
    ltS66_boxOk 4 ⟨7045, 7301, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_444 :
    ltS66_boxOk 4 ⟨7301, 7557, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_445 :
    ltS66_boxOk 4 ⟨7557, 7813, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_446 :
    ltS66_boxOk 4 ⟨7813, 8069, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_447 :
    ltS66_boxOk 4 ⟨8069, 8325, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_448 :
    ltS66_boxOk 4 ⟨8325, 8581, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_449 :
    ltS66_boxOk 4 ⟨8581, 8837, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_450 :
    ltS66_boxOk 4 ⟨8837, 9093, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_451 :
    ltS66_boxOk 4 ⟨9093, 9349, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_452 :
    ltS66_boxOk 4 ⟨9349, 9605, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_453 :
    ltS66_boxOk 4 ⟨9605, 9861, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_454 :
    ltS66_boxOk 4 ⟨9861, 10373, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_455 :
    ltS66_boxOk 4 ⟨10373, 10885, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_456 :
    ltS66_boxOk 4 ⟨10885, 11397, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_457 :
    ltS66_boxOk 4 ⟨11397, 11909, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_458 :
    ltS66_boxOk 4 ⟨11909, 12421, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_459 :
    ltS66_boxOk 4 ⟨12421, 12933, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_460 :
    ltS66_boxOk 4 ⟨12933, 13445, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_461 :
    ltS66_boxOk 4 ⟨13445, 13957, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_462 :
    ltS66_boxOk 4 ⟨13957, 14469, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_463 :
    ltS66_boxOk 4 ⟨28938, 29829, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_464 :
    ltS66_boxOk 4 ⟨29829, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1365 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      5 1 (ltS66_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_59 <|
  hr
private theorem ltS66_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1457 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1365 256 (ltS66_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_119 <|
  hr
private theorem ltS66_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1691 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1457 256 (ltS66_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_179 <|
  hr
private theorem ltS66_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1899 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1691 256 (ltS66_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_239 <|
  hr
private theorem ltS66_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1981 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1899 256 (ltS66_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_299 <|
  hr
private theorem ltS66_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      2253 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      1981 256 (ltS66_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_359 <|
  hr
private theorem ltS66_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      4037 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      2253 256 (ltS66_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_419 <|
  hr
private theorem ltS66_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      4037 256 ltS66_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp4_464 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS66_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      4 60 1
      5 1 ltS66_sp4_boxes = true :=
  ltS66_sp4_ok_s0 <|
  ltS66_sp4_ok_s1 <|
  ltS66_sp4_ok_s2 <|
  ltS66_sp4_ok_s3 <|
  ltS66_sp4_ok_s4 <|
  ltS66_sp4_ok_s5 <|
  ltS66_sp4_ok_s6 <|
  ltS66_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
