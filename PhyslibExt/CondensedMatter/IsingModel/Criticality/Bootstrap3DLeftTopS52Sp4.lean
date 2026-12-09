/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS52Core

/-!
# Single Spin Chunk 4 for `[0.5130, 0.5135] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS52` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS52_sp10_0 :
    ltS52_boxOk 10 ⟨2816, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_1 :
    ltS52_boxOk 10 ⟨2817, 2818, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_2 :
    ltS52_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_3 :
    ltS52_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_4 :
    ltS52_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_5 :
    ltS52_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_6 :
    ltS52_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_7 :
    ltS52_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_8 :
    ltS52_boxOk 10 ⟨1412, 1413, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_9 :
    ltS52_boxOk 10 ⟨1413, 1414, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_10 :
    ltS52_boxOk 10 ⟨1414, 1415, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_11 :
    ltS52_boxOk 10 ⟨1415, 1416, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_12 :
    ltS52_boxOk 10 ⟨1416, 1417, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_13 :
    ltS52_boxOk 10 ⟨1417, 1418, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_14 :
    ltS52_boxOk 10 ⟨1418, 1419, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_15 :
    ltS52_boxOk 10 ⟨1419, 1420, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_16 :
    ltS52_boxOk 10 ⟨1420, 1421, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_17 :
    ltS52_boxOk 10 ⟨1421, 1422, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_18 :
    ltS52_boxOk 10 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_19 :
    ltS52_boxOk 10 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_20 :
    ltS52_boxOk 10 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_21 :
    ltS52_boxOk 10 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_22 :
    ltS52_boxOk 10 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_23 :
    ltS52_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_24 :
    ltS52_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_25 :
    ltS52_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_26 :
    ltS52_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_27 :
    ltS52_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_28 :
    ltS52_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_29 :
    ltS52_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_30 :
    ltS52_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_31 :
    ltS52_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_32 :
    ltS52_boxOk 10 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_33 :
    ltS52_boxOk 10 ⟨1437, 1438, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_34 :
    ltS52_boxOk 10 ⟨1438, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_35 :
    ltS52_boxOk 10 ⟨1439, 1440, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_36 :
    ltS52_boxOk 10 ⟨1440, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_37 :
    ltS52_boxOk 10 ⟨1441, 1442, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_38 :
    ltS52_boxOk 10 ⟨1442, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_39 :
    ltS52_boxOk 10 ⟨1443, 1444, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_40 :
    ltS52_boxOk 10 ⟨1444, 1445, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_41 :
    ltS52_boxOk 10 ⟨1445, 1446, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_42 :
    ltS52_boxOk 10 ⟨1446, 1447, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_43 :
    ltS52_boxOk 10 ⟨1447, 1448, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_44 :
    ltS52_boxOk 10 ⟨1448, 1449, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_45 :
    ltS52_boxOk 10 ⟨1449, 1450, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_46 :
    ltS52_boxOk 10 ⟨1450, 1451, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_47 :
    ltS52_boxOk 10 ⟨1451, 1452, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_48 :
    ltS52_boxOk 10 ⟨1452, 1453, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_49 :
    ltS52_boxOk 10 ⟨1453, 1454, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_50 :
    ltS52_boxOk 10 ⟨1454, 1455, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_51 :
    ltS52_boxOk 10 ⟨1455, 1456, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_52 :
    ltS52_boxOk 10 ⟨1456, 1457, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_53 :
    ltS52_boxOk 10 ⟨1457, 1458, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_54 :
    ltS52_boxOk 10 ⟨1458, 1459, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_55 :
    ltS52_boxOk 10 ⟨1459, 1460, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_56 :
    ltS52_boxOk 10 ⟨1460, 1461, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_57 :
    ltS52_boxOk 10 ⟨1461, 1462, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_58 :
    ltS52_boxOk 10 ⟨1462, 1463, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_59 :
    ltS52_boxOk 10 ⟨1463, 1464, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_60 :
    ltS52_boxOk 10 ⟨1464, 1465, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_61 :
    ltS52_boxOk 10 ⟨1465, 1466, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_62 :
    ltS52_boxOk 10 ⟨1466, 1467, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_63 :
    ltS52_boxOk 10 ⟨1467, 1468, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_64 :
    ltS52_boxOk 10 ⟨1468, 1469, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_65 :
    ltS52_boxOk 10 ⟨1469, 1470, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_66 :
    ltS52_boxOk 10 ⟨1470, 1471, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_67 :
    ltS52_boxOk 10 ⟨1471, 1472, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_68 :
    ltS52_boxOk 10 ⟨1472, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_69 :
    ltS52_boxOk 10 ⟨1473, 1474, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_70 :
    ltS52_boxOk 10 ⟨1474, 1475, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_71 :
    ltS52_boxOk 10 ⟨1475, 1477, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_72 :
    ltS52_boxOk 10 ⟨1477, 1479, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_73 :
    ltS52_boxOk 10 ⟨1479, 1481, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_74 :
    ltS52_boxOk 10 ⟨1481, 1483, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_75 :
    ltS52_boxOk 10 ⟨1483, 1485, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_76 :
    ltS52_boxOk 10 ⟨1485, 1487, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_77 :
    ltS52_boxOk 10 ⟨1487, 1489, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_78 :
    ltS52_boxOk 10 ⟨1489, 1491, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_79 :
    ltS52_boxOk 10 ⟨1491, 1493, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_80 :
    ltS52_boxOk 10 ⟨1493, 1495, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_81 :
    ltS52_boxOk 10 ⟨1495, 1497, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_82 :
    ltS52_boxOk 10 ⟨1497, 1499, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_83 :
    ltS52_boxOk 10 ⟨1499, 1501, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_84 :
    ltS52_boxOk 10 ⟨1501, 1503, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_85 :
    ltS52_boxOk 10 ⟨1503, 1505, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_86 :
    ltS52_boxOk 10 ⟨1505, 1507, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_87 :
    ltS52_boxOk 10 ⟨1507, 1509, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_88 :
    ltS52_boxOk 10 ⟨1509, 1511, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_89 :
    ltS52_boxOk 10 ⟨1511, 1513, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_90 :
    ltS52_boxOk 10 ⟨1513, 1515, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_91 :
    ltS52_boxOk 10 ⟨1515, 1517, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_92 :
    ltS52_boxOk 10 ⟨1517, 1519, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_93 :
    ltS52_boxOk 10 ⟨1519, 1521, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_94 :
    ltS52_boxOk 10 ⟨1521, 1523, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_95 :
    ltS52_boxOk 10 ⟨1523, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_96 :
    ltS52_boxOk 10 ⟨1525, 1527, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_97 :
    ltS52_boxOk 10 ⟨1527, 1529, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_98 :
    ltS52_boxOk 10 ⟨1529, 1531, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_99 :
    ltS52_boxOk 10 ⟨1531, 1533, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_100 :
    ltS52_boxOk 10 ⟨1533, 1535, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_101 :
    ltS52_boxOk 10 ⟨1535, 1537, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_102 :
    ltS52_boxOk 10 ⟨1537, 1539, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_103 :
    ltS52_boxOk 10 ⟨1539, 1541, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_104 :
    ltS52_boxOk 10 ⟨1541, 1543, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_105 :
    ltS52_boxOk 10 ⟨1543, 1545, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_106 :
    ltS52_boxOk 10 ⟨1545, 1547, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_107 :
    ltS52_boxOk 10 ⟨1547, 1549, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_108 :
    ltS52_boxOk 10 ⟨1549, 1551, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_109 :
    ltS52_boxOk 10 ⟨1551, 1553, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_110 :
    ltS52_boxOk 10 ⟨1553, 1555, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_111 :
    ltS52_boxOk 10 ⟨1555, 1557, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_112 :
    ltS52_boxOk 10 ⟨1557, 1561, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_113 :
    ltS52_boxOk 10 ⟨1561, 1565, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_114 :
    ltS52_boxOk 10 ⟨1565, 1569, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_115 :
    ltS52_boxOk 10 ⟨1569, 1573, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_116 :
    ltS52_boxOk 10 ⟨1573, 1577, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_117 :
    ltS52_boxOk 10 ⟨1577, 1581, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_118 :
    ltS52_boxOk 10 ⟨1581, 1585, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_119 :
    ltS52_boxOk 10 ⟨1585, 1589, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_120 :
    ltS52_boxOk 10 ⟨1589, 1593, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_121 :
    ltS52_boxOk 10 ⟨1593, 1597, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_122 :
    ltS52_boxOk 10 ⟨1597, 1601, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_123 :
    ltS52_boxOk 10 ⟨1601, 1605, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_124 :
    ltS52_boxOk 10 ⟨1605, 1609, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_125 :
    ltS52_boxOk 10 ⟨1609, 1613, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_126 :
    ltS52_boxOk 10 ⟨1613, 1617, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_127 :
    ltS52_boxOk 10 ⟨1617, 1621, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_128 :
    ltS52_boxOk 10 ⟨1621, 1625, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_129 :
    ltS52_boxOk 10 ⟨1625, 1629, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_130 :
    ltS52_boxOk 10 ⟨1629, 1633, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_131 :
    ltS52_boxOk 10 ⟨1633, 1637, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_132 :
    ltS52_boxOk 10 ⟨1637, 1645, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_133 :
    ltS52_boxOk 10 ⟨1645, 1653, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_134 :
    ltS52_boxOk 10 ⟨1653, 1661, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_135 :
    ltS52_boxOk 10 ⟨1661, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_136 :
    ltS52_boxOk 10 ⟨1669, 1677, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_137 :
    ltS52_boxOk 10 ⟨1677, 1685, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_138 :
    ltS52_boxOk 10 ⟨1685, 1693, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_139 :
    ltS52_boxOk 10 ⟨1693, 1701, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_140 :
    ltS52_boxOk 10 ⟨1701, 1709, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_141 :
    ltS52_boxOk 10 ⟨1709, 1717, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_142 :
    ltS52_boxOk 10 ⟨1717, 1725, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_143 :
    ltS52_boxOk 10 ⟨1725, 1733, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_144 :
    ltS52_boxOk 10 ⟨1733, 1741, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_145 :
    ltS52_boxOk 10 ⟨1741, 1749, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_146 :
    ltS52_boxOk 10 ⟨1749, 1757, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_147 :
    ltS52_boxOk 10 ⟨1757, 1765, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_148 :
    ltS52_boxOk 10 ⟨1765, 1781, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_149 :
    ltS52_boxOk 10 ⟨1781, 1797, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_150 :
    ltS52_boxOk 10 ⟨1797, 1813, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_151 :
    ltS52_boxOk 10 ⟨1813, 1829, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_152 :
    ltS52_boxOk 10 ⟨1829, 1845, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_153 :
    ltS52_boxOk 10 ⟨1845, 1861, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_154 :
    ltS52_boxOk 10 ⟨1861, 1877, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_155 :
    ltS52_boxOk 10 ⟨1877, 1893, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_156 :
    ltS52_boxOk 10 ⟨1893, 1909, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_157 :
    ltS52_boxOk 10 ⟨1909, 1925, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_158 :
    ltS52_boxOk 10 ⟨1925, 1941, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_159 :
    ltS52_boxOk 10 ⟨1941, 1957, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_160 :
    ltS52_boxOk 10 ⟨1957, 1973, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_161 :
    ltS52_boxOk 10 ⟨1973, 1989, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_162 :
    ltS52_boxOk 10 ⟨1989, 2021, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_163 :
    ltS52_boxOk 10 ⟨2021, 2053, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_164 :
    ltS52_boxOk 10 ⟨2053, 2085, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_165 :
    ltS52_boxOk 10 ⟨2085, 2117, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_166 :
    ltS52_boxOk 10 ⟨2117, 2149, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_167 :
    ltS52_boxOk 10 ⟨2149, 2181, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_168 :
    ltS52_boxOk 10 ⟨2181, 2213, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_169 :
    ltS52_boxOk 10 ⟨2213, 2245, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_170 :
    ltS52_boxOk 10 ⟨2245, 2277, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_171 :
    ltS52_boxOk 10 ⟨2277, 2309, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_172 :
    ltS52_boxOk 10 ⟨2309, 2341, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_173 :
    ltS52_boxOk 10 ⟨2341, 2373, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_174 :
    ltS52_boxOk 10 ⟨2373, 2437, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_175 :
    ltS52_boxOk 10 ⟨2437, 2501, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_176 :
    ltS52_boxOk 10 ⟨2501, 2565, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_177 :
    ltS52_boxOk 10 ⟨2565, 2629, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_178 :
    ltS52_boxOk 10 ⟨2629, 2693, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_179 :
    ltS52_boxOk 10 ⟨2693, 2757, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_180 :
    ltS52_boxOk 10 ⟨2757, 2821, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_181 :
    ltS52_boxOk 10 ⟨2821, 2885, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_182 :
    ltS52_boxOk 10 ⟨2885, 2949, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_183 :
    ltS52_boxOk 10 ⟨2949, 3013, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_184 :
    ltS52_boxOk 10 ⟨3013, 3077, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_185 :
    ltS52_boxOk 10 ⟨3077, 3141, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_186 :
    ltS52_boxOk 10 ⟨3141, 3269, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_187 :
    ltS52_boxOk 10 ⟨3269, 3397, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_188 :
    ltS52_boxOk 10 ⟨3397, 3525, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_189 :
    ltS52_boxOk 10 ⟨3525, 3653, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_190 :
    ltS52_boxOk 10 ⟨3653, 3781, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_191 :
    ltS52_boxOk 10 ⟨3781, 3909, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_192 :
    ltS52_boxOk 10 ⟨3909, 4037, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_193 :
    ltS52_boxOk 10 ⟨4037, 4165, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_194 :
    ltS52_boxOk 10 ⟨4165, 4293, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_195 :
    ltS52_boxOk 10 ⟨4293, 4421, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_196 :
    ltS52_boxOk 10 ⟨4421, 4549, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_197 :
    ltS52_boxOk 10 ⟨4549, 4805, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_198 :
    ltS52_boxOk 10 ⟨4805, 5061, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_199 :
    ltS52_boxOk 10 ⟨5061, 5317, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_200 :
    ltS52_boxOk 10 ⟨5317, 5573, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_201 :
    ltS52_boxOk 10 ⟨5573, 5829, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_202 :
    ltS52_boxOk 10 ⟨5829, 6085, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_203 :
    ltS52_boxOk 10 ⟨6085, 6341, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_204 :
    ltS52_boxOk 10 ⟨6341, 6597, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_205 :
    ltS52_boxOk 10 ⟨6597, 6853, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_206 :
    ltS52_boxOk 10 ⟨6853, 7109, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_207 :
    ltS52_boxOk 10 ⟨7109, 7365, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_208 :
    ltS52_boxOk 10 ⟨7365, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      1464 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      11 1 (ltS52_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_59 <|
  hr
private theorem ltS52_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      1589 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      1464 128 (ltS52_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_119 <|
  hr
private theorem ltS52_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      2757 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      1589 128 (ltS52_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_179 <|
  hr
private theorem ltS52_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      2757 128 ltS52_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp10_208 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS52_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      10 60 1
      11 1 ltS52_sp10_boxes = true :=
  ltS52_sp10_ok_s0 <|
  ltS52_sp10_ok_s1 <|
  ltS52_sp10_ok_s2 <|
  ltS52_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
