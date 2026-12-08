/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 4 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp10_0 :
    ltS20_boxOk 10 ⟨2816, 2817, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_1 :
    ltS20_boxOk 10 ⟨2817, 2818, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_2 :
    ltS20_boxOk 10 ⟨2818, 2819, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_3 :
    ltS20_boxOk 10 ⟨2819, 2820, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_4 :
    ltS20_boxOk 10 ⟨2820, 2821, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_5 :
    ltS20_boxOk 10 ⟨2821, 2822, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_6 :
    ltS20_boxOk 10 ⟨2822, 2823, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_7 :
    ltS20_boxOk 10 ⟨2823, 2824, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_8 :
    ltS20_boxOk 10 ⟨2824, 2825, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_9 :
    ltS20_boxOk 10 ⟨2825, 2826, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_10 :
    ltS20_boxOk 10 ⟨2826, 2827, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_11 :
    ltS20_boxOk 10 ⟨2827, 2828, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_12 :
    ltS20_boxOk 10 ⟨2828, 2829, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_13 :
    ltS20_boxOk 10 ⟨2829, 2830, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_14 :
    ltS20_boxOk 10 ⟨2830, 2831, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_15 :
    ltS20_boxOk 10 ⟨2831, 2832, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_16 :
    ltS20_boxOk 10 ⟨2832, 2833, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_17 :
    ltS20_boxOk 10 ⟨2833, 2834, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_18 :
    ltS20_boxOk 10 ⟨2834, 2835, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_19 :
    ltS20_boxOk 10 ⟨2835, 2836, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_20 :
    ltS20_boxOk 10 ⟨2836, 2837, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_21 :
    ltS20_boxOk 10 ⟨2837, 2838, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_22 :
    ltS20_boxOk 10 ⟨2838, 2839, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_23 :
    ltS20_boxOk 10 ⟨2839, 2840, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_24 :
    ltS20_boxOk 10 ⟨2840, 2841, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_25 :
    ltS20_boxOk 10 ⟨2841, 2842, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_26 :
    ltS20_boxOk 10 ⟨2842, 2843, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_27 :
    ltS20_boxOk 10 ⟨2843, 2844, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_28 :
    ltS20_boxOk 10 ⟨2844, 2845, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_29 :
    ltS20_boxOk 10 ⟨2845, 2846, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_30 :
    ltS20_boxOk 10 ⟨1423, 1424, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_31 :
    ltS20_boxOk 10 ⟨1424, 1425, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_32 :
    ltS20_boxOk 10 ⟨1425, 1426, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_33 :
    ltS20_boxOk 10 ⟨1426, 1427, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_34 :
    ltS20_boxOk 10 ⟨1427, 1428, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_35 :
    ltS20_boxOk 10 ⟨1428, 1429, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_36 :
    ltS20_boxOk 10 ⟨1429, 1430, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_37 :
    ltS20_boxOk 10 ⟨1430, 1431, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_38 :
    ltS20_boxOk 10 ⟨1431, 1432, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_39 :
    ltS20_boxOk 10 ⟨1432, 1433, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_40 :
    ltS20_boxOk 10 ⟨1433, 1434, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_41 :
    ltS20_boxOk 10 ⟨1434, 1435, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_42 :
    ltS20_boxOk 10 ⟨1435, 1436, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_43 :
    ltS20_boxOk 10 ⟨1436, 1437, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_44 :
    ltS20_boxOk 10 ⟨1437, 1438, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_45 :
    ltS20_boxOk 10 ⟨1438, 1439, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_46 :
    ltS20_boxOk 10 ⟨1439, 1440, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_47 :
    ltS20_boxOk 10 ⟨1440, 1441, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_48 :
    ltS20_boxOk 10 ⟨1441, 1442, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_49 :
    ltS20_boxOk 10 ⟨1442, 1443, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_50 :
    ltS20_boxOk 10 ⟨1443, 1444, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_51 :
    ltS20_boxOk 10 ⟨1444, 1445, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_52 :
    ltS20_boxOk 10 ⟨1445, 1446, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_53 :
    ltS20_boxOk 10 ⟨1446, 1447, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_54 :
    ltS20_boxOk 10 ⟨1447, 1448, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_55 :
    ltS20_boxOk 10 ⟨1448, 1449, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_56 :
    ltS20_boxOk 10 ⟨1449, 1450, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_57 :
    ltS20_boxOk 10 ⟨1450, 1451, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_58 :
    ltS20_boxOk 10 ⟨1451, 1452, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_59 :
    ltS20_boxOk 10 ⟨1452, 1453, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_60 :
    ltS20_boxOk 10 ⟨1453, 1454, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_61 :
    ltS20_boxOk 10 ⟨1454, 1455, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_62 :
    ltS20_boxOk 10 ⟨1455, 1457, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_63 :
    ltS20_boxOk 10 ⟨1457, 1459, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_64 :
    ltS20_boxOk 10 ⟨1459, 1461, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_65 :
    ltS20_boxOk 10 ⟨1461, 1463, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_66 :
    ltS20_boxOk 10 ⟨1463, 1465, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_67 :
    ltS20_boxOk 10 ⟨1465, 1467, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_68 :
    ltS20_boxOk 10 ⟨1467, 1469, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_69 :
    ltS20_boxOk 10 ⟨1469, 1471, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_70 :
    ltS20_boxOk 10 ⟨1471, 1473, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_71 :
    ltS20_boxOk 10 ⟨1473, 1475, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_72 :
    ltS20_boxOk 10 ⟨1475, 1477, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_73 :
    ltS20_boxOk 10 ⟨1477, 1479, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_74 :
    ltS20_boxOk 10 ⟨1479, 1481, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_75 :
    ltS20_boxOk 10 ⟨1481, 1483, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_76 :
    ltS20_boxOk 10 ⟨1483, 1485, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_77 :
    ltS20_boxOk 10 ⟨1485, 1487, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_78 :
    ltS20_boxOk 10 ⟨1487, 1489, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_79 :
    ltS20_boxOk 10 ⟨1489, 1491, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_80 :
    ltS20_boxOk 10 ⟨1491, 1493, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_81 :
    ltS20_boxOk 10 ⟨1493, 1495, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_82 :
    ltS20_boxOk 10 ⟨1495, 1497, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_83 :
    ltS20_boxOk 10 ⟨1497, 1499, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_84 :
    ltS20_boxOk 10 ⟨1499, 1501, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_85 :
    ltS20_boxOk 10 ⟨1501, 1503, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_86 :
    ltS20_boxOk 10 ⟨1503, 1505, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_87 :
    ltS20_boxOk 10 ⟨1505, 1507, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_88 :
    ltS20_boxOk 10 ⟨1507, 1509, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_89 :
    ltS20_boxOk 10 ⟨1509, 1511, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_90 :
    ltS20_boxOk 10 ⟨1511, 1513, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_91 :
    ltS20_boxOk 10 ⟨1513, 1515, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_92 :
    ltS20_boxOk 10 ⟨1515, 1517, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_93 :
    ltS20_boxOk 10 ⟨1517, 1519, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_94 :
    ltS20_boxOk 10 ⟨1519, 1521, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_95 :
    ltS20_boxOk 10 ⟨1521, 1523, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_96 :
    ltS20_boxOk 10 ⟨1523, 1525, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_97 :
    ltS20_boxOk 10 ⟨1525, 1527, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_98 :
    ltS20_boxOk 10 ⟨1527, 1529, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_99 :
    ltS20_boxOk 10 ⟨1529, 1531, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_100 :
    ltS20_boxOk 10 ⟨1531, 1533, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_101 :
    ltS20_boxOk 10 ⟨1533, 1535, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_102 :
    ltS20_boxOk 10 ⟨1535, 1537, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_103 :
    ltS20_boxOk 10 ⟨1537, 1539, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_104 :
    ltS20_boxOk 10 ⟨1539, 1541, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_105 :
    ltS20_boxOk 10 ⟨1541, 1543, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_106 :
    ltS20_boxOk 10 ⟨1543, 1545, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_107 :
    ltS20_boxOk 10 ⟨1545, 1547, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_108 :
    ltS20_boxOk 10 ⟨1547, 1549, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_109 :
    ltS20_boxOk 10 ⟨1549, 1551, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_110 :
    ltS20_boxOk 10 ⟨1551, 1553, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_111 :
    ltS20_boxOk 10 ⟨1553, 1555, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_112 :
    ltS20_boxOk 10 ⟨1555, 1557, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_113 :
    ltS20_boxOk 10 ⟨1557, 1559, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_114 :
    ltS20_boxOk 10 ⟨1559, 1561, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_115 :
    ltS20_boxOk 10 ⟨1561, 1563, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_116 :
    ltS20_boxOk 10 ⟨1563, 1565, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_117 :
    ltS20_boxOk 10 ⟨1565, 1567, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_118 :
    ltS20_boxOk 10 ⟨1567, 1569, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_119 :
    ltS20_boxOk 10 ⟨1569, 1571, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_120 :
    ltS20_boxOk 10 ⟨1571, 1573, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_121 :
    ltS20_boxOk 10 ⟨1573, 1575, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_122 :
    ltS20_boxOk 10 ⟨1575, 1577, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_123 :
    ltS20_boxOk 10 ⟨1577, 1579, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_124 :
    ltS20_boxOk 10 ⟨1579, 1581, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_125 :
    ltS20_boxOk 10 ⟨1581, 1583, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_126 :
    ltS20_boxOk 10 ⟨1583, 1585, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_127 :
    ltS20_boxOk 10 ⟨1585, 1587, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_128 :
    ltS20_boxOk 10 ⟨1587, 1589, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_129 :
    ltS20_boxOk 10 ⟨1589, 1591, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_130 :
    ltS20_boxOk 10 ⟨1591, 1593, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_131 :
    ltS20_boxOk 10 ⟨1593, 1595, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_132 :
    ltS20_boxOk 10 ⟨1595, 1597, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_133 :
    ltS20_boxOk 10 ⟨1597, 1599, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_134 :
    ltS20_boxOk 10 ⟨1599, 1601, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_135 :
    ltS20_boxOk 10 ⟨1601, 1603, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_136 :
    ltS20_boxOk 10 ⟨1603, 1605, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_137 :
    ltS20_boxOk 10 ⟨1605, 1607, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_138 :
    ltS20_boxOk 10 ⟨1607, 1609, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_139 :
    ltS20_boxOk 10 ⟨1609, 1611, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_140 :
    ltS20_boxOk 10 ⟨1611, 1613, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_141 :
    ltS20_boxOk 10 ⟨1613, 1615, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_142 :
    ltS20_boxOk 10 ⟨1615, 1617, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_143 :
    ltS20_boxOk 10 ⟨1617, 1619, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_144 :
    ltS20_boxOk 10 ⟨1619, 1623, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_145 :
    ltS20_boxOk 10 ⟨1623, 1627, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_146 :
    ltS20_boxOk 10 ⟨1627, 1631, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_147 :
    ltS20_boxOk 10 ⟨1631, 1635, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_148 :
    ltS20_boxOk 10 ⟨1635, 1639, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_149 :
    ltS20_boxOk 10 ⟨1639, 1643, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_150 :
    ltS20_boxOk 10 ⟨1643, 1647, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_151 :
    ltS20_boxOk 10 ⟨1647, 1651, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_152 :
    ltS20_boxOk 10 ⟨1651, 1655, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_153 :
    ltS20_boxOk 10 ⟨1655, 1659, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_154 :
    ltS20_boxOk 10 ⟨1659, 1663, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_155 :
    ltS20_boxOk 10 ⟨1663, 1667, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_156 :
    ltS20_boxOk 10 ⟨1667, 1671, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_157 :
    ltS20_boxOk 10 ⟨1671, 1675, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_158 :
    ltS20_boxOk 10 ⟨1675, 1679, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_159 :
    ltS20_boxOk 10 ⟨1679, 1683, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_160 :
    ltS20_boxOk 10 ⟨1683, 1687, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_161 :
    ltS20_boxOk 10 ⟨1687, 1691, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_162 :
    ltS20_boxOk 10 ⟨1691, 1695, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_163 :
    ltS20_boxOk 10 ⟨1695, 1699, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_164 :
    ltS20_boxOk 10 ⟨1699, 1703, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_165 :
    ltS20_boxOk 10 ⟨1703, 1707, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_166 :
    ltS20_boxOk 10 ⟨1707, 1711, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_167 :
    ltS20_boxOk 10 ⟨1711, 1715, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_168 :
    ltS20_boxOk 10 ⟨1715, 1719, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_169 :
    ltS20_boxOk 10 ⟨1719, 1723, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_170 :
    ltS20_boxOk 10 ⟨1723, 1727, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_171 :
    ltS20_boxOk 10 ⟨1727, 1731, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_172 :
    ltS20_boxOk 10 ⟨1731, 1735, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_173 :
    ltS20_boxOk 10 ⟨1735, 1739, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_174 :
    ltS20_boxOk 10 ⟨1739, 1743, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_175 :
    ltS20_boxOk 10 ⟨1743, 1747, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_176 :
    ltS20_boxOk 10 ⟨1747, 1751, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_177 :
    ltS20_boxOk 10 ⟨1751, 1755, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_178 :
    ltS20_boxOk 10 ⟨1755, 1759, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_179 :
    ltS20_boxOk 10 ⟨1759, 1763, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_180 :
    ltS20_boxOk 10 ⟨1763, 1767, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_181 :
    ltS20_boxOk 10 ⟨1767, 1771, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_182 :
    ltS20_boxOk 10 ⟨1771, 1775, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_183 :
    ltS20_boxOk 10 ⟨1775, 1783, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_184 :
    ltS20_boxOk 10 ⟨1783, 1791, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_185 :
    ltS20_boxOk 10 ⟨1791, 1799, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_186 :
    ltS20_boxOk 10 ⟨1799, 1807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_187 :
    ltS20_boxOk 10 ⟨1807, 1815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_188 :
    ltS20_boxOk 10 ⟨1815, 1823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_189 :
    ltS20_boxOk 10 ⟨1823, 1831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_190 :
    ltS20_boxOk 10 ⟨1831, 1839, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_191 :
    ltS20_boxOk 10 ⟨1839, 1847, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_192 :
    ltS20_boxOk 10 ⟨1847, 1855, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_193 :
    ltS20_boxOk 10 ⟨1855, 1863, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_194 :
    ltS20_boxOk 10 ⟨1863, 1871, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_195 :
    ltS20_boxOk 10 ⟨1871, 1879, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_196 :
    ltS20_boxOk 10 ⟨1879, 1887, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_197 :
    ltS20_boxOk 10 ⟨1887, 1895, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_198 :
    ltS20_boxOk 10 ⟨1895, 1903, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_199 :
    ltS20_boxOk 10 ⟨1903, 1911, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_200 :
    ltS20_boxOk 10 ⟨1911, 1919, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_201 :
    ltS20_boxOk 10 ⟨1919, 1927, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_202 :
    ltS20_boxOk 10 ⟨1927, 1935, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_203 :
    ltS20_boxOk 10 ⟨1935, 1943, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_204 :
    ltS20_boxOk 10 ⟨1943, 1951, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_205 :
    ltS20_boxOk 10 ⟨1951, 1959, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_206 :
    ltS20_boxOk 10 ⟨1959, 1967, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_207 :
    ltS20_boxOk 10 ⟨1967, 1975, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_208 :
    ltS20_boxOk 10 ⟨1975, 1983, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_209 :
    ltS20_boxOk 10 ⟨1983, 1991, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_210 :
    ltS20_boxOk 10 ⟨1991, 1999, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_211 :
    ltS20_boxOk 10 ⟨1999, 2007, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_212 :
    ltS20_boxOk 10 ⟨2007, 2015, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_213 :
    ltS20_boxOk 10 ⟨2015, 2023, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_214 :
    ltS20_boxOk 10 ⟨2023, 2031, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_215 :
    ltS20_boxOk 10 ⟨2031, 2039, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_216 :
    ltS20_boxOk 10 ⟨2039, 2055, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_217 :
    ltS20_boxOk 10 ⟨2055, 2071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_218 :
    ltS20_boxOk 10 ⟨2071, 2087, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_219 :
    ltS20_boxOk 10 ⟨2087, 2103, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_220 :
    ltS20_boxOk 10 ⟨2103, 2119, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_221 :
    ltS20_boxOk 10 ⟨2119, 2135, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_222 :
    ltS20_boxOk 10 ⟨2135, 2151, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_223 :
    ltS20_boxOk 10 ⟨2151, 2167, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_224 :
    ltS20_boxOk 10 ⟨2167, 2183, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_225 :
    ltS20_boxOk 10 ⟨2183, 2199, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_226 :
    ltS20_boxOk 10 ⟨2199, 2215, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_227 :
    ltS20_boxOk 10 ⟨2215, 2231, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_228 :
    ltS20_boxOk 10 ⟨2231, 2247, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_229 :
    ltS20_boxOk 10 ⟨2247, 2263, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_230 :
    ltS20_boxOk 10 ⟨2263, 2279, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_231 :
    ltS20_boxOk 10 ⟨2279, 2295, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_232 :
    ltS20_boxOk 10 ⟨2295, 2311, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_233 :
    ltS20_boxOk 10 ⟨2311, 2327, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_234 :
    ltS20_boxOk 10 ⟨2327, 2343, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_235 :
    ltS20_boxOk 10 ⟨2343, 2359, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_236 :
    ltS20_boxOk 10 ⟨2359, 2375, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_237 :
    ltS20_boxOk 10 ⟨2375, 2391, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_238 :
    ltS20_boxOk 10 ⟨2391, 2407, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_239 :
    ltS20_boxOk 10 ⟨2407, 2423, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_240 :
    ltS20_boxOk 10 ⟨2423, 2439, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_241 :
    ltS20_boxOk 10 ⟨2439, 2455, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_242 :
    ltS20_boxOk 10 ⟨2455, 2471, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_243 :
    ltS20_boxOk 10 ⟨2471, 2487, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_244 :
    ltS20_boxOk 10 ⟨2487, 2519, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_245 :
    ltS20_boxOk 10 ⟨2519, 2551, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_246 :
    ltS20_boxOk 10 ⟨2551, 2583, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_247 :
    ltS20_boxOk 10 ⟨2583, 2615, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_248 :
    ltS20_boxOk 10 ⟨2615, 2647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_249 :
    ltS20_boxOk 10 ⟨2647, 2679, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_250 :
    ltS20_boxOk 10 ⟨2679, 2711, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_251 :
    ltS20_boxOk 10 ⟨2711, 2743, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_252 :
    ltS20_boxOk 10 ⟨2743, 2775, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_253 :
    ltS20_boxOk 10 ⟨2775, 2807, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_254 :
    ltS20_boxOk 10 ⟨2807, 2839, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_255 :
    ltS20_boxOk 10 ⟨2839, 2871, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_256 :
    ltS20_boxOk 10 ⟨2871, 2903, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_257 :
    ltS20_boxOk 10 ⟨2903, 2935, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_258 :
    ltS20_boxOk 10 ⟨2935, 2967, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_259 :
    ltS20_boxOk 10 ⟨2967, 2999, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_260 :
    ltS20_boxOk 10 ⟨2999, 3031, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_261 :
    ltS20_boxOk 10 ⟨3031, 3063, 128, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_262 :
    ltS20_boxOk 10 ⟨3063, 3095, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_263 :
    ltS20_boxOk 10 ⟨3095, 3127, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_264 :
    ltS20_boxOk 10 ⟨3127, 3159, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_265 :
    ltS20_boxOk 10 ⟨3159, 3191, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_266 :
    ltS20_boxOk 10 ⟨3191, 3223, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_267 :
    ltS20_boxOk 10 ⟨3223, 3287, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_268 :
    ltS20_boxOk 10 ⟨3287, 3351, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_269 :
    ltS20_boxOk 10 ⟨3351, 3415, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_270 :
    ltS20_boxOk 10 ⟨3415, 3479, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_271 :
    ltS20_boxOk 10 ⟨3479, 3543, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_272 :
    ltS20_boxOk 10 ⟨3543, 3607, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_273 :
    ltS20_boxOk 10 ⟨3607, 3671, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_274 :
    ltS20_boxOk 10 ⟨3671, 3735, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_275 :
    ltS20_boxOk 10 ⟨3735, 3799, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_276 :
    ltS20_boxOk 10 ⟨3799, 3863, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_277 :
    ltS20_boxOk 10 ⟨3863, 3927, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_278 :
    ltS20_boxOk 10 ⟨3927, 3991, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_279 :
    ltS20_boxOk 10 ⟨3991, 4055, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_280 :
    ltS20_boxOk 10 ⟨4055, 4119, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_281 :
    ltS20_boxOk 10 ⟨4119, 4183, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_282 :
    ltS20_boxOk 10 ⟨4183, 4247, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_283 :
    ltS20_boxOk 10 ⟨4247, 4311, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_284 :
    ltS20_boxOk 10 ⟨4311, 4375, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_285 :
    ltS20_boxOk 10 ⟨4375, 4439, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_286 :
    ltS20_boxOk 10 ⟨4439, 4503, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_287 :
    ltS20_boxOk 10 ⟨4503, 4567, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_288 :
    ltS20_boxOk 10 ⟨4567, 4695, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_289 :
    ltS20_boxOk 10 ⟨4695, 4823, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_290 :
    ltS20_boxOk 10 ⟨4823, 4951, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_291 :
    ltS20_boxOk 10 ⟨4951, 5079, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_292 :
    ltS20_boxOk 10 ⟨5079, 5207, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_293 :
    ltS20_boxOk 10 ⟨5207, 5335, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_294 :
    ltS20_boxOk 10 ⟨5335, 5463, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_295 :
    ltS20_boxOk 10 ⟨5463, 5591, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_296 :
    ltS20_boxOk 10 ⟨5591, 5719, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_297 :
    ltS20_boxOk 10 ⟨5719, 5847, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_298 :
    ltS20_boxOk 10 ⟨5847, 5975, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_299 :
    ltS20_boxOk 10 ⟨5975, 6103, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_300 :
    ltS20_boxOk 10 ⟨6103, 6231, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_301 :
    ltS20_boxOk 10 ⟨6231, 6359, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_302 :
    ltS20_boxOk 10 ⟨6359, 6487, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_303 :
    ltS20_boxOk 10 ⟨6487, 6615, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_304 :
    ltS20_boxOk 10 ⟨6615, 6743, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_305 :
    ltS20_boxOk 10 ⟨6743, 6871, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_306 :
    ltS20_boxOk 10 ⟨6871, 6999, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_307 :
    ltS20_boxOk 10 ⟨6999, 7168, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      1453 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      11 1 (ltS20_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_59 <|
  hr
private theorem ltS20_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      1571 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      1453 128 (ltS20_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_119 <|
  hr
private theorem ltS20_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      1763 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      1571 128 (ltS20_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_179 <|
  hr
private theorem ltS20_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      2423 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      1763 128 (ltS20_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_239 <|
  hr
private theorem ltS20_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      6103 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      2423 128 (ltS20_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_299 <|
  hr
private theorem ltS20_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      6103 128 ltS20_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp10_307 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      10 56 1
      11 1 ltS20_sp10_boxes = true :=
  ltS20_sp10_ok_s0 <|
  ltS20_sp10_ok_s1 <|
  ltS20_sp10_ok_s2 <|
  ltS20_sp10_ok_s3 <|
  ltS20_sp10_ok_s4 <|
  ltS20_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
