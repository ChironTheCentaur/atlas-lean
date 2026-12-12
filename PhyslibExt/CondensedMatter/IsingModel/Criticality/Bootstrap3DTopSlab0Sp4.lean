/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0Core

/-!
# Single-Correlator Spinning Continuum Chunk 4 for `[0.5170, 0.5177] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `top_0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0_sp10_0 :
    top_0_boxOk 10 ⟨1408, 1409, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_1 :
    top_0_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_2 :
    top_0_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_3 :
    top_0_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_4 :
    top_0_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_5 :
    top_0_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_6 :
    top_0_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_7 :
    top_0_boxOk 10 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_8 :
    top_0_boxOk 10 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_9 :
    top_0_boxOk 10 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_10 :
    top_0_boxOk 10 ⟨2827, 2828, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_11 :
    top_0_boxOk 10 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_12 :
    top_0_boxOk 10 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_13 :
    top_0_boxOk 10 ⟨2830, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_14 :
    top_0_boxOk 10 ⟨2831, 2832, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_15 :
    top_0_boxOk 10 ⟨2832, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_16 :
    top_0_boxOk 10 ⟨2833, 2834, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_17 :
    top_0_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_18 :
    top_0_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_19 :
    top_0_boxOk 10 ⟨1418, 1419, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_20 :
    top_0_boxOk 10 ⟨1419, 1420, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_21 :
    top_0_boxOk 10 ⟨1420, 1421, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_22 :
    top_0_boxOk 10 ⟨1421, 1422, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_23 :
    top_0_boxOk 10 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_24 :
    top_0_boxOk 10 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_25 :
    top_0_boxOk 10 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_26 :
    top_0_boxOk 10 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_27 :
    top_0_boxOk 10 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_28 :
    top_0_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_29 :
    top_0_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_30 :
    top_0_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_31 :
    top_0_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_32 :
    top_0_boxOk 10 ⟨1431, 1432, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_33 :
    top_0_boxOk 10 ⟨1432, 1433, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_34 :
    top_0_boxOk 10 ⟨1433, 1435, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_35 :
    top_0_boxOk 10 ⟨1435, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_36 :
    top_0_boxOk 10 ⟨1437, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_37 :
    top_0_boxOk 10 ⟨1439, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_38 :
    top_0_boxOk 10 ⟨1441, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_39 :
    top_0_boxOk 10 ⟨1443, 1445, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_40 :
    top_0_boxOk 10 ⟨1445, 1447, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_41 :
    top_0_boxOk 10 ⟨1447, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_42 :
    top_0_boxOk 10 ⟨1449, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_43 :
    top_0_boxOk 10 ⟨1451, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_44 :
    top_0_boxOk 10 ⟨1453, 1455, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_45 :
    top_0_boxOk 10 ⟨1455, 1457, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_46 :
    top_0_boxOk 10 ⟨1457, 1459, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_47 :
    top_0_boxOk 10 ⟨1459, 1461, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_48 :
    top_0_boxOk 10 ⟨1461, 1463, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_49 :
    top_0_boxOk 10 ⟨1463, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_50 :
    top_0_boxOk 10 ⟨1465, 1467, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_51 :
    top_0_boxOk 10 ⟨1467, 1469, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_52 :
    top_0_boxOk 10 ⟨1469, 1471, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_53 :
    top_0_boxOk 10 ⟨1471, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_54 :
    top_0_boxOk 10 ⟨1473, 1475, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_55 :
    top_0_boxOk 10 ⟨1475, 1477, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_56 :
    top_0_boxOk 10 ⟨1477, 1479, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_57 :
    top_0_boxOk 10 ⟨1479, 1481, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_58 :
    top_0_boxOk 10 ⟨1481, 1483, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_59 :
    top_0_boxOk 10 ⟨1483, 1485, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_60 :
    top_0_boxOk 10 ⟨1485, 1487, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_61 :
    top_0_boxOk 10 ⟨1487, 1489, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_62 :
    top_0_boxOk 10 ⟨1489, 1491, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_63 :
    top_0_boxOk 10 ⟨1491, 1493, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_64 :
    top_0_boxOk 10 ⟨1493, 1495, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_65 :
    top_0_boxOk 10 ⟨1495, 1497, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_66 :
    top_0_boxOk 10 ⟨1497, 1499, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_67 :
    top_0_boxOk 10 ⟨1499, 1501, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_68 :
    top_0_boxOk 10 ⟨1501, 1503, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_69 :
    top_0_boxOk 10 ⟨1503, 1505, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_70 :
    top_0_boxOk 10 ⟨1505, 1507, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_71 :
    top_0_boxOk 10 ⟨1507, 1509, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_72 :
    top_0_boxOk 10 ⟨1509, 1511, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_73 :
    top_0_boxOk 10 ⟨1511, 1513, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_74 :
    top_0_boxOk 10 ⟨1513, 1515, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_75 :
    top_0_boxOk 10 ⟨1515, 1517, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_76 :
    top_0_boxOk 10 ⟨1517, 1519, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_77 :
    top_0_boxOk 10 ⟨1519, 1521, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_78 :
    top_0_boxOk 10 ⟨1521, 1523, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_79 :
    top_0_boxOk 10 ⟨1523, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_80 :
    top_0_boxOk 10 ⟨1525, 1527, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_81 :
    top_0_boxOk 10 ⟨1527, 1529, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_82 :
    top_0_boxOk 10 ⟨1529, 1531, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_83 :
    top_0_boxOk 10 ⟨1531, 1533, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_84 :
    top_0_boxOk 10 ⟨1533, 1535, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_85 :
    top_0_boxOk 10 ⟨1535, 1537, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_86 :
    top_0_boxOk 10 ⟨1537, 1539, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_87 :
    top_0_boxOk 10 ⟨1539, 1541, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_88 :
    top_0_boxOk 10 ⟨1541, 1543, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_89 :
    top_0_boxOk 10 ⟨1543, 1545, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_90 :
    top_0_boxOk 10 ⟨1545, 1547, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_91 :
    top_0_boxOk 10 ⟨1547, 1549, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_92 :
    top_0_boxOk 10 ⟨1549, 1551, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_93 :
    top_0_boxOk 10 ⟨1551, 1553, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_94 :
    top_0_boxOk 10 ⟨1553, 1555, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_95 :
    top_0_boxOk 10 ⟨1555, 1557, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_96 :
    top_0_boxOk 10 ⟨1557, 1559, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_97 :
    top_0_boxOk 10 ⟨1559, 1561, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_98 :
    top_0_boxOk 10 ⟨1561, 1563, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_99 :
    top_0_boxOk 10 ⟨1563, 1565, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_100 :
    top_0_boxOk 10 ⟨1565, 1567, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_101 :
    top_0_boxOk 10 ⟨1567, 1569, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_102 :
    top_0_boxOk 10 ⟨1569, 1571, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_103 :
    top_0_boxOk 10 ⟨1571, 1573, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_104 :
    top_0_boxOk 10 ⟨1573, 1575, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_105 :
    top_0_boxOk 10 ⟨1575, 1577, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_106 :
    top_0_boxOk 10 ⟨1577, 1579, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_107 :
    top_0_boxOk 10 ⟨1579, 1581, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_108 :
    top_0_boxOk 10 ⟨1581, 1583, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_109 :
    top_0_boxOk 10 ⟨1583, 1585, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_110 :
    top_0_boxOk 10 ⟨1585, 1587, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_111 :
    top_0_boxOk 10 ⟨1587, 1589, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_112 :
    top_0_boxOk 10 ⟨1589, 1591, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_113 :
    top_0_boxOk 10 ⟨1591, 1593, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_114 :
    top_0_boxOk 10 ⟨1593, 1595, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_115 :
    top_0_boxOk 10 ⟨1595, 1597, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_116 :
    top_0_boxOk 10 ⟨1597, 1599, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_117 :
    top_0_boxOk 10 ⟨1599, 1601, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_118 :
    top_0_boxOk 10 ⟨1601, 1603, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_119 :
    top_0_boxOk 10 ⟨1603, 1605, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_120 :
    top_0_boxOk 10 ⟨1605, 1609, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_121 :
    top_0_boxOk 10 ⟨1609, 1613, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_122 :
    top_0_boxOk 10 ⟨1613, 1617, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_123 :
    top_0_boxOk 10 ⟨1617, 1621, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_124 :
    top_0_boxOk 10 ⟨1621, 1625, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_125 :
    top_0_boxOk 10 ⟨1625, 1629, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_126 :
    top_0_boxOk 10 ⟨1629, 1633, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_127 :
    top_0_boxOk 10 ⟨1633, 1637, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_128 :
    top_0_boxOk 10 ⟨1637, 1641, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_129 :
    top_0_boxOk 10 ⟨1641, 1645, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_130 :
    top_0_boxOk 10 ⟨1645, 1649, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_131 :
    top_0_boxOk 10 ⟨1649, 1653, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_132 :
    top_0_boxOk 10 ⟨1653, 1657, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_133 :
    top_0_boxOk 10 ⟨1657, 1661, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_134 :
    top_0_boxOk 10 ⟨1661, 1665, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_135 :
    top_0_boxOk 10 ⟨1665, 1669, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_136 :
    top_0_boxOk 10 ⟨1669, 1673, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_137 :
    top_0_boxOk 10 ⟨1673, 1677, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_138 :
    top_0_boxOk 10 ⟨1677, 1681, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_139 :
    top_0_boxOk 10 ⟨1681, 1689, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_140 :
    top_0_boxOk 10 ⟨1689, 1697, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_141 :
    top_0_boxOk 10 ⟨1697, 1705, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_142 :
    top_0_boxOk 10 ⟨1705, 1713, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_143 :
    top_0_boxOk 10 ⟨1713, 1721, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_144 :
    top_0_boxOk 10 ⟨1721, 1729, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_145 :
    top_0_boxOk 10 ⟨1729, 1737, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_146 :
    top_0_boxOk 10 ⟨1737, 1745, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_147 :
    top_0_boxOk 10 ⟨1745, 1753, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_148 :
    top_0_boxOk 10 ⟨1753, 1761, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_149 :
    top_0_boxOk 10 ⟨1761, 1769, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_150 :
    top_0_boxOk 10 ⟨1769, 1777, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_151 :
    top_0_boxOk 10 ⟨1777, 1785, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_152 :
    top_0_boxOk 10 ⟨1785, 1793, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_153 :
    top_0_boxOk 10 ⟨1793, 1801, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_154 :
    top_0_boxOk 10 ⟨1801, 1817, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_155 :
    top_0_boxOk 10 ⟨1817, 1833, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_156 :
    top_0_boxOk 10 ⟨1833, 1849, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_157 :
    top_0_boxOk 10 ⟨1849, 1865, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_158 :
    top_0_boxOk 10 ⟨1865, 1881, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_159 :
    top_0_boxOk 10 ⟨1881, 1897, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_160 :
    top_0_boxOk 10 ⟨1897, 1913, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_161 :
    top_0_boxOk 10 ⟨1913, 1929, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_162 :
    top_0_boxOk 10 ⟨1929, 1945, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_163 :
    top_0_boxOk 10 ⟨1945, 1961, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_164 :
    top_0_boxOk 10 ⟨1961, 1977, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_165 :
    top_0_boxOk 10 ⟨1977, 1993, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_166 :
    top_0_boxOk 10 ⟨1993, 2009, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_167 :
    top_0_boxOk 10 ⟨2009, 2025, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_168 :
    top_0_boxOk 10 ⟨2025, 2057, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_169 :
    top_0_boxOk 10 ⟨2057, 2089, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_170 :
    top_0_boxOk 10 ⟨2089, 2121, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_171 :
    top_0_boxOk 10 ⟨2121, 2153, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_172 :
    top_0_boxOk 10 ⟨2153, 2185, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_173 :
    top_0_boxOk 10 ⟨2185, 2217, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_174 :
    top_0_boxOk 10 ⟨2217, 2249, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_175 :
    top_0_boxOk 10 ⟨2249, 2281, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_176 :
    top_0_boxOk 10 ⟨2281, 2313, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_177 :
    top_0_boxOk 10 ⟨2313, 2345, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_178 :
    top_0_boxOk 10 ⟨2345, 2377, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_179 :
    top_0_boxOk 10 ⟨2377, 2409, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_180 :
    top_0_boxOk 10 ⟨2409, 2441, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_181 :
    top_0_boxOk 10 ⟨2441, 2505, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_182 :
    top_0_boxOk 10 ⟨2505, 2569, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp10_183 :
    top_0_boxOk 10 ⟨2569, 2633, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_184 :
    top_0_boxOk 10 ⟨2633, 2697, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_185 :
    top_0_boxOk 10 ⟨2697, 2761, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_186 :
    top_0_boxOk 10 ⟨2761, 2825, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_187 :
    top_0_boxOk 10 ⟨2825, 2889, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_188 :
    top_0_boxOk 10 ⟨2889, 2953, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_189 :
    top_0_boxOk 10 ⟨2953, 3017, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_190 :
    top_0_boxOk 10 ⟨3017, 3081, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_191 :
    top_0_boxOk 10 ⟨3081, 3145, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_192 :
    top_0_boxOk 10 ⟨3145, 3209, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_193 :
    top_0_boxOk 10 ⟨3209, 3273, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_194 :
    top_0_boxOk 10 ⟨3273, 3401, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_195 :
    top_0_boxOk 10 ⟨3401, 3529, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_196 :
    top_0_boxOk 10 ⟨3529, 3657, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_197 :
    top_0_boxOk 10 ⟨3657, 3785, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_198 :
    top_0_boxOk 10 ⟨3785, 3913, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_199 :
    top_0_boxOk 10 ⟨3913, 4041, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_200 :
    top_0_boxOk 10 ⟨4041, 4169, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_201 :
    top_0_boxOk 10 ⟨4169, 4297, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_202 :
    top_0_boxOk 10 ⟨4297, 4425, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_203 :
    top_0_boxOk 10 ⟨4425, 4553, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_204 :
    top_0_boxOk 10 ⟨4553, 4681, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_205 :
    top_0_boxOk 10 ⟨4681, 4809, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_206 :
    top_0_boxOk 10 ⟨4809, 5065, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_207 :
    top_0_boxOk 10 ⟨5065, 5321, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_208 :
    top_0_boxOk 10 ⟨5321, 5577, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_209 :
    top_0_boxOk 10 ⟨5577, 5833, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_210 :
    top_0_boxOk 10 ⟨5833, 6089, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_211 :
    top_0_boxOk 10 ⟨6089, 6345, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_212 :
    top_0_boxOk 10 ⟨6345, 6601, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_213 :
    top_0_boxOk 10 ⟨6601, 6857, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_214 :
    top_0_boxOk 10 ⟨6857, 7113, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_215 :
    top_0_boxOk 10 ⟨7113, 7369, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_216 :
    top_0_boxOk 10 ⟨7369, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      1485 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      11 1 (top_0_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_59 <|
  hr
private theorem top_0_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      1605 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      1485 128 (top_0_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_119 <|
  hr
private theorem top_0_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      2409 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      1605 128 (top_0_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_179 <|
  hr
private theorem top_0_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      2409 128 top_0_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp10_216 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      10 60 1
      11 1 top_0_sp10_boxes = true :=
  top_0_sp10_ok_s0 <|
  top_0_sp10_ok_s1 <|
  top_0_sp10_ok_s2 <|
  top_0_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
