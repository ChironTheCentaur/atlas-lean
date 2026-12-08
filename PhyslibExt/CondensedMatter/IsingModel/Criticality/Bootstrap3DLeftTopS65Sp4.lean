/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 4 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp10_0 :
    ltS65_boxOk 10 ⟨2816, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_1 :
    ltS65_boxOk 10 ⟨2817, 2818, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_2 :
    ltS65_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_3 :
    ltS65_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_4 :
    ltS65_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_5 :
    ltS65_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_6 :
    ltS65_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_7 :
    ltS65_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_8 :
    ltS65_boxOk 10 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_9 :
    ltS65_boxOk 10 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_10 :
    ltS65_boxOk 10 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_11 :
    ltS65_boxOk 10 ⟨2827, 2828, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_12 :
    ltS65_boxOk 10 ⟨2828, 2829, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_13 :
    ltS65_boxOk 10 ⟨2829, 2830, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_14 :
    ltS65_boxOk 10 ⟨2830, 2831, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_15 :
    ltS65_boxOk 10 ⟨2831, 2832, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_16 :
    ltS65_boxOk 10 ⟨2832, 2833, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_17 :
    ltS65_boxOk 10 ⟨2833, 2834, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_18 :
    ltS65_boxOk 10 ⟨2834, 2835, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_19 :
    ltS65_boxOk 10 ⟨2835, 2836, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_20 :
    ltS65_boxOk 10 ⟨2836, 2837, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_21 :
    ltS65_boxOk 10 ⟨2837, 2838, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_22 :
    ltS65_boxOk 10 ⟨2838, 2839, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_23 :
    ltS65_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_24 :
    ltS65_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_25 :
    ltS65_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_26 :
    ltS65_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_27 :
    ltS65_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_28 :
    ltS65_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_29 :
    ltS65_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_30 :
    ltS65_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_31 :
    ltS65_boxOk 10 ⟨2847, 2848, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_32 :
    ltS65_boxOk 10 ⟨2848, 2849, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_33 :
    ltS65_boxOk 10 ⟨2849, 2850, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_34 :
    ltS65_boxOk 10 ⟨2850, 2851, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_35 :
    ltS65_boxOk 10 ⟨2851, 2852, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_36 :
    ltS65_boxOk 10 ⟨1426, 1427, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_37 :
    ltS65_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_38 :
    ltS65_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_39 :
    ltS65_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_40 :
    ltS65_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_41 :
    ltS65_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_42 :
    ltS65_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_43 :
    ltS65_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_44 :
    ltS65_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_45 :
    ltS65_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_46 :
    ltS65_boxOk 10 ⟨1436, 1437, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_47 :
    ltS65_boxOk 10 ⟨1437, 1438, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_48 :
    ltS65_boxOk 10 ⟨1438, 1439, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_49 :
    ltS65_boxOk 10 ⟨1439, 1440, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_50 :
    ltS65_boxOk 10 ⟨1440, 1441, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_51 :
    ltS65_boxOk 10 ⟨1441, 1442, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_52 :
    ltS65_boxOk 10 ⟨1442, 1443, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_53 :
    ltS65_boxOk 10 ⟨1443, 1444, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_54 :
    ltS65_boxOk 10 ⟨1444, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_55 :
    ltS65_boxOk 10 ⟨1445, 1446, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_56 :
    ltS65_boxOk 10 ⟨1446, 1447, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_57 :
    ltS65_boxOk 10 ⟨1447, 1448, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_58 :
    ltS65_boxOk 10 ⟨1448, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_59 :
    ltS65_boxOk 10 ⟨1449, 1450, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_60 :
    ltS65_boxOk 10 ⟨1450, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_61 :
    ltS65_boxOk 10 ⟨1451, 1452, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_62 :
    ltS65_boxOk 10 ⟨1452, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_63 :
    ltS65_boxOk 10 ⟨1453, 1455, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_64 :
    ltS65_boxOk 10 ⟨1455, 1457, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_65 :
    ltS65_boxOk 10 ⟨1457, 1459, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_66 :
    ltS65_boxOk 10 ⟨1459, 1461, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_67 :
    ltS65_boxOk 10 ⟨1461, 1463, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_68 :
    ltS65_boxOk 10 ⟨1463, 1465, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_69 :
    ltS65_boxOk 10 ⟨1465, 1467, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_70 :
    ltS65_boxOk 10 ⟨1467, 1469, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_71 :
    ltS65_boxOk 10 ⟨1469, 1471, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_72 :
    ltS65_boxOk 10 ⟨1471, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_73 :
    ltS65_boxOk 10 ⟨1473, 1475, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_74 :
    ltS65_boxOk 10 ⟨1475, 1477, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_75 :
    ltS65_boxOk 10 ⟨1477, 1479, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_76 :
    ltS65_boxOk 10 ⟨1479, 1481, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_77 :
    ltS65_boxOk 10 ⟨1481, 1483, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_78 :
    ltS65_boxOk 10 ⟨1483, 1485, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_79 :
    ltS65_boxOk 10 ⟨1485, 1487, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_80 :
    ltS65_boxOk 10 ⟨1487, 1489, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_81 :
    ltS65_boxOk 10 ⟨1489, 1491, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_82 :
    ltS65_boxOk 10 ⟨1491, 1493, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_83 :
    ltS65_boxOk 10 ⟨1493, 1495, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_84 :
    ltS65_boxOk 10 ⟨1495, 1497, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_85 :
    ltS65_boxOk 10 ⟨1497, 1499, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_86 :
    ltS65_boxOk 10 ⟨1499, 1501, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_87 :
    ltS65_boxOk 10 ⟨1501, 1503, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_88 :
    ltS65_boxOk 10 ⟨1503, 1505, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_89 :
    ltS65_boxOk 10 ⟨1505, 1507, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_90 :
    ltS65_boxOk 10 ⟨1507, 1509, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_91 :
    ltS65_boxOk 10 ⟨1509, 1511, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_92 :
    ltS65_boxOk 10 ⟨1511, 1513, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_93 :
    ltS65_boxOk 10 ⟨1513, 1515, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_94 :
    ltS65_boxOk 10 ⟨1515, 1517, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_95 :
    ltS65_boxOk 10 ⟨1517, 1519, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_96 :
    ltS65_boxOk 10 ⟨1519, 1521, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_97 :
    ltS65_boxOk 10 ⟨1521, 1523, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_98 :
    ltS65_boxOk 10 ⟨1523, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_99 :
    ltS65_boxOk 10 ⟨1525, 1527, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_100 :
    ltS65_boxOk 10 ⟨1527, 1529, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_101 :
    ltS65_boxOk 10 ⟨1529, 1531, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_102 :
    ltS65_boxOk 10 ⟨1531, 1533, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_103 :
    ltS65_boxOk 10 ⟨1533, 1535, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_104 :
    ltS65_boxOk 10 ⟨1535, 1537, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_105 :
    ltS65_boxOk 10 ⟨1537, 1539, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_106 :
    ltS65_boxOk 10 ⟨1539, 1541, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_107 :
    ltS65_boxOk 10 ⟨1541, 1543, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_108 :
    ltS65_boxOk 10 ⟨1543, 1545, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_109 :
    ltS65_boxOk 10 ⟨1545, 1547, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_110 :
    ltS65_boxOk 10 ⟨1547, 1549, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_111 :
    ltS65_boxOk 10 ⟨1549, 1551, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_112 :
    ltS65_boxOk 10 ⟨1551, 1553, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_113 :
    ltS65_boxOk 10 ⟨1553, 1555, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_114 :
    ltS65_boxOk 10 ⟨1555, 1557, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_115 :
    ltS65_boxOk 10 ⟨1557, 1559, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_116 :
    ltS65_boxOk 10 ⟨1559, 1561, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_117 :
    ltS65_boxOk 10 ⟨1561, 1563, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_118 :
    ltS65_boxOk 10 ⟨1563, 1565, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_119 :
    ltS65_boxOk 10 ⟨1565, 1567, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_120 :
    ltS65_boxOk 10 ⟨1567, 1569, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_121 :
    ltS65_boxOk 10 ⟨1569, 1571, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_122 :
    ltS65_boxOk 10 ⟨1571, 1573, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_123 :
    ltS65_boxOk 10 ⟨1573, 1575, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_124 :
    ltS65_boxOk 10 ⟨1575, 1577, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_125 :
    ltS65_boxOk 10 ⟨1577, 1579, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_126 :
    ltS65_boxOk 10 ⟨1579, 1581, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_127 :
    ltS65_boxOk 10 ⟨1581, 1583, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_128 :
    ltS65_boxOk 10 ⟨1583, 1585, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_129 :
    ltS65_boxOk 10 ⟨1585, 1587, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_130 :
    ltS65_boxOk 10 ⟨1587, 1591, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_131 :
    ltS65_boxOk 10 ⟨1591, 1595, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_132 :
    ltS65_boxOk 10 ⟨1595, 1599, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_133 :
    ltS65_boxOk 10 ⟨1599, 1603, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_134 :
    ltS65_boxOk 10 ⟨1603, 1607, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_135 :
    ltS65_boxOk 10 ⟨1607, 1611, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_136 :
    ltS65_boxOk 10 ⟨1611, 1615, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_137 :
    ltS65_boxOk 10 ⟨1615, 1619, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_138 :
    ltS65_boxOk 10 ⟨1619, 1623, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_139 :
    ltS65_boxOk 10 ⟨1623, 1627, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_140 :
    ltS65_boxOk 10 ⟨1627, 1631, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_141 :
    ltS65_boxOk 10 ⟨1631, 1635, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_142 :
    ltS65_boxOk 10 ⟨1635, 1639, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_143 :
    ltS65_boxOk 10 ⟨1639, 1643, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_144 :
    ltS65_boxOk 10 ⟨1643, 1647, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_145 :
    ltS65_boxOk 10 ⟨1647, 1651, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_146 :
    ltS65_boxOk 10 ⟨1651, 1655, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_147 :
    ltS65_boxOk 10 ⟨1655, 1659, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_148 :
    ltS65_boxOk 10 ⟨1659, 1663, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_149 :
    ltS65_boxOk 10 ⟨1663, 1667, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_150 :
    ltS65_boxOk 10 ⟨1667, 1675, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_151 :
    ltS65_boxOk 10 ⟨1675, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_152 :
    ltS65_boxOk 10 ⟨1683, 1691, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_153 :
    ltS65_boxOk 10 ⟨1691, 1699, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_154 :
    ltS65_boxOk 10 ⟨1699, 1707, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_155 :
    ltS65_boxOk 10 ⟨1707, 1715, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_156 :
    ltS65_boxOk 10 ⟨1715, 1723, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_157 :
    ltS65_boxOk 10 ⟨1723, 1731, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_158 :
    ltS65_boxOk 10 ⟨1731, 1739, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_159 :
    ltS65_boxOk 10 ⟨1739, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_160 :
    ltS65_boxOk 10 ⟨1747, 1755, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_161 :
    ltS65_boxOk 10 ⟨1755, 1763, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_162 :
    ltS65_boxOk 10 ⟨1763, 1771, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_163 :
    ltS65_boxOk 10 ⟨1771, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_164 :
    ltS65_boxOk 10 ⟨1779, 1787, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_165 :
    ltS65_boxOk 10 ⟨1787, 1795, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_166 :
    ltS65_boxOk 10 ⟨1795, 1803, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_167 :
    ltS65_boxOk 10 ⟨1803, 1819, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_168 :
    ltS65_boxOk 10 ⟨1819, 1835, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_169 :
    ltS65_boxOk 10 ⟨1835, 1851, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_170 :
    ltS65_boxOk 10 ⟨1851, 1867, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_171 :
    ltS65_boxOk 10 ⟨1867, 1883, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_172 :
    ltS65_boxOk 10 ⟨1883, 1899, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_173 :
    ltS65_boxOk 10 ⟨1899, 1915, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_174 :
    ltS65_boxOk 10 ⟨1915, 1931, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_175 :
    ltS65_boxOk 10 ⟨1931, 1947, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_176 :
    ltS65_boxOk 10 ⟨1947, 1963, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_177 :
    ltS65_boxOk 10 ⟨1963, 1979, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_178 :
    ltS65_boxOk 10 ⟨1979, 1995, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_179 :
    ltS65_boxOk 10 ⟨1995, 2011, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_180 :
    ltS65_boxOk 10 ⟨2011, 2027, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_181 :
    ltS65_boxOk 10 ⟨2027, 2043, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_182 :
    ltS65_boxOk 10 ⟨2043, 2059, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_183 :
    ltS65_boxOk 10 ⟨2059, 2091, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_184 :
    ltS65_boxOk 10 ⟨2091, 2123, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_185 :
    ltS65_boxOk 10 ⟨2123, 2155, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_186 :
    ltS65_boxOk 10 ⟨2155, 2187, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_187 :
    ltS65_boxOk 10 ⟨2187, 2219, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_188 :
    ltS65_boxOk 10 ⟨2219, 2251, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_189 :
    ltS65_boxOk 10 ⟨2251, 2283, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_190 :
    ltS65_boxOk 10 ⟨2283, 2315, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_191 :
    ltS65_boxOk 10 ⟨2315, 2347, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_192 :
    ltS65_boxOk 10 ⟨2347, 2379, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_193 :
    ltS65_boxOk 10 ⟨2379, 2411, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_194 :
    ltS65_boxOk 10 ⟨2411, 2443, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_195 :
    ltS65_boxOk 10 ⟨2443, 2475, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_196 :
    ltS65_boxOk 10 ⟨2475, 2507, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_197 :
    ltS65_boxOk 10 ⟨2507, 2539, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_198 :
    ltS65_boxOk 10 ⟨2539, 2603, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_199 :
    ltS65_boxOk 10 ⟨2603, 2667, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_200 :
    ltS65_boxOk 10 ⟨2667, 2731, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_201 :
    ltS65_boxOk 10 ⟨2731, 2795, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_202 :
    ltS65_boxOk 10 ⟨2795, 2859, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_203 :
    ltS65_boxOk 10 ⟨2859, 2923, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_204 :
    ltS65_boxOk 10 ⟨2923, 2987, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_205 :
    ltS65_boxOk 10 ⟨2987, 3051, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_206 :
    ltS65_boxOk 10 ⟨3051, 3115, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_207 :
    ltS65_boxOk 10 ⟨3115, 3179, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_208 :
    ltS65_boxOk 10 ⟨3179, 3243, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_209 :
    ltS65_boxOk 10 ⟨3243, 3307, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_210 :
    ltS65_boxOk 10 ⟨3307, 3371, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_211 :
    ltS65_boxOk 10 ⟨3371, 3435, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_212 :
    ltS65_boxOk 10 ⟨3435, 3563, 128, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_213 :
    ltS65_boxOk 10 ⟨3563, 3691, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_214 :
    ltS65_boxOk 10 ⟨3691, 3819, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_215 :
    ltS65_boxOk 10 ⟨3819, 3947, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_216 :
    ltS65_boxOk 10 ⟨3947, 4075, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_217 :
    ltS65_boxOk 10 ⟨4075, 4203, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_218 :
    ltS65_boxOk 10 ⟨4203, 4331, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_219 :
    ltS65_boxOk 10 ⟨4331, 4459, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_220 :
    ltS65_boxOk 10 ⟨4459, 4587, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_221 :
    ltS65_boxOk 10 ⟨4587, 4715, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_222 :
    ltS65_boxOk 10 ⟨4715, 4843, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_223 :
    ltS65_boxOk 10 ⟨4843, 4971, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_224 :
    ltS65_boxOk 10 ⟨4971, 5099, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_225 :
    ltS65_boxOk 10 ⟨5099, 5355, 128, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_226 :
    ltS65_boxOk 10 ⟨5355, 5611, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_227 :
    ltS65_boxOk 10 ⟨5611, 5867, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_228 :
    ltS65_boxOk 10 ⟨5867, 6123, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_229 :
    ltS65_boxOk 10 ⟨6123, 6379, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_230 :
    ltS65_boxOk 10 ⟨6379, 6635, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_231 :
    ltS65_boxOk 10 ⟨6635, 6891, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_232 :
    ltS65_boxOk 10 ⟨6891, 7147, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_233 :
    ltS65_boxOk 10 ⟨7147, 7403, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_234 :
    ltS65_boxOk 10 ⟨7403, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      1450 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      11 1 (ltS65_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_59 <|
  hr
private theorem ltS65_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      1567 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      1450 128 (ltS65_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_119 <|
  hr
private theorem ltS65_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      2011 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      1567 128 (ltS65_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_179 <|
  hr
private theorem ltS65_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      2011 128 ltS65_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp10_234 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      10 60 1
      11 1 ltS65_sp10_boxes = true :=
  ltS65_sp10_ok_s0 <|
  ltS65_sp10_ok_s1 <|
  ltS65_sp10_ok_s2 <|
  ltS65_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
