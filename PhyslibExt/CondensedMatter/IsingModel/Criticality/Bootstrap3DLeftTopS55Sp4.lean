/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS55Core

/-!
# Single Spin Chunk 4 for `[0.51450, 0.51485] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS55` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS55_sp10_0 :
    ltS55_boxOk 10 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_1 :
    ltS55_boxOk 10 ⟨2817, 2818, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_2 :
    ltS55_boxOk 10 ⟨2818, 2819, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_3 :
    ltS55_boxOk 10 ⟨2819, 2820, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_4 :
    ltS55_boxOk 10 ⟨2820, 2821, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_5 :
    ltS55_boxOk 10 ⟨2821, 2822, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_6 :
    ltS55_boxOk 10 ⟨2822, 2823, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_7 :
    ltS55_boxOk 10 ⟨2823, 2824, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_8 :
    ltS55_boxOk 10 ⟨2824, 2825, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_9 :
    ltS55_boxOk 10 ⟨2825, 2826, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_10 :
    ltS55_boxOk 10 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_11 :
    ltS55_boxOk 10 ⟨2827, 2828, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_12 :
    ltS55_boxOk 10 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_13 :
    ltS55_boxOk 10 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_14 :
    ltS55_boxOk 10 ⟨2830, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_15 :
    ltS55_boxOk 10 ⟨2831, 2832, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_16 :
    ltS55_boxOk 10 ⟨2832, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_17 :
    ltS55_boxOk 10 ⟨2833, 2834, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_18 :
    ltS55_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_19 :
    ltS55_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_20 :
    ltS55_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_21 :
    ltS55_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_22 :
    ltS55_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_23 :
    ltS55_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_24 :
    ltS55_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_25 :
    ltS55_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_26 :
    ltS55_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_27 :
    ltS55_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_28 :
    ltS55_boxOk 10 ⟨1422, 1423, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_29 :
    ltS55_boxOk 10 ⟨1423, 1424, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_30 :
    ltS55_boxOk 10 ⟨1424, 1425, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_31 :
    ltS55_boxOk 10 ⟨1425, 1426, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_32 :
    ltS55_boxOk 10 ⟨1426, 1427, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_33 :
    ltS55_boxOk 10 ⟨1427, 1428, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_34 :
    ltS55_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_35 :
    ltS55_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_36 :
    ltS55_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_37 :
    ltS55_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_38 :
    ltS55_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_39 :
    ltS55_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_40 :
    ltS55_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_41 :
    ltS55_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_42 :
    ltS55_boxOk 10 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_43 :
    ltS55_boxOk 10 ⟨1437, 1438, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_44 :
    ltS55_boxOk 10 ⟨1438, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_45 :
    ltS55_boxOk 10 ⟨1439, 1440, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_46 :
    ltS55_boxOk 10 ⟨1440, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_47 :
    ltS55_boxOk 10 ⟨1441, 1442, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_48 :
    ltS55_boxOk 10 ⟨1442, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_49 :
    ltS55_boxOk 10 ⟨1443, 1444, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_50 :
    ltS55_boxOk 10 ⟨1444, 1445, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_51 :
    ltS55_boxOk 10 ⟨1445, 1446, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_52 :
    ltS55_boxOk 10 ⟨1446, 1447, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_53 :
    ltS55_boxOk 10 ⟨1447, 1448, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_54 :
    ltS55_boxOk 10 ⟨1448, 1449, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_55 :
    ltS55_boxOk 10 ⟨1449, 1450, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_56 :
    ltS55_boxOk 10 ⟨1450, 1451, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_57 :
    ltS55_boxOk 10 ⟨1451, 1452, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_58 :
    ltS55_boxOk 10 ⟨1452, 1453, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_59 :
    ltS55_boxOk 10 ⟨1453, 1454, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_60 :
    ltS55_boxOk 10 ⟨1454, 1455, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_61 :
    ltS55_boxOk 10 ⟨1455, 1456, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_62 :
    ltS55_boxOk 10 ⟨1456, 1457, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_63 :
    ltS55_boxOk 10 ⟨1457, 1458, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_64 :
    ltS55_boxOk 10 ⟨1458, 1459, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_65 :
    ltS55_boxOk 10 ⟨1459, 1460, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_66 :
    ltS55_boxOk 10 ⟨1460, 1461, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_67 :
    ltS55_boxOk 10 ⟨1461, 1462, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_68 :
    ltS55_boxOk 10 ⟨1462, 1463, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_69 :
    ltS55_boxOk 10 ⟨1463, 1464, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_70 :
    ltS55_boxOk 10 ⟨1464, 1465, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_71 :
    ltS55_boxOk 10 ⟨1465, 1466, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_72 :
    ltS55_boxOk 10 ⟨1466, 1467, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_73 :
    ltS55_boxOk 10 ⟨1467, 1468, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_74 :
    ltS55_boxOk 10 ⟨1468, 1469, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_75 :
    ltS55_boxOk 10 ⟨1469, 1470, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_76 :
    ltS55_boxOk 10 ⟨1470, 1471, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_77 :
    ltS55_boxOk 10 ⟨1471, 1472, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_78 :
    ltS55_boxOk 10 ⟨1472, 1473, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_79 :
    ltS55_boxOk 10 ⟨1473, 1474, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_80 :
    ltS55_boxOk 10 ⟨1474, 1475, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_81 :
    ltS55_boxOk 10 ⟨1475, 1476, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_82 :
    ltS55_boxOk 10 ⟨1476, 1477, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_83 :
    ltS55_boxOk 10 ⟨1477, 1478, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_84 :
    ltS55_boxOk 10 ⟨1478, 1479, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_85 :
    ltS55_boxOk 10 ⟨1479, 1480, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_86 :
    ltS55_boxOk 10 ⟨1480, 1481, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_87 :
    ltS55_boxOk 10 ⟨1481, 1482, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_88 :
    ltS55_boxOk 10 ⟨1482, 1483, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_89 :
    ltS55_boxOk 10 ⟨1483, 1484, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_90 :
    ltS55_boxOk 10 ⟨1484, 1485, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_91 :
    ltS55_boxOk 10 ⟨1485, 1486, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_92 :
    ltS55_boxOk 10 ⟨1486, 1487, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_93 :
    ltS55_boxOk 10 ⟨1487, 1488, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_94 :
    ltS55_boxOk 10 ⟨1488, 1489, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_95 :
    ltS55_boxOk 10 ⟨1489, 1490, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_96 :
    ltS55_boxOk 10 ⟨1490, 1491, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_97 :
    ltS55_boxOk 10 ⟨1491, 1492, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_98 :
    ltS55_boxOk 10 ⟨1492, 1493, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_99 :
    ltS55_boxOk 10 ⟨1493, 1494, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_100 :
    ltS55_boxOk 10 ⟨1494, 1495, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_101 :
    ltS55_boxOk 10 ⟨1495, 1496, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_102 :
    ltS55_boxOk 10 ⟨1496, 1497, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_103 :
    ltS55_boxOk 10 ⟨1497, 1498, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_104 :
    ltS55_boxOk 10 ⟨1498, 1499, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_105 :
    ltS55_boxOk 10 ⟨1499, 1500, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_106 :
    ltS55_boxOk 10 ⟨1500, 1501, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_107 :
    ltS55_boxOk 10 ⟨1501, 1502, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_108 :
    ltS55_boxOk 10 ⟨1502, 1503, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_109 :
    ltS55_boxOk 10 ⟨1503, 1504, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_110 :
    ltS55_boxOk 10 ⟨1504, 1505, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_111 :
    ltS55_boxOk 10 ⟨1505, 1506, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_112 :
    ltS55_boxOk 10 ⟨1506, 1507, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_113 :
    ltS55_boxOk 10 ⟨1507, 1508, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_114 :
    ltS55_boxOk 10 ⟨1508, 1509, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_115 :
    ltS55_boxOk 10 ⟨1509, 1510, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_116 :
    ltS55_boxOk 10 ⟨1510, 1511, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_117 :
    ltS55_boxOk 10 ⟨1511, 1512, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_118 :
    ltS55_boxOk 10 ⟨756, 757, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_119 :
    ltS55_boxOk 10 ⟨757, 758, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_120 :
    ltS55_boxOk 10 ⟨758, 759, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_121 :
    ltS55_boxOk 10 ⟨759, 760, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_122 :
    ltS55_boxOk 10 ⟨760, 761, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_123 :
    ltS55_boxOk 10 ⟨761, 762, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_124 :
    ltS55_boxOk 10 ⟨762, 763, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_125 :
    ltS55_boxOk 10 ⟨763, 764, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_126 :
    ltS55_boxOk 10 ⟨764, 765, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_127 :
    ltS55_boxOk 10 ⟨765, 766, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_128 :
    ltS55_boxOk 10 ⟨766, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_129 :
    ltS55_boxOk 10 ⟨767, 768, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_130 :
    ltS55_boxOk 10 ⟨768, 769, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_131 :
    ltS55_boxOk 10 ⟨769, 770, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_132 :
    ltS55_boxOk 10 ⟨770, 771, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_133 :
    ltS55_boxOk 10 ⟨771, 772, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_134 :
    ltS55_boxOk 10 ⟨772, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_135 :
    ltS55_boxOk 10 ⟨773, 774, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_136 :
    ltS55_boxOk 10 ⟨774, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_137 :
    ltS55_boxOk 10 ⟨775, 776, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_138 :
    ltS55_boxOk 10 ⟨776, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_139 :
    ltS55_boxOk 10 ⟨777, 778, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_140 :
    ltS55_boxOk 10 ⟨778, 779, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_141 :
    ltS55_boxOk 10 ⟨779, 780, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_142 :
    ltS55_boxOk 10 ⟨780, 781, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_143 :
    ltS55_boxOk 10 ⟨781, 782, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_144 :
    ltS55_boxOk 10 ⟨391, 392, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_145 :
    ltS55_boxOk 10 ⟨392, 393, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_146 :
    ltS55_boxOk 10 ⟨393, 394, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_147 :
    ltS55_boxOk 10 ⟨394, 395, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_148 :
    ltS55_boxOk 10 ⟨395, 396, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_149 :
    ltS55_boxOk 10 ⟨396, 397, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_150 :
    ltS55_boxOk 10 ⟨397, 398, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_151 :
    ltS55_boxOk 10 ⟨398, 399, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_152 :
    ltS55_boxOk 10 ⟨399, 400, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_153 :
    ltS55_boxOk 10 ⟨400, 401, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_154 :
    ltS55_boxOk 10 ⟨401, 402, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_155 :
    ltS55_boxOk 10 ⟨402, 403, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_156 :
    ltS55_boxOk 10 ⟨403, 404, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_157 :
    ltS55_boxOk 10 ⟨404, 405, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_158 :
    ltS55_boxOk 10 ⟨405, 406, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_159 :
    ltS55_boxOk 10 ⟨406, 407, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_160 :
    ltS55_boxOk 10 ⟨407, 408, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_161 :
    ltS55_boxOk 10 ⟨408, 409, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_162 :
    ltS55_boxOk 10 ⟨409, 410, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_163 :
    ltS55_boxOk 10 ⟨205, 206, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_164 :
    ltS55_boxOk 10 ⟨206, 207, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_165 :
    ltS55_boxOk 10 ⟨207, 208, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_166 :
    ltS55_boxOk 10 ⟨208, 209, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_167 :
    ltS55_boxOk 10 ⟨209, 210, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_168 :
    ltS55_boxOk 10 ⟨210, 211, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_169 :
    ltS55_boxOk 10 ⟨211, 212, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_170 :
    ltS55_boxOk 10 ⟨212, 213, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_171 :
    ltS55_boxOk 10 ⟨213, 214, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_172 :
    ltS55_boxOk 10 ⟨214, 215, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_173 :
    ltS55_boxOk 10 ⟨215, 216, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_174 :
    ltS55_boxOk 10 ⟨216, 217, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_175 :
    ltS55_boxOk 10 ⟨217, 218, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_176 :
    ltS55_boxOk 10 ⟨218, 219, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_177 :
    ltS55_boxOk 10 ⟨219, 220, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_178 :
    ltS55_boxOk 10 ⟨220, 221, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_179 :
    ltS55_boxOk 10 ⟨221, 223, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_180 :
    ltS55_boxOk 10 ⟨223, 225, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_181 :
    ltS55_boxOk 10 ⟨225, 227, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_182 :
    ltS55_boxOk 10 ⟨227, 229, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_183 :
    ltS55_boxOk 10 ⟨229, 231, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_184 :
    ltS55_boxOk 10 ⟨231, 233, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_185 :
    ltS55_boxOk 10 ⟨233, 235, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_186 :
    ltS55_boxOk 10 ⟨235, 237, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_187 :
    ltS55_boxOk 10 ⟨237, 239, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_188 :
    ltS55_boxOk 10 ⟨239, 241, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_189 :
    ltS55_boxOk 10 ⟨241, 243, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_190 :
    ltS55_boxOk 10 ⟨243, 245, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_191 :
    ltS55_boxOk 10 ⟨245, 247, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_192 :
    ltS55_boxOk 10 ⟨247, 249, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_193 :
    ltS55_boxOk 10 ⟨249, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_194 :
    ltS55_boxOk 10 ⟨253, 257, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_195 :
    ltS55_boxOk 10 ⟨257, 261, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_196 :
    ltS55_boxOk 10 ⟨261, 265, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_197 :
    ltS55_boxOk 10 ⟨265, 269, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_198 :
    ltS55_boxOk 10 ⟨269, 273, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_199 :
    ltS55_boxOk 10 ⟨273, 277, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_200 :
    ltS55_boxOk 10 ⟨277, 281, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_201 :
    ltS55_boxOk 10 ⟨281, 285, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_202 :
    ltS55_boxOk 10 ⟨285, 289, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_203 :
    ltS55_boxOk 10 ⟨289, 293, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_204 :
    ltS55_boxOk 10 ⟨293, 297, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_205 :
    ltS55_boxOk 10 ⟨297, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_206 :
    ltS55_boxOk 10 ⟨305, 313, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_207 :
    ltS55_boxOk 10 ⟨313, 321, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_208 :
    ltS55_boxOk 10 ⟨321, 329, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_209 :
    ltS55_boxOk 10 ⟨329, 337, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_210 :
    ltS55_boxOk 10 ⟨337, 345, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_211 :
    ltS55_boxOk 10 ⟨345, 353, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_212 :
    ltS55_boxOk 10 ⟨353, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_213 :
    ltS55_boxOk 10 ⟨361, 369, 16, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_214 :
    ltS55_boxOk 10 ⟨369, 377, 16, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_215 :
    ltS55_boxOk 10 ⟨377, 385, 16, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_216 :
    ltS55_boxOk 10 ⟨385, 393, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_217 :
    ltS55_boxOk 10 ⟨393, 409, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_218 :
    ltS55_boxOk 10 ⟨409, 425, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_219 :
    ltS55_boxOk 10 ⟨425, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_220 :
    ltS55_boxOk 10 ⟨441, 457, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_221 :
    ltS55_boxOk 10 ⟨457, 473, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_222 :
    ltS55_boxOk 10 ⟨473, 489, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_223 :
    ltS55_boxOk 10 ⟨489, 505, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_224 :
    ltS55_boxOk 10 ⟨505, 521, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_225 :
    ltS55_boxOk 10 ⟨521, 537, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_226 :
    ltS55_boxOk 10 ⟨537, 553, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_227 :
    ltS55_boxOk 10 ⟨553, 569, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_228 :
    ltS55_boxOk 10 ⟨569, 601, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_229 :
    ltS55_boxOk 10 ⟨601, 633, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_230 :
    ltS55_boxOk 10 ⟨633, 665, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_231 :
    ltS55_boxOk 10 ⟨665, 697, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_232 :
    ltS55_boxOk 10 ⟨697, 729, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_233 :
    ltS55_boxOk 10 ⟨729, 761, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_234 :
    ltS55_boxOk 10 ⟨761, 793, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_235 :
    ltS55_boxOk 10 ⟨793, 825, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_236 :
    ltS55_boxOk 10 ⟨825, 857, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_237 :
    ltS55_boxOk 10 ⟨857, 889, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_238 :
    ltS55_boxOk 10 ⟨889, 921, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_239 :
    ltS55_boxOk 10 ⟨921, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      1454 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      11 1 (ltS55_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_59 <|
  hr
private theorem ltS55_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      758 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      1454 128 (ltS55_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_119 <|
  hr
private theorem ltS55_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      223 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      758 64 (ltS55_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_179 <|
  hr
private theorem ltS55_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      223 16 ltS55_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp10_239 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS55_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      10 60 1
      11 1 ltS55_sp10_boxes = true :=
  ltS55_sp10_ok_s0 <|
  ltS55_sp10_ok_s1 <|
  ltS55_sp10_ok_s2 <|
  ltS55_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
