/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS53Core

/-!
# Single Spin Chunk 4 for `[0.5135, 0.5140] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS53` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS53_sp10_0 :
    ltS53_boxOk 10 ⟨2816, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_1 :
    ltS53_boxOk 10 ⟨2817, 2818, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_2 :
    ltS53_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_3 :
    ltS53_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_4 :
    ltS53_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_5 :
    ltS53_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_6 :
    ltS53_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_7 :
    ltS53_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_8 :
    ltS53_boxOk 10 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_9 :
    ltS53_boxOk 10 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_10 :
    ltS53_boxOk 10 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_11 :
    ltS53_boxOk 10 ⟨2827, 2828, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_12 :
    ltS53_boxOk 10 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_13 :
    ltS53_boxOk 10 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_14 :
    ltS53_boxOk 10 ⟨1415, 1416, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_15 :
    ltS53_boxOk 10 ⟨1416, 1417, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_16 :
    ltS53_boxOk 10 ⟨1417, 1418, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_17 :
    ltS53_boxOk 10 ⟨1418, 1419, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_18 :
    ltS53_boxOk 10 ⟨1419, 1420, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_19 :
    ltS53_boxOk 10 ⟨1420, 1421, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_20 :
    ltS53_boxOk 10 ⟨1421, 1422, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_21 :
    ltS53_boxOk 10 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_22 :
    ltS53_boxOk 10 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_23 :
    ltS53_boxOk 10 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_24 :
    ltS53_boxOk 10 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_25 :
    ltS53_boxOk 10 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_26 :
    ltS53_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_27 :
    ltS53_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_28 :
    ltS53_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_29 :
    ltS53_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_30 :
    ltS53_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_31 :
    ltS53_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_32 :
    ltS53_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_33 :
    ltS53_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_34 :
    ltS53_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_35 :
    ltS53_boxOk 10 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_36 :
    ltS53_boxOk 10 ⟨1437, 1438, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_37 :
    ltS53_boxOk 10 ⟨1438, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_38 :
    ltS53_boxOk 10 ⟨1439, 1440, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_39 :
    ltS53_boxOk 10 ⟨1440, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_40 :
    ltS53_boxOk 10 ⟨1441, 1442, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_41 :
    ltS53_boxOk 10 ⟨1442, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_42 :
    ltS53_boxOk 10 ⟨1443, 1444, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_43 :
    ltS53_boxOk 10 ⟨1444, 1445, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_44 :
    ltS53_boxOk 10 ⟨1445, 1446, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_45 :
    ltS53_boxOk 10 ⟨1446, 1447, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_46 :
    ltS53_boxOk 10 ⟨1447, 1448, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_47 :
    ltS53_boxOk 10 ⟨1448, 1449, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_48 :
    ltS53_boxOk 10 ⟨1449, 1450, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_49 :
    ltS53_boxOk 10 ⟨1450, 1451, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_50 :
    ltS53_boxOk 10 ⟨1451, 1452, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_51 :
    ltS53_boxOk 10 ⟨1452, 1453, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_52 :
    ltS53_boxOk 10 ⟨1453, 1454, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_53 :
    ltS53_boxOk 10 ⟨1454, 1455, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_54 :
    ltS53_boxOk 10 ⟨1455, 1456, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_55 :
    ltS53_boxOk 10 ⟨1456, 1457, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_56 :
    ltS53_boxOk 10 ⟨1457, 1458, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_57 :
    ltS53_boxOk 10 ⟨1458, 1459, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_58 :
    ltS53_boxOk 10 ⟨1459, 1460, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_59 :
    ltS53_boxOk 10 ⟨1460, 1461, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_60 :
    ltS53_boxOk 10 ⟨1461, 1462, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_61 :
    ltS53_boxOk 10 ⟨1462, 1463, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_62 :
    ltS53_boxOk 10 ⟨1463, 1464, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_63 :
    ltS53_boxOk 10 ⟨1464, 1465, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_64 :
    ltS53_boxOk 10 ⟨1465, 1466, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_65 :
    ltS53_boxOk 10 ⟨1466, 1467, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_66 :
    ltS53_boxOk 10 ⟨1467, 1468, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_67 :
    ltS53_boxOk 10 ⟨1468, 1469, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_68 :
    ltS53_boxOk 10 ⟨1469, 1470, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_69 :
    ltS53_boxOk 10 ⟨1470, 1471, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_70 :
    ltS53_boxOk 10 ⟨1471, 1472, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_71 :
    ltS53_boxOk 10 ⟨1472, 1473, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_72 :
    ltS53_boxOk 10 ⟨1473, 1474, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_73 :
    ltS53_boxOk 10 ⟨1474, 1475, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_74 :
    ltS53_boxOk 10 ⟨1475, 1476, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_75 :
    ltS53_boxOk 10 ⟨1476, 1477, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_76 :
    ltS53_boxOk 10 ⟨1477, 1478, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_77 :
    ltS53_boxOk 10 ⟨1478, 1479, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_78 :
    ltS53_boxOk 10 ⟨1479, 1480, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_79 :
    ltS53_boxOk 10 ⟨1480, 1481, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_80 :
    ltS53_boxOk 10 ⟨1481, 1482, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_81 :
    ltS53_boxOk 10 ⟨1482, 1483, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_82 :
    ltS53_boxOk 10 ⟨1483, 1484, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_83 :
    ltS53_boxOk 10 ⟨1484, 1485, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_84 :
    ltS53_boxOk 10 ⟨1485, 1486, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_85 :
    ltS53_boxOk 10 ⟨1486, 1487, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_86 :
    ltS53_boxOk 10 ⟨1487, 1488, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_87 :
    ltS53_boxOk 10 ⟨1488, 1489, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_88 :
    ltS53_boxOk 10 ⟨1489, 1490, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_89 :
    ltS53_boxOk 10 ⟨1490, 1491, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_90 :
    ltS53_boxOk 10 ⟨1491, 1492, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_91 :
    ltS53_boxOk 10 ⟨746, 747, 64, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_92 :
    ltS53_boxOk 10 ⟨747, 748, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_93 :
    ltS53_boxOk 10 ⟨748, 749, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_94 :
    ltS53_boxOk 10 ⟨749, 750, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_95 :
    ltS53_boxOk 10 ⟨750, 751, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_96 :
    ltS53_boxOk 10 ⟨751, 752, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_97 :
    ltS53_boxOk 10 ⟨752, 753, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_98 :
    ltS53_boxOk 10 ⟨753, 754, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_99 :
    ltS53_boxOk 10 ⟨754, 755, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_100 :
    ltS53_boxOk 10 ⟨755, 756, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_101 :
    ltS53_boxOk 10 ⟨756, 757, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_102 :
    ltS53_boxOk 10 ⟨757, 758, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_103 :
    ltS53_boxOk 10 ⟨758, 759, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_104 :
    ltS53_boxOk 10 ⟨759, 760, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_105 :
    ltS53_boxOk 10 ⟨760, 761, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_106 :
    ltS53_boxOk 10 ⟨761, 762, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_107 :
    ltS53_boxOk 10 ⟨762, 763, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_108 :
    ltS53_boxOk 10 ⟨763, 764, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_109 :
    ltS53_boxOk 10 ⟨764, 765, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_110 :
    ltS53_boxOk 10 ⟨765, 766, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_111 :
    ltS53_boxOk 10 ⟨766, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_112 :
    ltS53_boxOk 10 ⟨767, 768, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_113 :
    ltS53_boxOk 10 ⟨768, 769, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_114 :
    ltS53_boxOk 10 ⟨769, 770, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_115 :
    ltS53_boxOk 10 ⟨770, 771, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_116 :
    ltS53_boxOk 10 ⟨771, 772, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_117 :
    ltS53_boxOk 10 ⟨772, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_118 :
    ltS53_boxOk 10 ⟨773, 774, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_119 :
    ltS53_boxOk 10 ⟨774, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_120 :
    ltS53_boxOk 10 ⟨775, 776, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_121 :
    ltS53_boxOk 10 ⟨776, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_122 :
    ltS53_boxOk 10 ⟨777, 778, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_123 :
    ltS53_boxOk 10 ⟨778, 779, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_124 :
    ltS53_boxOk 10 ⟨779, 780, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_125 :
    ltS53_boxOk 10 ⟨390, 391, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_126 :
    ltS53_boxOk 10 ⟨391, 392, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_127 :
    ltS53_boxOk 10 ⟨392, 393, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_128 :
    ltS53_boxOk 10 ⟨393, 394, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_129 :
    ltS53_boxOk 10 ⟨394, 395, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_130 :
    ltS53_boxOk 10 ⟨395, 396, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_131 :
    ltS53_boxOk 10 ⟨396, 397, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_132 :
    ltS53_boxOk 10 ⟨397, 398, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_133 :
    ltS53_boxOk 10 ⟨398, 399, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_134 :
    ltS53_boxOk 10 ⟨399, 400, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_135 :
    ltS53_boxOk 10 ⟨400, 401, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_136 :
    ltS53_boxOk 10 ⟨401, 402, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_137 :
    ltS53_boxOk 10 ⟨402, 403, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_138 :
    ltS53_boxOk 10 ⟨403, 404, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_139 :
    ltS53_boxOk 10 ⟨404, 405, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_140 :
    ltS53_boxOk 10 ⟨405, 406, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_141 :
    ltS53_boxOk 10 ⟨406, 407, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_142 :
    ltS53_boxOk 10 ⟨407, 408, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_143 :
    ltS53_boxOk 10 ⟨408, 409, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_144 :
    ltS53_boxOk 10 ⟨409, 411, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_145 :
    ltS53_boxOk 10 ⟨411, 413, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_146 :
    ltS53_boxOk 10 ⟨413, 415, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_147 :
    ltS53_boxOk 10 ⟨415, 417, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_148 :
    ltS53_boxOk 10 ⟨417, 419, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_149 :
    ltS53_boxOk 10 ⟨419, 421, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_150 :
    ltS53_boxOk 10 ⟨421, 423, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_151 :
    ltS53_boxOk 10 ⟨423, 425, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_152 :
    ltS53_boxOk 10 ⟨425, 427, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_153 :
    ltS53_boxOk 10 ⟨427, 429, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_154 :
    ltS53_boxOk 10 ⟨429, 431, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_155 :
    ltS53_boxOk 10 ⟨431, 433, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_156 :
    ltS53_boxOk 10 ⟨433, 435, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_157 :
    ltS53_boxOk 10 ⟨435, 437, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_158 :
    ltS53_boxOk 10 ⟨437, 439, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_159 :
    ltS53_boxOk 10 ⟨439, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_160 :
    ltS53_boxOk 10 ⟨441, 445, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_161 :
    ltS53_boxOk 10 ⟨445, 449, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_162 :
    ltS53_boxOk 10 ⟨449, 453, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_163 :
    ltS53_boxOk 10 ⟨453, 457, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_164 :
    ltS53_boxOk 10 ⟨457, 461, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_165 :
    ltS53_boxOk 10 ⟨461, 465, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_166 :
    ltS53_boxOk 10 ⟨465, 469, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_167 :
    ltS53_boxOk 10 ⟨469, 473, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_168 :
    ltS53_boxOk 10 ⟨473, 477, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_169 :
    ltS53_boxOk 10 ⟨477, 481, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_170 :
    ltS53_boxOk 10 ⟨481, 485, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_171 :
    ltS53_boxOk 10 ⟨485, 489, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_172 :
    ltS53_boxOk 10 ⟨489, 493, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_173 :
    ltS53_boxOk 10 ⟨493, 497, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_174 :
    ltS53_boxOk 10 ⟨497, 505, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_175 :
    ltS53_boxOk 10 ⟨505, 513, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_176 :
    ltS53_boxOk 10 ⟨513, 521, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_177 :
    ltS53_boxOk 10 ⟨521, 529, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_178 :
    ltS53_boxOk 10 ⟨529, 537, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_179 :
    ltS53_boxOk 10 ⟨537, 545, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_180 :
    ltS53_boxOk 10 ⟨545, 553, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_181 :
    ltS53_boxOk 10 ⟨553, 561, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_182 :
    ltS53_boxOk 10 ⟨561, 569, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_183 :
    ltS53_boxOk 10 ⟨569, 577, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_184 :
    ltS53_boxOk 10 ⟨577, 585, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_185 :
    ltS53_boxOk 10 ⟨585, 593, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_186 :
    ltS53_boxOk 10 ⟨593, 601, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_187 :
    ltS53_boxOk 10 ⟨601, 617, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_188 :
    ltS53_boxOk 10 ⟨617, 633, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_189 :
    ltS53_boxOk 10 ⟨633, 649, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_190 :
    ltS53_boxOk 10 ⟨649, 665, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_191 :
    ltS53_boxOk 10 ⟨665, 681, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_192 :
    ltS53_boxOk 10 ⟨681, 697, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_193 :
    ltS53_boxOk 10 ⟨697, 713, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_194 :
    ltS53_boxOk 10 ⟨713, 729, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_195 :
    ltS53_boxOk 10 ⟨729, 745, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_196 :
    ltS53_boxOk 10 ⟨745, 761, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_197 :
    ltS53_boxOk 10 ⟨761, 777, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_198 :
    ltS53_boxOk 10 ⟨777, 809, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_199 :
    ltS53_boxOk 10 ⟨809, 841, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_200 :
    ltS53_boxOk 10 ⟨841, 873, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_201 :
    ltS53_boxOk 10 ⟨873, 905, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_202 :
    ltS53_boxOk 10 ⟨905, 937, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_203 :
    ltS53_boxOk 10 ⟨937, 969, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_204 :
    ltS53_boxOk 10 ⟨969, 1001, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_205 :
    ltS53_boxOk 10 ⟨1001, 1033, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_206 :
    ltS53_boxOk 10 ⟨1033, 1065, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_207 :
    ltS53_boxOk 10 ⟨1065, 1097, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_208 :
    ltS53_boxOk 10 ⟨1097, 1129, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_209 :
    ltS53_boxOk 10 ⟨1129, 1193, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_210 :
    ltS53_boxOk 10 ⟨1193, 1257, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_211 :
    ltS53_boxOk 10 ⟨1257, 1321, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_212 :
    ltS53_boxOk 10 ⟨1321, 1385, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_213 :
    ltS53_boxOk 10 ⟨1385, 1449, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_214 :
    ltS53_boxOk 10 ⟨1449, 1513, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_215 :
    ltS53_boxOk 10 ⟨1513, 1577, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_216 :
    ltS53_boxOk 10 ⟨1577, 1641, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_217 :
    ltS53_boxOk 10 ⟨1641, 1705, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_218 :
    ltS53_boxOk 10 ⟨1705, 1769, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_219 :
    ltS53_boxOk 10 ⟨1769, 1833, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_220 :
    ltS53_boxOk 10 ⟨1833, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      1461 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      11 1 (ltS53_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_59 <|
  hr
private theorem ltS53_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      775 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      1461 128 (ltS53_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_119 <|
  hr
private theorem ltS53_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      545 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      775 64 (ltS53_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_179 <|
  hr
private theorem ltS53_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      545 32 ltS53_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp10_220 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS53_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      10 60 1
      11 1 ltS53_sp10_boxes = true :=
  ltS53_sp10_ok_s0 <|
  ltS53_sp10_ok_s1 <|
  ltS53_sp10_ok_s2 <|
  ltS53_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
