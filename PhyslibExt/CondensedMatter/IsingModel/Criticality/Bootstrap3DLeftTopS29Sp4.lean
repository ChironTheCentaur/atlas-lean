/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS29Core

/-!
# Single Spin Chunk 4 for `[0.505850, 0.505940] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS29` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS29_sp10_0 :
    ltS29_boxOk 10 ⟨5632, 5633, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_1 :
    ltS29_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_2 :
    ltS29_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_3 :
    ltS29_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_4 :
    ltS29_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_5 :
    ltS29_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_6 :
    ltS29_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_7 :
    ltS29_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_8 :
    ltS29_boxOk 10 ⟨5640, 5641, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_9 :
    ltS29_boxOk 10 ⟨5641, 5642, 512, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_10 :
    ltS29_boxOk 10 ⟨11284, 11285, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_11 :
    ltS29_boxOk 10 ⟨11285, 11286, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_12 :
    ltS29_boxOk 10 ⟨11286, 11287, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_13 :
    ltS29_boxOk 10 ⟨11287, 11288, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_14 :
    ltS29_boxOk 10 ⟨11288, 11289, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_15 :
    ltS29_boxOk 10 ⟨11289, 11290, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_16 :
    ltS29_boxOk 10 ⟨11290, 11291, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_17 :
    ltS29_boxOk 10 ⟨11291, 11292, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_18 :
    ltS29_boxOk 10 ⟨11292, 11293, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_19 :
    ltS29_boxOk 10 ⟨11293, 11294, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_20 :
    ltS29_boxOk 10 ⟨11294, 11295, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_21 :
    ltS29_boxOk 10 ⟨11295, 11296, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_22 :
    ltS29_boxOk 10 ⟨11296, 11297, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_23 :
    ltS29_boxOk 10 ⟨11297, 11298, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_24 :
    ltS29_boxOk 10 ⟨11298, 11299, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_25 :
    ltS29_boxOk 10 ⟨11299, 11300, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_26 :
    ltS29_boxOk 10 ⟨11300, 11301, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_27 :
    ltS29_boxOk 10 ⟨11301, 11302, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_28 :
    ltS29_boxOk 10 ⟨11302, 11303, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_29 :
    ltS29_boxOk 10 ⟨11303, 11304, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_30 :
    ltS29_boxOk 10 ⟨5652, 5653, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_31 :
    ltS29_boxOk 10 ⟨5653, 5654, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_32 :
    ltS29_boxOk 10 ⟨5654, 5655, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_33 :
    ltS29_boxOk 10 ⟨5655, 5656, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_34 :
    ltS29_boxOk 10 ⟨5656, 5657, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_35 :
    ltS29_boxOk 10 ⟨5657, 5658, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_36 :
    ltS29_boxOk 10 ⟨5658, 5659, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_37 :
    ltS29_boxOk 10 ⟨5659, 5660, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_38 :
    ltS29_boxOk 10 ⟨5660, 5661, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_39 :
    ltS29_boxOk 10 ⟨5661, 5662, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_40 :
    ltS29_boxOk 10 ⟨5662, 5663, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_41 :
    ltS29_boxOk 10 ⟨5663, 5664, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_42 :
    ltS29_boxOk 10 ⟨2832, 2833, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_43 :
    ltS29_boxOk 10 ⟨2833, 2834, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_44 :
    ltS29_boxOk 10 ⟨2834, 2835, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_45 :
    ltS29_boxOk 10 ⟨2835, 2836, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_46 :
    ltS29_boxOk 10 ⟨2836, 2837, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_47 :
    ltS29_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_48 :
    ltS29_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_49 :
    ltS29_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_50 :
    ltS29_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_51 :
    ltS29_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_52 :
    ltS29_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_53 :
    ltS29_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_54 :
    ltS29_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_55 :
    ltS29_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_56 :
    ltS29_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_57 :
    ltS29_boxOk 10 ⟨2847, 2848, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_58 :
    ltS29_boxOk 10 ⟨2848, 2849, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_59 :
    ltS29_boxOk 10 ⟨2849, 2850, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_60 :
    ltS29_boxOk 10 ⟨1425, 1426, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_61 :
    ltS29_boxOk 10 ⟨1426, 1427, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_62 :
    ltS29_boxOk 10 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_63 :
    ltS29_boxOk 10 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_64 :
    ltS29_boxOk 10 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_65 :
    ltS29_boxOk 10 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_66 :
    ltS29_boxOk 10 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_67 :
    ltS29_boxOk 10 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_68 :
    ltS29_boxOk 10 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_69 :
    ltS29_boxOk 10 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_70 :
    ltS29_boxOk 10 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_71 :
    ltS29_boxOk 10 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_72 :
    ltS29_boxOk 10 ⟨1437, 1438, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_73 :
    ltS29_boxOk 10 ⟨1438, 1439, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_74 :
    ltS29_boxOk 10 ⟨1439, 1440, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_75 :
    ltS29_boxOk 10 ⟨1440, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_76 :
    ltS29_boxOk 10 ⟨1441, 1442, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_77 :
    ltS29_boxOk 10 ⟨1442, 1443, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_78 :
    ltS29_boxOk 10 ⟨1443, 1444, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_79 :
    ltS29_boxOk 10 ⟨1444, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_80 :
    ltS29_boxOk 10 ⟨1445, 1446, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_81 :
    ltS29_boxOk 10 ⟨1446, 1447, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_82 :
    ltS29_boxOk 10 ⟨1447, 1448, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_83 :
    ltS29_boxOk 10 ⟨1448, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_84 :
    ltS29_boxOk 10 ⟨1449, 1450, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_85 :
    ltS29_boxOk 10 ⟨1450, 1451, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_86 :
    ltS29_boxOk 10 ⟨1451, 1452, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_87 :
    ltS29_boxOk 10 ⟨1452, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_88 :
    ltS29_boxOk 10 ⟨1453, 1454, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_89 :
    ltS29_boxOk 10 ⟨1454, 1455, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_90 :
    ltS29_boxOk 10 ⟨1455, 1456, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_91 :
    ltS29_boxOk 10 ⟨1456, 1457, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_92 :
    ltS29_boxOk 10 ⟨1457, 1459, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_93 :
    ltS29_boxOk 10 ⟨1459, 1461, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_94 :
    ltS29_boxOk 10 ⟨1461, 1463, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_95 :
    ltS29_boxOk 10 ⟨1463, 1465, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_96 :
    ltS29_boxOk 10 ⟨1465, 1467, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_97 :
    ltS29_boxOk 10 ⟨1467, 1469, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_98 :
    ltS29_boxOk 10 ⟨1469, 1471, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_99 :
    ltS29_boxOk 10 ⟨1471, 1473, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_100 :
    ltS29_boxOk 10 ⟨1473, 1475, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_101 :
    ltS29_boxOk 10 ⟨1475, 1477, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_102 :
    ltS29_boxOk 10 ⟨1477, 1479, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_103 :
    ltS29_boxOk 10 ⟨1479, 1481, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_104 :
    ltS29_boxOk 10 ⟨1481, 1483, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_105 :
    ltS29_boxOk 10 ⟨1483, 1485, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_106 :
    ltS29_boxOk 10 ⟨1485, 1487, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_107 :
    ltS29_boxOk 10 ⟨1487, 1489, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_108 :
    ltS29_boxOk 10 ⟨1489, 1491, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_109 :
    ltS29_boxOk 10 ⟨1491, 1493, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_110 :
    ltS29_boxOk 10 ⟨1493, 1495, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_111 :
    ltS29_boxOk 10 ⟨1495, 1497, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_112 :
    ltS29_boxOk 10 ⟨1497, 1499, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_113 :
    ltS29_boxOk 10 ⟨1499, 1501, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_114 :
    ltS29_boxOk 10 ⟨1501, 1503, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_115 :
    ltS29_boxOk 10 ⟨1503, 1505, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_116 :
    ltS29_boxOk 10 ⟨1505, 1507, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_117 :
    ltS29_boxOk 10 ⟨1507, 1509, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_118 :
    ltS29_boxOk 10 ⟨1509, 1511, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_119 :
    ltS29_boxOk 10 ⟨1511, 1513, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_120 :
    ltS29_boxOk 10 ⟨1513, 1515, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_121 :
    ltS29_boxOk 10 ⟨1515, 1517, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_122 :
    ltS29_boxOk 10 ⟨1517, 1519, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_123 :
    ltS29_boxOk 10 ⟨1519, 1521, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_124 :
    ltS29_boxOk 10 ⟨1521, 1523, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_125 :
    ltS29_boxOk 10 ⟨1523, 1525, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_126 :
    ltS29_boxOk 10 ⟨1525, 1527, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_127 :
    ltS29_boxOk 10 ⟨1527, 1529, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_128 :
    ltS29_boxOk 10 ⟨1529, 1531, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_129 :
    ltS29_boxOk 10 ⟨1531, 1533, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_130 :
    ltS29_boxOk 10 ⟨1533, 1535, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_131 :
    ltS29_boxOk 10 ⟨1535, 1537, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_132 :
    ltS29_boxOk 10 ⟨1537, 1539, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_133 :
    ltS29_boxOk 10 ⟨1539, 1541, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_134 :
    ltS29_boxOk 10 ⟨1541, 1543, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_135 :
    ltS29_boxOk 10 ⟨1543, 1545, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_136 :
    ltS29_boxOk 10 ⟨1545, 1547, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_137 :
    ltS29_boxOk 10 ⟨1547, 1549, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_138 :
    ltS29_boxOk 10 ⟨1549, 1551, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_139 :
    ltS29_boxOk 10 ⟨1551, 1553, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_140 :
    ltS29_boxOk 10 ⟨1553, 1555, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_141 :
    ltS29_boxOk 10 ⟨1555, 1557, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_142 :
    ltS29_boxOk 10 ⟨1557, 1559, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_143 :
    ltS29_boxOk 10 ⟨1559, 1561, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_144 :
    ltS29_boxOk 10 ⟨1561, 1563, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_145 :
    ltS29_boxOk 10 ⟨1563, 1565, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_146 :
    ltS29_boxOk 10 ⟨1565, 1567, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_147 :
    ltS29_boxOk 10 ⟨1567, 1569, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_148 :
    ltS29_boxOk 10 ⟨1569, 1571, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_149 :
    ltS29_boxOk 10 ⟨1571, 1573, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_150 :
    ltS29_boxOk 10 ⟨1573, 1575, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_151 :
    ltS29_boxOk 10 ⟨1575, 1577, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_152 :
    ltS29_boxOk 10 ⟨1577, 1579, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_153 :
    ltS29_boxOk 10 ⟨1579, 1581, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_154 :
    ltS29_boxOk 10 ⟨1581, 1583, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_155 :
    ltS29_boxOk 10 ⟨1583, 1585, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_156 :
    ltS29_boxOk 10 ⟨1585, 1587, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_157 :
    ltS29_boxOk 10 ⟨1587, 1589, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_158 :
    ltS29_boxOk 10 ⟨1589, 1591, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_159 :
    ltS29_boxOk 10 ⟨1591, 1593, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_160 :
    ltS29_boxOk 10 ⟨1593, 1595, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_161 :
    ltS29_boxOk 10 ⟨1595, 1597, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_162 :
    ltS29_boxOk 10 ⟨1597, 1599, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_163 :
    ltS29_boxOk 10 ⟨1599, 1601, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_164 :
    ltS29_boxOk 10 ⟨1601, 1603, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_165 :
    ltS29_boxOk 10 ⟨1603, 1605, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_166 :
    ltS29_boxOk 10 ⟨1605, 1607, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_167 :
    ltS29_boxOk 10 ⟨1607, 1609, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_168 :
    ltS29_boxOk 10 ⟨1609, 1611, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_169 :
    ltS29_boxOk 10 ⟨1611, 1613, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_170 :
    ltS29_boxOk 10 ⟨1613, 1615, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_171 :
    ltS29_boxOk 10 ⟨1615, 1617, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_172 :
    ltS29_boxOk 10 ⟨1617, 1619, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_173 :
    ltS29_boxOk 10 ⟨1619, 1621, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_174 :
    ltS29_boxOk 10 ⟨1621, 1623, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_175 :
    ltS29_boxOk 10 ⟨1623, 1627, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_176 :
    ltS29_boxOk 10 ⟨1627, 1631, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_177 :
    ltS29_boxOk 10 ⟨1631, 1635, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_178 :
    ltS29_boxOk 10 ⟨1635, 1639, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_179 :
    ltS29_boxOk 10 ⟨1639, 1643, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_180 :
    ltS29_boxOk 10 ⟨1643, 1647, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_181 :
    ltS29_boxOk 10 ⟨1647, 1651, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_182 :
    ltS29_boxOk 10 ⟨1651, 1655, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_183 :
    ltS29_boxOk 10 ⟨1655, 1659, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_184 :
    ltS29_boxOk 10 ⟨1659, 1663, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_185 :
    ltS29_boxOk 10 ⟨1663, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_186 :
    ltS29_boxOk 10 ⟨1667, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_187 :
    ltS29_boxOk 10 ⟨1671, 1675, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_188 :
    ltS29_boxOk 10 ⟨1675, 1679, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_189 :
    ltS29_boxOk 10 ⟨1679, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_190 :
    ltS29_boxOk 10 ⟨1683, 1687, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_191 :
    ltS29_boxOk 10 ⟨1687, 1691, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_192 :
    ltS29_boxOk 10 ⟨1691, 1695, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_193 :
    ltS29_boxOk 10 ⟨1695, 1699, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_194 :
    ltS29_boxOk 10 ⟨1699, 1703, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_195 :
    ltS29_boxOk 10 ⟨1703, 1707, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_196 :
    ltS29_boxOk 10 ⟨1707, 1711, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_197 :
    ltS29_boxOk 10 ⟨1711, 1715, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_198 :
    ltS29_boxOk 10 ⟨1715, 1719, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_199 :
    ltS29_boxOk 10 ⟨1719, 1723, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_200 :
    ltS29_boxOk 10 ⟨1723, 1727, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_201 :
    ltS29_boxOk 10 ⟨1727, 1731, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_202 :
    ltS29_boxOk 10 ⟨1731, 1735, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_203 :
    ltS29_boxOk 10 ⟨1735, 1739, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_204 :
    ltS29_boxOk 10 ⟨1739, 1743, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_205 :
    ltS29_boxOk 10 ⟨1743, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_206 :
    ltS29_boxOk 10 ⟨1747, 1751, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_207 :
    ltS29_boxOk 10 ⟨1751, 1755, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_208 :
    ltS29_boxOk 10 ⟨1755, 1759, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_209 :
    ltS29_boxOk 10 ⟨1759, 1763, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_210 :
    ltS29_boxOk 10 ⟨1763, 1767, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_211 :
    ltS29_boxOk 10 ⟨1767, 1771, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_212 :
    ltS29_boxOk 10 ⟨1771, 1775, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_213 :
    ltS29_boxOk 10 ⟨1775, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_214 :
    ltS29_boxOk 10 ⟨1779, 1787, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_215 :
    ltS29_boxOk 10 ⟨1787, 1795, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_216 :
    ltS29_boxOk 10 ⟨1795, 1803, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_217 :
    ltS29_boxOk 10 ⟨1803, 1811, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_218 :
    ltS29_boxOk 10 ⟨1811, 1819, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_219 :
    ltS29_boxOk 10 ⟨1819, 1827, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_220 :
    ltS29_boxOk 10 ⟨1827, 1835, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_221 :
    ltS29_boxOk 10 ⟨1835, 1843, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_222 :
    ltS29_boxOk 10 ⟨1843, 1851, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_223 :
    ltS29_boxOk 10 ⟨1851, 1859, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_224 :
    ltS29_boxOk 10 ⟨1859, 1867, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_225 :
    ltS29_boxOk 10 ⟨1867, 1875, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_226 :
    ltS29_boxOk 10 ⟨1875, 1883, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_227 :
    ltS29_boxOk 10 ⟨1883, 1891, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_228 :
    ltS29_boxOk 10 ⟨1891, 1899, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_229 :
    ltS29_boxOk 10 ⟨1899, 1907, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_230 :
    ltS29_boxOk 10 ⟨1907, 1915, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_231 :
    ltS29_boxOk 10 ⟨1915, 1923, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_232 :
    ltS29_boxOk 10 ⟨1923, 1931, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_233 :
    ltS29_boxOk 10 ⟨1931, 1939, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_234 :
    ltS29_boxOk 10 ⟨1939, 1947, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_235 :
    ltS29_boxOk 10 ⟨1947, 1955, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_236 :
    ltS29_boxOk 10 ⟨1955, 1963, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_237 :
    ltS29_boxOk 10 ⟨1963, 1971, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_238 :
    ltS29_boxOk 10 ⟨1971, 1979, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_239 :
    ltS29_boxOk 10 ⟨1979, 1987, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_240 :
    ltS29_boxOk 10 ⟨1987, 1995, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_241 :
    ltS29_boxOk 10 ⟨1995, 2003, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_242 :
    ltS29_boxOk 10 ⟨2003, 2011, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_243 :
    ltS29_boxOk 10 ⟨2011, 2019, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_244 :
    ltS29_boxOk 10 ⟨2019, 2027, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_245 :
    ltS29_boxOk 10 ⟨2027, 2035, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_246 :
    ltS29_boxOk 10 ⟨2035, 2051, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_247 :
    ltS29_boxOk 10 ⟨2051, 2067, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_248 :
    ltS29_boxOk 10 ⟨2067, 2083, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_249 :
    ltS29_boxOk 10 ⟨2083, 2099, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_250 :
    ltS29_boxOk 10 ⟨2099, 2115, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_251 :
    ltS29_boxOk 10 ⟨2115, 2131, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_252 :
    ltS29_boxOk 10 ⟨2131, 2147, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_253 :
    ltS29_boxOk 10 ⟨2147, 2163, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_254 :
    ltS29_boxOk 10 ⟨2163, 2179, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_255 :
    ltS29_boxOk 10 ⟨2179, 2195, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_256 :
    ltS29_boxOk 10 ⟨2195, 2211, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_257 :
    ltS29_boxOk 10 ⟨2211, 2227, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_258 :
    ltS29_boxOk 10 ⟨2227, 2243, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_259 :
    ltS29_boxOk 10 ⟨2243, 2259, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_260 :
    ltS29_boxOk 10 ⟨2259, 2275, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_261 :
    ltS29_boxOk 10 ⟨2275, 2291, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_262 :
    ltS29_boxOk 10 ⟨2291, 2307, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_263 :
    ltS29_boxOk 10 ⟨2307, 2323, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_264 :
    ltS29_boxOk 10 ⟨2323, 2339, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_265 :
    ltS29_boxOk 10 ⟨2339, 2355, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_266 :
    ltS29_boxOk 10 ⟨2355, 2371, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_267 :
    ltS29_boxOk 10 ⟨2371, 2387, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_268 :
    ltS29_boxOk 10 ⟨2387, 2403, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_269 :
    ltS29_boxOk 10 ⟨2403, 2419, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_270 :
    ltS29_boxOk 10 ⟨2419, 2435, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_271 :
    ltS29_boxOk 10 ⟨2435, 2451, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_272 :
    ltS29_boxOk 10 ⟨2451, 2467, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_273 :
    ltS29_boxOk 10 ⟨2467, 2483, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_274 :
    ltS29_boxOk 10 ⟨2483, 2515, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_275 :
    ltS29_boxOk 10 ⟨2515, 2547, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_276 :
    ltS29_boxOk 10 ⟨2547, 2579, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_277 :
    ltS29_boxOk 10 ⟨2579, 2611, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_278 :
    ltS29_boxOk 10 ⟨2611, 2643, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_279 :
    ltS29_boxOk 10 ⟨2643, 2675, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_280 :
    ltS29_boxOk 10 ⟨2675, 2707, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_281 :
    ltS29_boxOk 10 ⟨2707, 2739, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_282 :
    ltS29_boxOk 10 ⟨2739, 2771, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_283 :
    ltS29_boxOk 10 ⟨2771, 2803, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_284 :
    ltS29_boxOk 10 ⟨2803, 2835, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_285 :
    ltS29_boxOk 10 ⟨2835, 2867, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_286 :
    ltS29_boxOk 10 ⟨2867, 2899, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_287 :
    ltS29_boxOk 10 ⟨2899, 2931, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_288 :
    ltS29_boxOk 10 ⟨2931, 2963, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_289 :
    ltS29_boxOk 10 ⟨2963, 2995, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_290 :
    ltS29_boxOk 10 ⟨2995, 3027, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_291 :
    ltS29_boxOk 10 ⟨3027, 3059, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_292 :
    ltS29_boxOk 10 ⟨3059, 3091, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_293 :
    ltS29_boxOk 10 ⟨3091, 3123, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_294 :
    ltS29_boxOk 10 ⟨3123, 3155, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_295 :
    ltS29_boxOk 10 ⟨3155, 3187, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_296 :
    ltS29_boxOk 10 ⟨3187, 3219, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_297 :
    ltS29_boxOk 10 ⟨3219, 3251, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_298 :
    ltS29_boxOk 10 ⟨3251, 3315, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_299 :
    ltS29_boxOk 10 ⟨3315, 3379, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_300 :
    ltS29_boxOk 10 ⟨3379, 3443, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_301 :
    ltS29_boxOk 10 ⟨3443, 3507, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_302 :
    ltS29_boxOk 10 ⟨3507, 3571, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_303 :
    ltS29_boxOk 10 ⟨3571, 3635, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_304 :
    ltS29_boxOk 10 ⟨3635, 3699, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_305 :
    ltS29_boxOk 10 ⟨3699, 3763, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_306 :
    ltS29_boxOk 10 ⟨3763, 3827, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_307 :
    ltS29_boxOk 10 ⟨3827, 3891, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_308 :
    ltS29_boxOk 10 ⟨3891, 3955, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_309 :
    ltS29_boxOk 10 ⟨3955, 4019, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_310 :
    ltS29_boxOk 10 ⟨4019, 4083, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_311 :
    ltS29_boxOk 10 ⟨4083, 4147, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_312 :
    ltS29_boxOk 10 ⟨4147, 4211, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_313 :
    ltS29_boxOk 10 ⟨4211, 4275, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_314 :
    ltS29_boxOk 10 ⟨4275, 4339, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_315 :
    ltS29_boxOk 10 ⟨4339, 4403, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_316 :
    ltS29_boxOk 10 ⟨4403, 4467, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_317 :
    ltS29_boxOk 10 ⟨4467, 4531, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_318 :
    ltS29_boxOk 10 ⟨4531, 4595, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_319 :
    ltS29_boxOk 10 ⟨4595, 4723, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_320 :
    ltS29_boxOk 10 ⟨4723, 4851, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_321 :
    ltS29_boxOk 10 ⟨4851, 4979, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_322 :
    ltS29_boxOk 10 ⟨4979, 5107, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_323 :
    ltS29_boxOk 10 ⟨5107, 5235, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_324 :
    ltS29_boxOk 10 ⟨5235, 5363, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_325 :
    ltS29_boxOk 10 ⟨5363, 5491, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_326 :
    ltS29_boxOk 10 ⟨5491, 5619, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_327 :
    ltS29_boxOk 10 ⟨5619, 5747, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_328 :
    ltS29_boxOk 10 ⟨5747, 5875, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_329 :
    ltS29_boxOk 10 ⟨5875, 6003, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_330 :
    ltS29_boxOk 10 ⟨6003, 6131, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_331 :
    ltS29_boxOk 10 ⟨6131, 6259, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_332 :
    ltS29_boxOk 10 ⟨6259, 6387, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_333 :
    ltS29_boxOk 10 ⟨6387, 6515, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_334 :
    ltS29_boxOk 10 ⟨6515, 6643, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_335 :
    ltS29_boxOk 10 ⟨6643, 6771, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_336 :
    ltS29_boxOk 10 ⟨6771, 6899, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_337 :
    ltS29_boxOk 10 ⟨6899, 7027, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_338 :
    ltS29_boxOk 10 ⟨7027, 7155, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_339 :
    ltS29_boxOk 10 ⟨7155, 7411, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_340 :
    ltS29_boxOk 10 ⟨7411, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      2850 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      11 1 (ltS29_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_59 <|
  hr
private theorem ltS29_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      1513 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      2850 256 (ltS29_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_119 <|
  hr
private theorem ltS29_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      1643 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      1513 128 (ltS29_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_179 <|
  hr
private theorem ltS29_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      1987 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      1643 128 (ltS29_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_239 <|
  hr
private theorem ltS29_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      3379 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      1987 128 (ltS29_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_299 <|
  hr
private theorem ltS29_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      3379 128 ltS29_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp10_340 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS29_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      10 60 1
      11 1 ltS29_sp10_boxes = true :=
  ltS29_sp10_ok_s0 <|
  ltS29_sp10_ok_s1 <|
  ltS29_sp10_ok_s2 <|
  ltS29_sp10_ok_s3 <|
  ltS29_sp10_ok_s4 <|
  ltS29_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
