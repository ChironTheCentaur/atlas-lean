/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 9 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..20]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp20_0 :
    ltS210a_boxOk 20 ⟨1344, 1345, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_1 :
    ltS210a_boxOk 20 ⟨1345, 1346, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_2 :
    ltS210a_boxOk 20 ⟨1346, 1347, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_3 :
    ltS210a_boxOk 20 ⟨1347, 1349, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_4 :
    ltS210a_boxOk 20 ⟨1349, 1351, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_5 :
    ltS210a_boxOk 20 ⟨1351, 1353, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_6 :
    ltS210a_boxOk 20 ⟨1353, 1355, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_7 :
    ltS210a_boxOk 20 ⟨1355, 1357, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_8 :
    ltS210a_boxOk 20 ⟨1357, 1359, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_9 :
    ltS210a_boxOk 20 ⟨1359, 1361, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_10 :
    ltS210a_boxOk 20 ⟨1361, 1363, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_11 :
    ltS210a_boxOk 20 ⟨1363, 1365, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_12 :
    ltS210a_boxOk 20 ⟨1365, 1367, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_13 :
    ltS210a_boxOk 20 ⟨1367, 1369, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_14 :
    ltS210a_boxOk 20 ⟨1369, 1371, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_15 :
    ltS210a_boxOk 20 ⟨1371, 1373, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_16 :
    ltS210a_boxOk 20 ⟨1373, 1377, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_17 :
    ltS210a_boxOk 20 ⟨1377, 1381, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_18 :
    ltS210a_boxOk 20 ⟨1381, 1385, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_19 :
    ltS210a_boxOk 20 ⟨1385, 1389, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_20 :
    ltS210a_boxOk 20 ⟨1389, 1393, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_21 :
    ltS210a_boxOk 20 ⟨1393, 1397, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_22 :
    ltS210a_boxOk 20 ⟨1397, 1401, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_23 :
    ltS210a_boxOk 20 ⟨1401, 1405, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_24 :
    ltS210a_boxOk 20 ⟨1405, 1409, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_25 :
    ltS210a_boxOk 20 ⟨1409, 1413, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_26 :
    ltS210a_boxOk 20 ⟨1413, 1417, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_27 :
    ltS210a_boxOk 20 ⟨1417, 1421, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_28 :
    ltS210a_boxOk 20 ⟨1421, 1425, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_29 :
    ltS210a_boxOk 20 ⟨1425, 1429, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_30 :
    ltS210a_boxOk 20 ⟨1429, 1433, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_31 :
    ltS210a_boxOk 20 ⟨1433, 1437, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_32 :
    ltS210a_boxOk 20 ⟨1437, 1441, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_33 :
    ltS210a_boxOk 20 ⟨1441, 1445, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_34 :
    ltS210a_boxOk 20 ⟨1445, 1449, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_35 :
    ltS210a_boxOk 20 ⟨1449, 1453, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_36 :
    ltS210a_boxOk 20 ⟨1453, 1457, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_37 :
    ltS210a_boxOk 20 ⟨1457, 1461, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_38 :
    ltS210a_boxOk 20 ⟨1461, 1465, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_39 :
    ltS210a_boxOk 20 ⟨1465, 1469, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_40 :
    ltS210a_boxOk 20 ⟨1469, 1473, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_41 :
    ltS210a_boxOk 20 ⟨1473, 1477, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_42 :
    ltS210a_boxOk 20 ⟨1477, 1481, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_43 :
    ltS210a_boxOk 20 ⟨1481, 1485, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_44 :
    ltS210a_boxOk 20 ⟨1485, 1489, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_45 :
    ltS210a_boxOk 20 ⟨1489, 1493, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_46 :
    ltS210a_boxOk 20 ⟨1493, 1497, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_47 :
    ltS210a_boxOk 20 ⟨1497, 1501, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_48 :
    ltS210a_boxOk 20 ⟨1501, 1505, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_49 :
    ltS210a_boxOk 20 ⟨1505, 1509, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_50 :
    ltS210a_boxOk 20 ⟨1509, 1517, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_51 :
    ltS210a_boxOk 20 ⟨1517, 1525, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_52 :
    ltS210a_boxOk 20 ⟨1525, 1533, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_53 :
    ltS210a_boxOk 20 ⟨1533, 1541, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_54 :
    ltS210a_boxOk 20 ⟨1541, 1549, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_55 :
    ltS210a_boxOk 20 ⟨1549, 1557, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_56 :
    ltS210a_boxOk 20 ⟨1557, 1565, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_57 :
    ltS210a_boxOk 20 ⟨1565, 1573, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_58 :
    ltS210a_boxOk 20 ⟨1573, 1581, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_59 :
    ltS210a_boxOk 20 ⟨1581, 1589, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_60 :
    ltS210a_boxOk 20 ⟨1589, 1597, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_61 :
    ltS210a_boxOk 20 ⟨1597, 1605, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_62 :
    ltS210a_boxOk 20 ⟨1605, 1613, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_63 :
    ltS210a_boxOk 20 ⟨1613, 1621, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_64 :
    ltS210a_boxOk 20 ⟨1621, 1629, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_65 :
    ltS210a_boxOk 20 ⟨1629, 1637, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_66 :
    ltS210a_boxOk 20 ⟨1637, 1645, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_67 :
    ltS210a_boxOk 20 ⟨1645, 1653, 64, 18, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_68 :
    ltS210a_boxOk 20 ⟨1653, 1661, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_69 :
    ltS210a_boxOk 20 ⟨1661, 1669, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_70 :
    ltS210a_boxOk 20 ⟨1669, 1677, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_71 :
    ltS210a_boxOk 20 ⟨1677, 1685, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_72 :
    ltS210a_boxOk 20 ⟨1685, 1693, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_73 :
    ltS210a_boxOk 20 ⟨1693, 1701, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_74 :
    ltS210a_boxOk 20 ⟨1701, 1709, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_75 :
    ltS210a_boxOk 20 ⟨1709, 1717, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_76 :
    ltS210a_boxOk 20 ⟨1717, 1725, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_77 :
    ltS210a_boxOk 20 ⟨1725, 1733, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_78 :
    ltS210a_boxOk 20 ⟨1733, 1749, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_79 :
    ltS210a_boxOk 20 ⟨1749, 1765, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_80 :
    ltS210a_boxOk 20 ⟨1765, 1781, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_81 :
    ltS210a_boxOk 20 ⟨1781, 1797, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_82 :
    ltS210a_boxOk 20 ⟨1797, 1813, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_83 :
    ltS210a_boxOk 20 ⟨1813, 1829, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_84 :
    ltS210a_boxOk 20 ⟨1829, 1845, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_85 :
    ltS210a_boxOk 20 ⟨1845, 1861, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_86 :
    ltS210a_boxOk 20 ⟨1861, 1877, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_87 :
    ltS210a_boxOk 20 ⟨1877, 1893, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_88 :
    ltS210a_boxOk 20 ⟨1893, 1909, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_89 :
    ltS210a_boxOk 20 ⟨1909, 1925, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_90 :
    ltS210a_boxOk 20 ⟨1925, 1941, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_91 :
    ltS210a_boxOk 20 ⟨1941, 1957, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_92 :
    ltS210a_boxOk 20 ⟨1957, 1973, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_93 :
    ltS210a_boxOk 20 ⟨1973, 1989, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_94 :
    ltS210a_boxOk 20 ⟨1989, 2005, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_95 :
    ltS210a_boxOk 20 ⟨2005, 2021, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_96 :
    ltS210a_boxOk 20 ⟨2021, 2037, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_97 :
    ltS210a_boxOk 20 ⟨2037, 2053, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_98 :
    ltS210a_boxOk 20 ⟨2053, 2069, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_99 :
    ltS210a_boxOk 20 ⟨2069, 2085, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_100 :
    ltS210a_boxOk 20 ⟨2085, 2101, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_101 :
    ltS210a_boxOk 20 ⟨2101, 2133, 64, 14, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_102 :
    ltS210a_boxOk 20 ⟨2133, 2165, 64, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_103 :
    ltS210a_boxOk 20 ⟨2165, 2197, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_104 :
    ltS210a_boxOk 20 ⟨2197, 2229, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_105 :
    ltS210a_boxOk 20 ⟨2229, 2261, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_106 :
    ltS210a_boxOk 20 ⟨2261, 2293, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_107 :
    ltS210a_boxOk 20 ⟨2293, 2325, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_108 :
    ltS210a_boxOk 20 ⟨2325, 2357, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_109 :
    ltS210a_boxOk 20 ⟨2357, 2389, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_110 :
    ltS210a_boxOk 20 ⟨2389, 2421, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_111 :
    ltS210a_boxOk 20 ⟨2421, 2453, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_112 :
    ltS210a_boxOk 20 ⟨2453, 2485, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_113 :
    ltS210a_boxOk 20 ⟨2485, 2517, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_114 :
    ltS210a_boxOk 20 ⟨2517, 2549, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_115 :
    ltS210a_boxOk 20 ⟨2549, 2581, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_116 :
    ltS210a_boxOk 20 ⟨2581, 2613, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_117 :
    ltS210a_boxOk 20 ⟨2613, 2645, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_118 :
    ltS210a_boxOk 20 ⟨2645, 2677, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_119 :
    ltS210a_boxOk 20 ⟨2677, 2709, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_120 :
    ltS210a_boxOk 20 ⟨2709, 2741, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_121 :
    ltS210a_boxOk 20 ⟨2741, 2805, 64, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_122 :
    ltS210a_boxOk 20 ⟨2805, 2869, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_123 :
    ltS210a_boxOk 20 ⟨2869, 2933, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_124 :
    ltS210a_boxOk 20 ⟨2933, 2997, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_125 :
    ltS210a_boxOk 20 ⟨2997, 3061, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_126 :
    ltS210a_boxOk 20 ⟨3061, 3125, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_127 :
    ltS210a_boxOk 20 ⟨3125, 3189, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_128 :
    ltS210a_boxOk 20 ⟨3189, 3253, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_129 :
    ltS210a_boxOk 20 ⟨3253, 3317, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_130 :
    ltS210a_boxOk 20 ⟨3317, 3381, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_131 :
    ltS210a_boxOk 20 ⟨3381, 3445, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_132 :
    ltS210a_boxOk 20 ⟨3445, 3509, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_133 :
    ltS210a_boxOk 20 ⟨3509, 3573, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_134 :
    ltS210a_boxOk 20 ⟨3573, 3637, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_135 :
    ltS210a_boxOk 20 ⟨3637, 3701, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_136 :
    ltS210a_boxOk 20 ⟨3701, 3765, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_137 :
    ltS210a_boxOk 20 ⟨3765, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp20_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      20 60 1
      1589 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      20 60 1
      21 1 (ltS210a_sp20_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_59 <|
  hr
private theorem ltS210a_sp20_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      20 60 1
      2709 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      20 60 1
      1589 64 (ltS210a_sp20_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_119 <|
  hr
private theorem ltS210a_sp20_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      20 60 1
      2709 64 ltS210a_sp20_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp20_137 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      20 60 1
      21 1 ltS210a_sp20_boxes = true :=
  ltS210a_sp20_ok_s0 <|
  ltS210a_sp20_ok_s1 <|
  ltS210a_sp20_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
