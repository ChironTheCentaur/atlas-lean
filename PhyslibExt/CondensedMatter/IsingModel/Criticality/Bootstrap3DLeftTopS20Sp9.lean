/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 9 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..20]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp20_0 :
    ltS20_boxOk 20 ⟨1344, 1345, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_1 :
    ltS20_boxOk 20 ⟨1345, 1346, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_2 :
    ltS20_boxOk 20 ⟨1346, 1347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_3 :
    ltS20_boxOk 20 ⟨1347, 1349, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_4 :
    ltS20_boxOk 20 ⟨1349, 1351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_5 :
    ltS20_boxOk 20 ⟨1351, 1353, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_6 :
    ltS20_boxOk 20 ⟨1353, 1355, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_7 :
    ltS20_boxOk 20 ⟨1355, 1357, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_8 :
    ltS20_boxOk 20 ⟨1357, 1359, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_9 :
    ltS20_boxOk 20 ⟨1359, 1361, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_10 :
    ltS20_boxOk 20 ⟨1361, 1363, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_11 :
    ltS20_boxOk 20 ⟨1363, 1365, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_12 :
    ltS20_boxOk 20 ⟨1365, 1367, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_13 :
    ltS20_boxOk 20 ⟨1367, 1369, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_14 :
    ltS20_boxOk 20 ⟨1369, 1371, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_15 :
    ltS20_boxOk 20 ⟨1371, 1373, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_16 :
    ltS20_boxOk 20 ⟨1373, 1377, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_17 :
    ltS20_boxOk 20 ⟨1377, 1381, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_18 :
    ltS20_boxOk 20 ⟨1381, 1385, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_19 :
    ltS20_boxOk 20 ⟨1385, 1389, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_20 :
    ltS20_boxOk 20 ⟨1389, 1393, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_21 :
    ltS20_boxOk 20 ⟨1393, 1397, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_22 :
    ltS20_boxOk 20 ⟨1397, 1401, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_23 :
    ltS20_boxOk 20 ⟨1401, 1405, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_24 :
    ltS20_boxOk 20 ⟨1405, 1409, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_25 :
    ltS20_boxOk 20 ⟨1409, 1413, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_26 :
    ltS20_boxOk 20 ⟨1413, 1417, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_27 :
    ltS20_boxOk 20 ⟨1417, 1421, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_28 :
    ltS20_boxOk 20 ⟨1421, 1425, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_29 :
    ltS20_boxOk 20 ⟨1425, 1429, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_30 :
    ltS20_boxOk 20 ⟨1429, 1433, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_31 :
    ltS20_boxOk 20 ⟨1433, 1437, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_32 :
    ltS20_boxOk 20 ⟨1437, 1441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_33 :
    ltS20_boxOk 20 ⟨1441, 1445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_34 :
    ltS20_boxOk 20 ⟨1445, 1449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_35 :
    ltS20_boxOk 20 ⟨1449, 1453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_36 :
    ltS20_boxOk 20 ⟨1453, 1457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_37 :
    ltS20_boxOk 20 ⟨1457, 1461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_38 :
    ltS20_boxOk 20 ⟨1461, 1465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_39 :
    ltS20_boxOk 20 ⟨1465, 1469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_40 :
    ltS20_boxOk 20 ⟨1469, 1473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_41 :
    ltS20_boxOk 20 ⟨1473, 1477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_42 :
    ltS20_boxOk 20 ⟨1477, 1481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_43 :
    ltS20_boxOk 20 ⟨1481, 1485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_44 :
    ltS20_boxOk 20 ⟨1485, 1489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_45 :
    ltS20_boxOk 20 ⟨1489, 1493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_46 :
    ltS20_boxOk 20 ⟨1493, 1497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_47 :
    ltS20_boxOk 20 ⟨1497, 1501, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_48 :
    ltS20_boxOk 20 ⟨1501, 1505, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_49 :
    ltS20_boxOk 20 ⟨1505, 1513, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_50 :
    ltS20_boxOk 20 ⟨1513, 1521, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_51 :
    ltS20_boxOk 20 ⟨1521, 1529, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_52 :
    ltS20_boxOk 20 ⟨1529, 1537, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_53 :
    ltS20_boxOk 20 ⟨1537, 1545, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_54 :
    ltS20_boxOk 20 ⟨1545, 1553, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_55 :
    ltS20_boxOk 20 ⟨1553, 1561, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_56 :
    ltS20_boxOk 20 ⟨1561, 1569, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_57 :
    ltS20_boxOk 20 ⟨1569, 1577, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_58 :
    ltS20_boxOk 20 ⟨1577, 1585, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_59 :
    ltS20_boxOk 20 ⟨1585, 1593, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_60 :
    ltS20_boxOk 20 ⟨1593, 1601, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_61 :
    ltS20_boxOk 20 ⟨1601, 1609, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_62 :
    ltS20_boxOk 20 ⟨1609, 1617, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_63 :
    ltS20_boxOk 20 ⟨1617, 1625, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_64 :
    ltS20_boxOk 20 ⟨1625, 1633, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_65 :
    ltS20_boxOk 20 ⟨1633, 1641, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_66 :
    ltS20_boxOk 20 ⟨1641, 1649, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_67 :
    ltS20_boxOk 20 ⟨1649, 1657, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_68 :
    ltS20_boxOk 20 ⟨1657, 1665, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_69 :
    ltS20_boxOk 20 ⟨1665, 1673, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_70 :
    ltS20_boxOk 20 ⟨1673, 1681, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_71 :
    ltS20_boxOk 20 ⟨1681, 1689, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_72 :
    ltS20_boxOk 20 ⟨1689, 1697, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_73 :
    ltS20_boxOk 20 ⟨1697, 1705, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_74 :
    ltS20_boxOk 20 ⟨1705, 1713, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_75 :
    ltS20_boxOk 20 ⟨1713, 1721, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_76 :
    ltS20_boxOk 20 ⟨1721, 1729, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_77 :
    ltS20_boxOk 20 ⟨1729, 1745, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_78 :
    ltS20_boxOk 20 ⟨1745, 1761, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_79 :
    ltS20_boxOk 20 ⟨1761, 1777, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_80 :
    ltS20_boxOk 20 ⟨1777, 1793, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_81 :
    ltS20_boxOk 20 ⟨1793, 1809, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_82 :
    ltS20_boxOk 20 ⟨1809, 1825, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_83 :
    ltS20_boxOk 20 ⟨1825, 1841, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_84 :
    ltS20_boxOk 20 ⟨1841, 1857, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_85 :
    ltS20_boxOk 20 ⟨1857, 1873, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_86 :
    ltS20_boxOk 20 ⟨1873, 1889, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_87 :
    ltS20_boxOk 20 ⟨1889, 1905, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_88 :
    ltS20_boxOk 20 ⟨1905, 1921, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_89 :
    ltS20_boxOk 20 ⟨1921, 1937, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_90 :
    ltS20_boxOk 20 ⟨1937, 1953, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_91 :
    ltS20_boxOk 20 ⟨1953, 1969, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_92 :
    ltS20_boxOk 20 ⟨1969, 1985, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_93 :
    ltS20_boxOk 20 ⟨1985, 2001, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_94 :
    ltS20_boxOk 20 ⟨2001, 2017, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_95 :
    ltS20_boxOk 20 ⟨2017, 2033, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_96 :
    ltS20_boxOk 20 ⟨2033, 2049, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_97 :
    ltS20_boxOk 20 ⟨2049, 2065, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_98 :
    ltS20_boxOk 20 ⟨2065, 2081, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_99 :
    ltS20_boxOk 20 ⟨2081, 2097, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_100 :
    ltS20_boxOk 20 ⟨2097, 2129, 64, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_101 :
    ltS20_boxOk 20 ⟨2129, 2161, 64, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_102 :
    ltS20_boxOk 20 ⟨2161, 2193, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_103 :
    ltS20_boxOk 20 ⟨2193, 2225, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_104 :
    ltS20_boxOk 20 ⟨2225, 2257, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_105 :
    ltS20_boxOk 20 ⟨2257, 2289, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_106 :
    ltS20_boxOk 20 ⟨2289, 2321, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_107 :
    ltS20_boxOk 20 ⟨2321, 2353, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_108 :
    ltS20_boxOk 20 ⟨2353, 2385, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_109 :
    ltS20_boxOk 20 ⟨2385, 2417, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_110 :
    ltS20_boxOk 20 ⟨2417, 2449, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_111 :
    ltS20_boxOk 20 ⟨2449, 2481, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_112 :
    ltS20_boxOk 20 ⟨2481, 2513, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_113 :
    ltS20_boxOk 20 ⟨2513, 2545, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_114 :
    ltS20_boxOk 20 ⟨2545, 2577, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_115 :
    ltS20_boxOk 20 ⟨2577, 2609, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_116 :
    ltS20_boxOk 20 ⟨2609, 2641, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_117 :
    ltS20_boxOk 20 ⟨2641, 2673, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_118 :
    ltS20_boxOk 20 ⟨2673, 2705, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_119 :
    ltS20_boxOk 20 ⟨2705, 2737, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_120 :
    ltS20_boxOk 20 ⟨2737, 2801, 64, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_121 :
    ltS20_boxOk 20 ⟨2801, 2865, 64, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_122 :
    ltS20_boxOk 20 ⟨2865, 2929, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_123 :
    ltS20_boxOk 20 ⟨2929, 2993, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_124 :
    ltS20_boxOk 20 ⟨2993, 3057, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_125 :
    ltS20_boxOk 20 ⟨3057, 3121, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_126 :
    ltS20_boxOk 20 ⟨3121, 3185, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_127 :
    ltS20_boxOk 20 ⟨3185, 3249, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_128 :
    ltS20_boxOk 20 ⟨3249, 3313, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_129 :
    ltS20_boxOk 20 ⟨3313, 3377, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_130 :
    ltS20_boxOk 20 ⟨3377, 3441, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_131 :
    ltS20_boxOk 20 ⟨3441, 3505, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_132 :
    ltS20_boxOk 20 ⟨3505, 3584, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp20_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      20 56 1
      1593 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      20 56 1
      21 1 (ltS20_sp20_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_59 <|
  hr
private theorem ltS20_sp20_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      20 56 1
      2737 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      20 56 1
      1593 64 (ltS20_sp20_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_119 <|
  hr
private theorem ltS20_sp20_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      20 56 1
      2737 64 ltS20_sp20_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp20_132 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      20 56 1
      21 1 ltS20_sp20_boxes = true :=
  ltS20_sp20_ok_s0 <|
  ltS20_sp20_ok_s1 <|
  ltS20_sp20_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
