/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS00Core

/-!
# Mixed Even Chunk 2 for `[0.517,0.5177]x[1.3915,1.392]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b5bs_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_00_ev4_0 :
    b5bs_00_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_1 :
    b5bs_00_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_2 :
    b5bs_00_evBoxOk 4 ⟨1283, 1285, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_3 :
    b5bs_00_evBoxOk 4 ⟨1285, 1289, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_4 :
    b5bs_00_evBoxOk 4 ⟨1289, 1293, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_5 :
    b5bs_00_evBoxOk 4 ⟨1293, 1297, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_6 :
    b5bs_00_evBoxOk 4 ⟨1297, 1301, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_7 :
    b5bs_00_evBoxOk 4 ⟨1301, 1305, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_8 :
    b5bs_00_evBoxOk 4 ⟨1305, 1309, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_9 :
    b5bs_00_evBoxOk 4 ⟨1309, 1313, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_10 :
    b5bs_00_evBoxOk 4 ⟨1313, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_11 :
    b5bs_00_evBoxOk 4 ⟨1317, 1321, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_12 :
    b5bs_00_evBoxOk 4 ⟨1321, 1325, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_13 :
    b5bs_00_evBoxOk 4 ⟨1325, 1329, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_14 :
    b5bs_00_evBoxOk 4 ⟨1329, 1333, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_15 :
    b5bs_00_evBoxOk 4 ⟨1333, 1337, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_16 :
    b5bs_00_evBoxOk 4 ⟨1337, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_17 :
    b5bs_00_evBoxOk 4 ⟨1339, 1341, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_18 :
    b5bs_00_evBoxOk 4 ⟨1341, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_19 :
    b5bs_00_evBoxOk 4 ⟨1343, 1345, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_20 :
    b5bs_00_evBoxOk 4 ⟨1345, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_21 :
    b5bs_00_evBoxOk 4 ⟨1347, 1349, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_22 :
    b5bs_00_evBoxOk 4 ⟨1349, 1351, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_23 :
    b5bs_00_evBoxOk 4 ⟨1351, 1353, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_24 :
    b5bs_00_evBoxOk 4 ⟨1353, 1355, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_25 :
    b5bs_00_evBoxOk 4 ⟨1355, 1357, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_26 :
    b5bs_00_evBoxOk 4 ⟨1357, 1359, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_27 :
    b5bs_00_evBoxOk 4 ⟨1359, 1361, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_28 :
    b5bs_00_evBoxOk 4 ⟨1361, 1363, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_29 :
    b5bs_00_evBoxOk 4 ⟨1363, 1365, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_30 :
    b5bs_00_evBoxOk 4 ⟨1365, 1367, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_31 :
    b5bs_00_evBoxOk 4 ⟨1367, 1369, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_32 :
    b5bs_00_evBoxOk 4 ⟨1369, 1371, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_33 :
    b5bs_00_evBoxOk 4 ⟨1371, 1373, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_34 :
    b5bs_00_evBoxOk 4 ⟨1373, 1375, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_35 :
    b5bs_00_evBoxOk 4 ⟨1375, 1377, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_36 :
    b5bs_00_evBoxOk 4 ⟨1377, 1379, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_37 :
    b5bs_00_evBoxOk 4 ⟨1379, 1381, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_38 :
    b5bs_00_evBoxOk 4 ⟨1381, 1383, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_39 :
    b5bs_00_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_40 :
    b5bs_00_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_41 :
    b5bs_00_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_42 :
    b5bs_00_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_43 :
    b5bs_00_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_44 :
    b5bs_00_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_45 :
    b5bs_00_evBoxOk 4 ⟨1395, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_46 :
    b5bs_00_evBoxOk 4 ⟨1397, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_47 :
    b5bs_00_evBoxOk 4 ⟨1399, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_48 :
    b5bs_00_evBoxOk 4 ⟨1401, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_49 :
    b5bs_00_evBoxOk 4 ⟨1403, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_50 :
    b5bs_00_evBoxOk 4 ⟨1405, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_51 :
    b5bs_00_evBoxOk 4 ⟨1407, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_52 :
    b5bs_00_evBoxOk 4 ⟨1409, 1413, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_53 :
    b5bs_00_evBoxOk 4 ⟨1413, 1417, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_54 :
    b5bs_00_evBoxOk 4 ⟨1417, 1421, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_55 :
    b5bs_00_evBoxOk 4 ⟨1421, 1425, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_56 :
    b5bs_00_evBoxOk 4 ⟨1425, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_57 :
    b5bs_00_evBoxOk 4 ⟨1429, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_58 :
    b5bs_00_evBoxOk 4 ⟨1433, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_59 :
    b5bs_00_evBoxOk 4 ⟨1437, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_60 :
    b5bs_00_evBoxOk 4 ⟨1441, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_61 :
    b5bs_00_evBoxOk 4 ⟨1445, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_62 :
    b5bs_00_evBoxOk 4 ⟨1449, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_63 :
    b5bs_00_evBoxOk 4 ⟨1453, 1457, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_64 :
    b5bs_00_evBoxOk 4 ⟨1457, 1461, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_65 :
    b5bs_00_evBoxOk 4 ⟨1461, 1465, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_66 :
    b5bs_00_evBoxOk 4 ⟨1465, 1469, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_67 :
    b5bs_00_evBoxOk 4 ⟨1469, 1473, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_68 :
    b5bs_00_evBoxOk 4 ⟨1473, 1477, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_69 :
    b5bs_00_evBoxOk 4 ⟨1477, 1481, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_70 :
    b5bs_00_evBoxOk 4 ⟨1481, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_71 :
    b5bs_00_evBoxOk 4 ⟨1485, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_72 :
    b5bs_00_evBoxOk 4 ⟨1489, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_73 :
    b5bs_00_evBoxOk 4 ⟨1493, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_74 :
    b5bs_00_evBoxOk 4 ⟨1497, 1501, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_75 :
    b5bs_00_evBoxOk 4 ⟨1501, 1505, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_76 :
    b5bs_00_evBoxOk 4 ⟨1505, 1509, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_77 :
    b5bs_00_evBoxOk 4 ⟨1509, 1513, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_78 :
    b5bs_00_evBoxOk 4 ⟨1513, 1517, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_79 :
    b5bs_00_evBoxOk 4 ⟨1517, 1521, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_80 :
    b5bs_00_evBoxOk 4 ⟨1521, 1525, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_81 :
    b5bs_00_evBoxOk 4 ⟨1525, 1529, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_82 :
    b5bs_00_evBoxOk 4 ⟨1529, 1533, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_83 :
    b5bs_00_evBoxOk 4 ⟨1533, 1537, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_84 :
    b5bs_00_evBoxOk 4 ⟨1537, 1541, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_85 :
    b5bs_00_evBoxOk 4 ⟨1541, 1545, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_86 :
    b5bs_00_evBoxOk 4 ⟨1545, 1553, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_87 :
    b5bs_00_evBoxOk 4 ⟨1553, 1561, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_88 :
    b5bs_00_evBoxOk 4 ⟨1561, 1569, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_89 :
    b5bs_00_evBoxOk 4 ⟨1569, 1577, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_90 :
    b5bs_00_evBoxOk 4 ⟨1577, 1585, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_91 :
    b5bs_00_evBoxOk 4 ⟨1585, 1593, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_92 :
    b5bs_00_evBoxOk 4 ⟨1593, 1601, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_93 :
    b5bs_00_evBoxOk 4 ⟨1601, 1609, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_94 :
    b5bs_00_evBoxOk 4 ⟨1609, 1617, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_95 :
    b5bs_00_evBoxOk 4 ⟨1617, 1625, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_96 :
    b5bs_00_evBoxOk 4 ⟨1625, 1633, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_97 :
    b5bs_00_evBoxOk 4 ⟨1633, 1641, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_98 :
    b5bs_00_evBoxOk 4 ⟨1641, 1649, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_99 :
    b5bs_00_evBoxOk 4 ⟨1649, 1657, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_100 :
    b5bs_00_evBoxOk 4 ⟨1657, 1665, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_101 :
    b5bs_00_evBoxOk 4 ⟨1665, 1673, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_102 :
    b5bs_00_evBoxOk 4 ⟨1673, 1681, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_103 :
    b5bs_00_evBoxOk 4 ⟨1681, 1689, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_104 :
    b5bs_00_evBoxOk 4 ⟨1689, 1697, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_105 :
    b5bs_00_evBoxOk 4 ⟨1697, 1705, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_106 :
    b5bs_00_evBoxOk 4 ⟨1705, 1713, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_107 :
    b5bs_00_evBoxOk 4 ⟨1713, 1721, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_108 :
    b5bs_00_evBoxOk 4 ⟨1721, 1729, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_109 :
    b5bs_00_evBoxOk 4 ⟨1729, 1737, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_110 :
    b5bs_00_evBoxOk 4 ⟨1737, 1745, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_111 :
    b5bs_00_evBoxOk 4 ⟨1745, 1753, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_112 :
    b5bs_00_evBoxOk 4 ⟨1753, 1761, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_113 :
    b5bs_00_evBoxOk 4 ⟨1761, 1769, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_114 :
    b5bs_00_evBoxOk 4 ⟨1769, 1773, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_115 :
    b5bs_00_evBoxOk 4 ⟨1773, 1777, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_116 :
    b5bs_00_evBoxOk 4 ⟨1777, 1781, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_117 :
    b5bs_00_evBoxOk 4 ⟨1781, 1785, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_118 :
    b5bs_00_evBoxOk 4 ⟨1785, 1789, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_119 :
    b5bs_00_evBoxOk 4 ⟨1789, 1793, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_120 :
    b5bs_00_evBoxOk 4 ⟨1793, 1797, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_121 :
    b5bs_00_evBoxOk 4 ⟨1797, 1801, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_122 :
    b5bs_00_evBoxOk 4 ⟨1801, 1805, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_123 :
    b5bs_00_evBoxOk 4 ⟨1805, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_124 :
    b5bs_00_evBoxOk 4 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_125 :
    b5bs_00_evBoxOk 4 ⟨1813, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_126 :
    b5bs_00_evBoxOk 4 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_127 :
    b5bs_00_evBoxOk 4 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_128 :
    b5bs_00_evBoxOk 4 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_129 :
    b5bs_00_evBoxOk 4 ⟨1829, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_130 :
    b5bs_00_evBoxOk 4 ⟨1833, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_131 :
    b5bs_00_evBoxOk 4 ⟨1837, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_132 :
    b5bs_00_evBoxOk 4 ⟨1841, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_133 :
    b5bs_00_evBoxOk 4 ⟨1845, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_134 :
    b5bs_00_evBoxOk 4 ⟨1849, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_135 :
    b5bs_00_evBoxOk 4 ⟨1853, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_136 :
    b5bs_00_evBoxOk 4 ⟨1857, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_137 :
    b5bs_00_evBoxOk 4 ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_138 :
    b5bs_00_evBoxOk 4 ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_139 :
    b5bs_00_evBoxOk 4 ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_140 :
    b5bs_00_evBoxOk 4 ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_141 :
    b5bs_00_evBoxOk 4 ⟨1877, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_142 :
    b5bs_00_evBoxOk 4 ⟨1881, 1885, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_143 :
    b5bs_00_evBoxOk 4 ⟨1885, 1889, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_144 :
    b5bs_00_evBoxOk 4 ⟨1889, 1893, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_145 :
    b5bs_00_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_146 :
    b5bs_00_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_147 :
    b5bs_00_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_148 :
    b5bs_00_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_149 :
    b5bs_00_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_150 :
    b5bs_00_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_151 :
    b5bs_00_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_152 :
    b5bs_00_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_153 :
    b5bs_00_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_154 :
    b5bs_00_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_155 :
    b5bs_00_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_156 :
    b5bs_00_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_157 :
    b5bs_00_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_158 :
    b5bs_00_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_159 :
    b5bs_00_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_160 :
    b5bs_00_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_161 :
    b5bs_00_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_162 :
    b5bs_00_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_163 :
    b5bs_00_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_164 :
    b5bs_00_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_165 :
    b5bs_00_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_166 :
    b5bs_00_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_167 :
    b5bs_00_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_168 :
    b5bs_00_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_169 :
    b5bs_00_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_170 :
    b5bs_00_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_171 :
    b5bs_00_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_172 :
    b5bs_00_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_173 :
    b5bs_00_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_174 :
    b5bs_00_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_175 :
    b5bs_00_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_176 :
    b5bs_00_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_177 :
    b5bs_00_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_178 :
    b5bs_00_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_179 :
    b5bs_00_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_180 :
    b5bs_00_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_181 :
    b5bs_00_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_182 :
    b5bs_00_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_183 :
    b5bs_00_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_184 :
    b5bs_00_evBoxOk 4 ⟨1971, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_185 :
    b5bs_00_evBoxOk 4 ⟨1973, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_186 :
    b5bs_00_evBoxOk 4 ⟨1975, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_187 :
    b5bs_00_evBoxOk 4 ⟨1977, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_188 :
    b5bs_00_evBoxOk 4 ⟨1979, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_189 :
    b5bs_00_evBoxOk 4 ⟨1981, 1985, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_190 :
    b5bs_00_evBoxOk 4 ⟨1985, 1989, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_191 :
    b5bs_00_evBoxOk 4 ⟨1989, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_192 :
    b5bs_00_evBoxOk 4 ⟨1993, 1997, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_193 :
    b5bs_00_evBoxOk 4 ⟨1997, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_194 :
    b5bs_00_evBoxOk 4 ⟨2001, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_195 :
    b5bs_00_evBoxOk 4 ⟨2005, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_196 :
    b5bs_00_evBoxOk 4 ⟨2009, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_197 :
    b5bs_00_evBoxOk 4 ⟨2013, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_198 :
    b5bs_00_evBoxOk 4 ⟨2017, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_199 :
    b5bs_00_evBoxOk 4 ⟨2021, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_200 :
    b5bs_00_evBoxOk 4 ⟨2025, 2029, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_201 :
    b5bs_00_evBoxOk 4 ⟨2029, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_202 :
    b5bs_00_evBoxOk 4 ⟨2033, 2037, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_203 :
    b5bs_00_evBoxOk 4 ⟨2037, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_204 :
    b5bs_00_evBoxOk 4 ⟨2041, 2045, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_205 :
    b5bs_00_evBoxOk 4 ⟨2045, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_206 :
    b5bs_00_evBoxOk 4 ⟨2049, 2053, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_207 :
    b5bs_00_evBoxOk 4 ⟨2053, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_208 :
    b5bs_00_evBoxOk 4 ⟨2057, 2061, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_209 :
    b5bs_00_evBoxOk 4 ⟨2061, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_210 :
    b5bs_00_evBoxOk 4 ⟨2065, 2069, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_211 :
    b5bs_00_evBoxOk 4 ⟨2069, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_212 :
    b5bs_00_evBoxOk 4 ⟨2073, 2077, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_213 :
    b5bs_00_evBoxOk 4 ⟨2077, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_214 :
    b5bs_00_evBoxOk 4 ⟨2081, 2085, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_215 :
    b5bs_00_evBoxOk 4 ⟨2085, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_216 :
    b5bs_00_evBoxOk 4 ⟨2089, 2093, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_217 :
    b5bs_00_evBoxOk 4 ⟨2093, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_218 :
    b5bs_00_evBoxOk 4 ⟨2097, 2101, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_219 :
    b5bs_00_evBoxOk 4 ⟨2101, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_220 :
    b5bs_00_evBoxOk 4 ⟨2105, 2109, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_221 :
    b5bs_00_evBoxOk 4 ⟨2109, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_222 :
    b5bs_00_evBoxOk 4 ⟨2113, 2121, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_223 :
    b5bs_00_evBoxOk 4 ⟨2121, 2129, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_224 :
    b5bs_00_evBoxOk 4 ⟨2129, 2137, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_225 :
    b5bs_00_evBoxOk 4 ⟨2137, 2145, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_226 :
    b5bs_00_evBoxOk 4 ⟨2145, 2153, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_227 :
    b5bs_00_evBoxOk 4 ⟨2153, 2161, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_228 :
    b5bs_00_evBoxOk 4 ⟨2161, 2169, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_229 :
    b5bs_00_evBoxOk 4 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_230 :
    b5bs_00_evBoxOk 4 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_231 :
    b5bs_00_evBoxOk 4 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_232 :
    b5bs_00_evBoxOk 4 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_233 :
    b5bs_00_evBoxOk 4 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_234 :
    b5bs_00_evBoxOk 4 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_235 :
    b5bs_00_evBoxOk 4 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_236 :
    b5bs_00_evBoxOk 4 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_237 :
    b5bs_00_evBoxOk 4 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_238 :
    b5bs_00_evBoxOk 4 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_239 :
    b5bs_00_evBoxOk 4 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_240 :
    b5bs_00_evBoxOk 4 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_241 :
    b5bs_00_evBoxOk 4 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_242 :
    b5bs_00_evBoxOk 4 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_243 :
    b5bs_00_evBoxOk 4 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_244 :
    b5bs_00_evBoxOk 4 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_245 :
    b5bs_00_evBoxOk 4 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_246 :
    b5bs_00_evBoxOk 4 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_247 :
    b5bs_00_evBoxOk 4 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_248 :
    b5bs_00_evBoxOk 4 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_249 :
    b5bs_00_evBoxOk 4 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_250 :
    b5bs_00_evBoxOk 4 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_251 :
    b5bs_00_evBoxOk 4 ⟨2345, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_252 :
    b5bs_00_evBoxOk 4 ⟨2353, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_253 :
    b5bs_00_evBoxOk 4 ⟨2361, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_254 :
    b5bs_00_evBoxOk 4 ⟨2369, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_255 :
    b5bs_00_evBoxOk 4 ⟨2377, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_256 :
    b5bs_00_evBoxOk 4 ⟨2385, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_257 :
    b5bs_00_evBoxOk 4 ⟨2393, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_258 :
    b5bs_00_evBoxOk 4 ⟨2401, 2409, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_259 :
    b5bs_00_evBoxOk 4 ⟨2409, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_260 :
    b5bs_00_evBoxOk 4 ⟨2417, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_261 :
    b5bs_00_evBoxOk 4 ⟨2425, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_262 :
    b5bs_00_evBoxOk 4 ⟨2433, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_263 :
    b5bs_00_evBoxOk 4 ⟨2441, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_264 :
    b5bs_00_evBoxOk 4 ⟨2449, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_265 :
    b5bs_00_evBoxOk 4 ⟨2457, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_266 :
    b5bs_00_evBoxOk 4 ⟨2465, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_267 :
    b5bs_00_evBoxOk 4 ⟨2473, 2481, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_268 :
    b5bs_00_evBoxOk 4 ⟨2481, 2489, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_269 :
    b5bs_00_evBoxOk 4 ⟨2489, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_270 :
    b5bs_00_evBoxOk 4 ⟨2497, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_271 :
    b5bs_00_evBoxOk 4 ⟨2505, 2513, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_272 :
    b5bs_00_evBoxOk 4 ⟨2513, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_273 :
    b5bs_00_evBoxOk 4 ⟨2521, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_274 :
    b5bs_00_evBoxOk 4 ⟨2529, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_275 :
    b5bs_00_evBoxOk 4 ⟨2537, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_276 :
    b5bs_00_evBoxOk 4 ⟨2545, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_277 :
    b5bs_00_evBoxOk 4 ⟨2553, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_278 :
    b5bs_00_evBoxOk 4 ⟨2561, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_279 :
    b5bs_00_evBoxOk 4 ⟨2569, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_280 :
    b5bs_00_evBoxOk 4 ⟨2577, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_281 :
    b5bs_00_evBoxOk 4 ⟨2585, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_282 :
    b5bs_00_evBoxOk 4 ⟨2593, 2601, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_283 :
    b5bs_00_evBoxOk 4 ⟨2601, 2609, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_284 :
    b5bs_00_evBoxOk 4 ⟨2609, 2617, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_285 :
    b5bs_00_evBoxOk 4 ⟨2617, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_286 :
    b5bs_00_evBoxOk 4 ⟨2625, 2633, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_287 :
    b5bs_00_evBoxOk 4 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_288 :
    b5bs_00_evBoxOk 4 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_289 :
    b5bs_00_evBoxOk 4 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_290 :
    b5bs_00_evBoxOk 4 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_291 :
    b5bs_00_evBoxOk 4 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_292 :
    b5bs_00_evBoxOk 4 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_293 :
    b5bs_00_evBoxOk 4 ⟨2657, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_294 :
    b5bs_00_evBoxOk 4 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_295 :
    b5bs_00_evBoxOk 4 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_296 :
    b5bs_00_evBoxOk 4 ⟨2669, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_297 :
    b5bs_00_evBoxOk 4 ⟨2673, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_298 :
    b5bs_00_evBoxOk 4 ⟨2677, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_299 :
    b5bs_00_evBoxOk 4 ⟨2681, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_300 :
    b5bs_00_evBoxOk 4 ⟨2685, 2689, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_301 :
    b5bs_00_evBoxOk 4 ⟨2689, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_302 :
    b5bs_00_evBoxOk 4 ⟨2693, 2697, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_303 :
    b5bs_00_evBoxOk 4 ⟨2697, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_304 :
    b5bs_00_evBoxOk 4 ⟨2701, 2705, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_305 :
    b5bs_00_evBoxOk 4 ⟨2705, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_306 :
    b5bs_00_evBoxOk 4 ⟨2709, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_307 :
    b5bs_00_evBoxOk 4 ⟨2713, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_308 :
    b5bs_00_evBoxOk 4 ⟨2717, 2725, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_309 :
    b5bs_00_evBoxOk 4 ⟨2725, 2733, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_310 :
    b5bs_00_evBoxOk 4 ⟨2733, 2741, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_311 :
    b5bs_00_evBoxOk 4 ⟨2741, 2749, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_312 :
    b5bs_00_evBoxOk 4 ⟨2749, 2757, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_313 :
    b5bs_00_evBoxOk 4 ⟨2757, 2765, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_314 :
    b5bs_00_evBoxOk 4 ⟨2765, 2773, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_315 :
    b5bs_00_evBoxOk 4 ⟨2773, 2781, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_316 :
    b5bs_00_evBoxOk 4 ⟨2781, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_317 :
    b5bs_00_evBoxOk 4 ⟨2789, 2797, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_318 :
    b5bs_00_evBoxOk 4 ⟨2797, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_319 :
    b5bs_00_evBoxOk 4 ⟨2805, 2813, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_320 :
    b5bs_00_evBoxOk 4 ⟨2813, 2821, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_321 :
    b5bs_00_evBoxOk 4 ⟨2821, 2829, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_322 :
    b5bs_00_evBoxOk 4 ⟨2829, 2837, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_323 :
    b5bs_00_evBoxOk 4 ⟨2837, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_324 :
    b5bs_00_evBoxOk 4 ⟨2845, 2853, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_325 :
    b5bs_00_evBoxOk 4 ⟨2853, 2861, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_326 :
    b5bs_00_evBoxOk 4 ⟨2861, 2869, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_327 :
    b5bs_00_evBoxOk 4 ⟨2869, 2877, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_328 :
    b5bs_00_evBoxOk 4 ⟨2877, 2885, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_329 :
    b5bs_00_evBoxOk 4 ⟨2885, 2893, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_330 :
    b5bs_00_evBoxOk 4 ⟨2893, 2901, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_331 :
    b5bs_00_evBoxOk 4 ⟨2901, 2909, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_332 :
    b5bs_00_evBoxOk 4 ⟨2909, 2925, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_333 :
    b5bs_00_evBoxOk 4 ⟨2925, 2941, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_334 :
    b5bs_00_evBoxOk 4 ⟨2941, 2957, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_335 :
    b5bs_00_evBoxOk 4 ⟨2957, 2973, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_336 :
    b5bs_00_evBoxOk 4 ⟨2973, 2989, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_337 :
    b5bs_00_evBoxOk 4 ⟨2989, 3005, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_338 :
    b5bs_00_evBoxOk 4 ⟨3005, 3021, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_339 :
    b5bs_00_evBoxOk 4 ⟨3021, 3037, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_340 :
    b5bs_00_evBoxOk 4 ⟨3037, 3053, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_341 :
    b5bs_00_evBoxOk 4 ⟨3053, 3069, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_342 :
    b5bs_00_evBoxOk 4 ⟨3069, 3085, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_343 :
    b5bs_00_evBoxOk 4 ⟨3085, 3101, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_344 :
    b5bs_00_evBoxOk 4 ⟨3101, 3117, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_345 :
    b5bs_00_evBoxOk 4 ⟨3117, 3133, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_346 :
    b5bs_00_evBoxOk 4 ⟨3133, 3149, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_347 :
    b5bs_00_evBoxOk 4 ⟨3149, 3165, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_348 :
    b5bs_00_evBoxOk 4 ⟨3165, 3181, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_349 :
    b5bs_00_evBoxOk 4 ⟨3181, 3197, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_350 :
    b5bs_00_evBoxOk 4 ⟨3197, 3213, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_351 :
    b5bs_00_evBoxOk 4 ⟨3213, 3245, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_352 :
    b5bs_00_evBoxOk 4 ⟨3245, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_353 :
    b5bs_00_evBoxOk 4 ⟨3277, 3309, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_354 :
    b5bs_00_evBoxOk 4 ⟨3309, 3341, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_355 :
    b5bs_00_evBoxOk 4 ⟨3341, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_356 :
    b5bs_00_evBoxOk 4 ⟨3373, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_357 :
    b5bs_00_evBoxOk 4 ⟨3405, 3437, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_358 :
    b5bs_00_evBoxOk 4 ⟨3437, 3469, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_359 :
    b5bs_00_evBoxOk 4 ⟨3469, 3501, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_360 :
    b5bs_00_evBoxOk 4 ⟨3501, 3533, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_361 :
    b5bs_00_evBoxOk 4 ⟨3533, 3565, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_362 :
    b5bs_00_evBoxOk 4 ⟨3565, 3597, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_363 :
    b5bs_00_evBoxOk 4 ⟨3597, 3629, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_364 :
    b5bs_00_evBoxOk 4 ⟨3629, 3661, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_365 :
    b5bs_00_evBoxOk 4 ⟨3661, 3693, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_366 :
    b5bs_00_evBoxOk 4 ⟨3693, 3725, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_367 :
    b5bs_00_evBoxOk 4 ⟨3725, 3757, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_368 :
    b5bs_00_evBoxOk 4 ⟨3757, 3789, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_369 :
    b5bs_00_evBoxOk 4 ⟨3789, 3821, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_370 :
    b5bs_00_evBoxOk 4 ⟨3821, 3885, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_371 :
    b5bs_00_evBoxOk 4 ⟨3885, 3949, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_372 :
    b5bs_00_evBoxOk 4 ⟨3949, 4013, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_373 :
    b5bs_00_evBoxOk 4 ⟨4013, 4077, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_374 :
    b5bs_00_evBoxOk 4 ⟨4077, 4141, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_375 :
    b5bs_00_evBoxOk 4 ⟨4141, 4205, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_376 :
    b5bs_00_evBoxOk 4 ⟨4205, 4269, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_377 :
    b5bs_00_evBoxOk 4 ⟨4269, 4333, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_378 :
    b5bs_00_evBoxOk 4 ⟨4333, 4397, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_379 :
    b5bs_00_evBoxOk 4 ⟨4397, 4461, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_380 :
    b5bs_00_evBoxOk 4 ⟨4461, 4525, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_381 :
    b5bs_00_evBoxOk 4 ⟨4525, 4589, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_382 :
    b5bs_00_evBoxOk 4 ⟨4589, 4653, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_383 :
    b5bs_00_evBoxOk 4 ⟨4653, 4717, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_384 :
    b5bs_00_evBoxOk 4 ⟨4717, 4781, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_385 :
    b5bs_00_evBoxOk 4 ⟨4781, 4845, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_386 :
    b5bs_00_evBoxOk 4 ⟨4845, 4909, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_387 :
    b5bs_00_evBoxOk 4 ⟨4909, 4973, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_388 :
    b5bs_00_evBoxOk 4 ⟨4973, 5037, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_389 :
    b5bs_00_evBoxOk 4 ⟨5037, 5165, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_390 :
    b5bs_00_evBoxOk 4 ⟨5165, 5293, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_391 :
    b5bs_00_evBoxOk 4 ⟨5293, 5421, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_392 :
    b5bs_00_evBoxOk 4 ⟨5421, 5549, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_393 :
    b5bs_00_evBoxOk 4 ⟨5549, 5677, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_394 :
    b5bs_00_evBoxOk 4 ⟨5677, 5805, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_395 :
    b5bs_00_evBoxOk 4 ⟨5805, 5933, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_396 :
    b5bs_00_evBoxOk 4 ⟨5933, 6061, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_397 :
    b5bs_00_evBoxOk 4 ⟨6061, 6189, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_398 :
    b5bs_00_evBoxOk 4 ⟨6189, 6317, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_399 :
    b5bs_00_evBoxOk 4 ⟨6317, 6445, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_400 :
    b5bs_00_evBoxOk 4 ⟨6445, 6573, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_401 :
    b5bs_00_evBoxOk 4 ⟨6573, 6701, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_402 :
    b5bs_00_evBoxOk 4 ⟨6701, 6829, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_403 :
    b5bs_00_evBoxOk 4 ⟨6829, 6957, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_404 :
    b5bs_00_evBoxOk 4 ⟨6957, 7085, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_405 :
    b5bs_00_evBoxOk 4 ⟨7085, 7213, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_406 :
    b5bs_00_evBoxOk 4 ⟨7213, 7341, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_407 :
    b5bs_00_evBoxOk 4 ⟨7341, 7469, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_408 :
    b5bs_00_evBoxOk 4 ⟨7469, 7725, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_409 :
    b5bs_00_evBoxOk 4 ⟨7725, 7981, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_410 :
    b5bs_00_evBoxOk 4 ⟨7981, 8237, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_411 :
    b5bs_00_evBoxOk 4 ⟨8237, 8493, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_412 :
    b5bs_00_evBoxOk 4 ⟨8493, 8749, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_413 :
    b5bs_00_evBoxOk 4 ⟨8749, 9005, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_414 :
    b5bs_00_evBoxOk 4 ⟨9005, 9261, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_415 :
    b5bs_00_evBoxOk 4 ⟨9261, 9517, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_416 :
    b5bs_00_evBoxOk 4 ⟨9517, 9773, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_417 :
    b5bs_00_evBoxOk 4 ⟨9773, 10029, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_418 :
    b5bs_00_evBoxOk 4 ⟨10029, 10285, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_419 :
    b5bs_00_evBoxOk 4 ⟨10285, 10541, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_420 :
    b5bs_00_evBoxOk 4 ⟨10541, 10797, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_421 :
    b5bs_00_evBoxOk 4 ⟨10797, 11053, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_422 :
    b5bs_00_evBoxOk 4 ⟨11053, 11309, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_423 :
    b5bs_00_evBoxOk 4 ⟨11309, 11565, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_424 :
    b5bs_00_evBoxOk 4 ⟨11565, 11821, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_425 :
    b5bs_00_evBoxOk 4 ⟨11821, 12288, 256, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bs_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      1441 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      5 1 (b5bs_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_59 <|
  hr
private theorem b5bs_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      1793 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      1441 256 (b5bs_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_119 <|
  hr
private theorem b5bs_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      1963 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      1793 256 (b5bs_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_179 <|
  hr
private theorem b5bs_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      2257 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      1963 256 (b5bs_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_239 <|
  hr
private theorem b5bs_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      2685 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      2257 256 (b5bs_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_299 <|
  hr
private theorem b5bs_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      3501 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      2685 256 (b5bs_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_359 <|
  hr
private theorem b5bs_00_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      10541 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      3501 256 (b5bs_00_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_419 <|
  hr
private theorem b5bs_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      10541 256 b5bs_00_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bs_00_ev4_425 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5bs_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_m11 b5bs_00_m12 b5bs_00_m22
      b5bs_00_m11Col b5bs_00_m12Col b5bs_00_m22Col
      b5bs_00_hsI b5bs_00_hσI b5bs_00_heI
      4 48 1
      5 1 b5bs_00_ev4_boxes = true :=
  b5bs_00_ev4_ok_s0 <|
  b5bs_00_ev4_ok_s1 <|
  b5bs_00_ev4_ok_s2 <|
  b5bs_00_ev4_ok_s3 <|
  b5bs_00_ev4_ok_s4 <|
  b5bs_00_ev4_ok_s5 <|
  b5bs_00_ev4_ok_s6 <|
  b5bs_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
