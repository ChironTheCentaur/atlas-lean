/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR104bCore

/-!
# Mixed Even Chunk 2 for `[0.51425,0.515]x[1.36725,1.368]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7hr1_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_04b_ev4_0 :
    m7hr1_04b_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_1 :
    m7hr1_04b_evBoxOk 4 ⟨1281, 1283, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_2 :
    m7hr1_04b_evBoxOk 4 ⟨1283, 1287, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_3 :
    m7hr1_04b_evBoxOk 4 ⟨1287, 1295, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_4 :
    m7hr1_04b_evBoxOk 4 ⟨1295, 1303, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_5 :
    m7hr1_04b_evBoxOk 4 ⟨1303, 1311, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_6 :
    m7hr1_04b_evBoxOk 4 ⟨1311, 1319, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_7 :
    m7hr1_04b_evBoxOk 4 ⟨1319, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_8 :
    m7hr1_04b_evBoxOk 4 ⟨1327, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_9 :
    m7hr1_04b_evBoxOk 4 ⟨1335, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_10 :
    m7hr1_04b_evBoxOk 4 ⟨1343, 1347, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_11 :
    m7hr1_04b_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_12 :
    m7hr1_04b_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_13 :
    m7hr1_04b_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_14 :
    m7hr1_04b_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_15 :
    m7hr1_04b_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_16 :
    m7hr1_04b_evBoxOk 4 ⟨1367, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_17 :
    m7hr1_04b_evBoxOk 4 ⟨1371, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_18 :
    m7hr1_04b_evBoxOk 4 ⟨1375, 1379, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_19 :
    m7hr1_04b_evBoxOk 4 ⟨1379, 1383, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_20 :
    m7hr1_04b_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_21 :
    m7hr1_04b_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_22 :
    m7hr1_04b_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_23 :
    m7hr1_04b_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_24 :
    m7hr1_04b_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_25 :
    m7hr1_04b_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_26 :
    m7hr1_04b_evBoxOk 4 ⟨1395, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_27 :
    m7hr1_04b_evBoxOk 4 ⟨1397, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_28 :
    m7hr1_04b_evBoxOk 4 ⟨1399, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_29 :
    m7hr1_04b_evBoxOk 4 ⟨1401, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_30 :
    m7hr1_04b_evBoxOk 4 ⟨1403, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_31 :
    m7hr1_04b_evBoxOk 4 ⟨1405, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_32 :
    m7hr1_04b_evBoxOk 4 ⟨1407, 1411, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_33 :
    m7hr1_04b_evBoxOk 4 ⟨1411, 1415, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_34 :
    m7hr1_04b_evBoxOk 4 ⟨1415, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_35 :
    m7hr1_04b_evBoxOk 4 ⟨1419, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_36 :
    m7hr1_04b_evBoxOk 4 ⟨1423, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_37 :
    m7hr1_04b_evBoxOk 4 ⟨1427, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_38 :
    m7hr1_04b_evBoxOk 4 ⟨1431, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_39 :
    m7hr1_04b_evBoxOk 4 ⟨1435, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_40 :
    m7hr1_04b_evBoxOk 4 ⟨1439, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_41 :
    m7hr1_04b_evBoxOk 4 ⟨1443, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_42 :
    m7hr1_04b_evBoxOk 4 ⟨1447, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_43 :
    m7hr1_04b_evBoxOk 4 ⟨1451, 1455, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_44 :
    m7hr1_04b_evBoxOk 4 ⟨1455, 1459, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_45 :
    m7hr1_04b_evBoxOk 4 ⟨1459, 1467, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_46 :
    m7hr1_04b_evBoxOk 4 ⟨1467, 1475, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_47 :
    m7hr1_04b_evBoxOk 4 ⟨1475, 1483, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_48 :
    m7hr1_04b_evBoxOk 4 ⟨1483, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_49 :
    m7hr1_04b_evBoxOk 4 ⟨1491, 1499, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_50 :
    m7hr1_04b_evBoxOk 4 ⟨1499, 1507, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_51 :
    m7hr1_04b_evBoxOk 4 ⟨1507, 1515, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_52 :
    m7hr1_04b_evBoxOk 4 ⟨1515, 1523, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_53 :
    m7hr1_04b_evBoxOk 4 ⟨1523, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_54 :
    m7hr1_04b_evBoxOk 4 ⟨1531, 1539, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_55 :
    m7hr1_04b_evBoxOk 4 ⟨1539, 1547, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_56 :
    m7hr1_04b_evBoxOk 4 ⟨1547, 1555, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_57 :
    m7hr1_04b_evBoxOk 4 ⟨1555, 1563, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_58 :
    m7hr1_04b_evBoxOk 4 ⟨1563, 1571, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_59 :
    m7hr1_04b_evBoxOk 4 ⟨1571, 1579, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_60 :
    m7hr1_04b_evBoxOk 4 ⟨1579, 1587, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_61 :
    m7hr1_04b_evBoxOk 4 ⟨1587, 1595, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_62 :
    m7hr1_04b_evBoxOk 4 ⟨1595, 1603, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_63 :
    m7hr1_04b_evBoxOk 4 ⟨1603, 1611, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_64 :
    m7hr1_04b_evBoxOk 4 ⟨1611, 1619, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_65 :
    m7hr1_04b_evBoxOk 4 ⟨1619, 1627, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_66 :
    m7hr1_04b_evBoxOk 4 ⟨1627, 1635, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_67 :
    m7hr1_04b_evBoxOk 4 ⟨1635, 1643, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_68 :
    m7hr1_04b_evBoxOk 4 ⟨1643, 1651, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_69 :
    m7hr1_04b_evBoxOk 4 ⟨1651, 1659, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_70 :
    m7hr1_04b_evBoxOk 4 ⟨1659, 1667, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_71 :
    m7hr1_04b_evBoxOk 4 ⟨1667, 1675, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_72 :
    m7hr1_04b_evBoxOk 4 ⟨1675, 1683, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_73 :
    m7hr1_04b_evBoxOk 4 ⟨1683, 1691, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_74 :
    m7hr1_04b_evBoxOk 4 ⟨1691, 1699, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_75 :
    m7hr1_04b_evBoxOk 4 ⟨1699, 1707, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_76 :
    m7hr1_04b_evBoxOk 4 ⟨1707, 1715, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_77 :
    m7hr1_04b_evBoxOk 4 ⟨1715, 1723, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_78 :
    m7hr1_04b_evBoxOk 4 ⟨1723, 1731, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_79 :
    m7hr1_04b_evBoxOk 4 ⟨1731, 1739, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_80 :
    m7hr1_04b_evBoxOk 4 ⟨1739, 1743, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_81 :
    m7hr1_04b_evBoxOk 4 ⟨1743, 1747, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_82 :
    m7hr1_04b_evBoxOk 4 ⟨1747, 1751, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_83 :
    m7hr1_04b_evBoxOk 4 ⟨1751, 1755, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_84 :
    m7hr1_04b_evBoxOk 4 ⟨1755, 1759, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_85 :
    m7hr1_04b_evBoxOk 4 ⟨1759, 1763, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_86 :
    m7hr1_04b_evBoxOk 4 ⟨1763, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_87 :
    m7hr1_04b_evBoxOk 4 ⟨1767, 1771, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_88 :
    m7hr1_04b_evBoxOk 4 ⟨1771, 1775, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_89 :
    m7hr1_04b_evBoxOk 4 ⟨1775, 1779, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_90 :
    m7hr1_04b_evBoxOk 4 ⟨1779, 1783, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_91 :
    m7hr1_04b_evBoxOk 4 ⟨1783, 1787, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_92 :
    m7hr1_04b_evBoxOk 4 ⟨1787, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_93 :
    m7hr1_04b_evBoxOk 4 ⟨1791, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_94 :
    m7hr1_04b_evBoxOk 4 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_95 :
    m7hr1_04b_evBoxOk 4 ⟨1799, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_96 :
    m7hr1_04b_evBoxOk 4 ⟨1803, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_97 :
    m7hr1_04b_evBoxOk 4 ⟨1807, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_98 :
    m7hr1_04b_evBoxOk 4 ⟨1811, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_99 :
    m7hr1_04b_evBoxOk 4 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_100 :
    m7hr1_04b_evBoxOk 4 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_101 :
    m7hr1_04b_evBoxOk 4 ⟨1823, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_102 :
    m7hr1_04b_evBoxOk 4 ⟨1827, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_103 :
    m7hr1_04b_evBoxOk 4 ⟨1831, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_104 :
    m7hr1_04b_evBoxOk 4 ⟨1835, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_105 :
    m7hr1_04b_evBoxOk 4 ⟨1839, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_106 :
    m7hr1_04b_evBoxOk 4 ⟨1843, 1847, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_107 :
    m7hr1_04b_evBoxOk 4 ⟨1847, 1851, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_108 :
    m7hr1_04b_evBoxOk 4 ⟨1851, 1855, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_109 :
    m7hr1_04b_evBoxOk 4 ⟨1855, 1859, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_110 :
    m7hr1_04b_evBoxOk 4 ⟨1859, 1863, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_111 :
    m7hr1_04b_evBoxOk 4 ⟨1863, 1867, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_112 :
    m7hr1_04b_evBoxOk 4 ⟨1867, 1871, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_113 :
    m7hr1_04b_evBoxOk 4 ⟨1871, 1875, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_114 :
    m7hr1_04b_evBoxOk 4 ⟨1875, 1879, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_115 :
    m7hr1_04b_evBoxOk 4 ⟨1879, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_116 :
    m7hr1_04b_evBoxOk 4 ⟨1883, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_117 :
    m7hr1_04b_evBoxOk 4 ⟨1887, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_118 :
    m7hr1_04b_evBoxOk 4 ⟨1891, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_119 :
    m7hr1_04b_evBoxOk 4 ⟨1895, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_120 :
    m7hr1_04b_evBoxOk 4 ⟨1899, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_121 :
    m7hr1_04b_evBoxOk 4 ⟨1903, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_122 :
    m7hr1_04b_evBoxOk 4 ⟨1907, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_123 :
    m7hr1_04b_evBoxOk 4 ⟨1911, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_124 :
    m7hr1_04b_evBoxOk 4 ⟨1915, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_125 :
    m7hr1_04b_evBoxOk 4 ⟨1919, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_126 :
    m7hr1_04b_evBoxOk 4 ⟨1923, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_127 :
    m7hr1_04b_evBoxOk 4 ⟨1927, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_128 :
    m7hr1_04b_evBoxOk 4 ⟨1931, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_129 :
    m7hr1_04b_evBoxOk 4 ⟨1935, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_130 :
    m7hr1_04b_evBoxOk 4 ⟨1939, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_131 :
    m7hr1_04b_evBoxOk 4 ⟨1943, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_132 :
    m7hr1_04b_evBoxOk 4 ⟨1947, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_133 :
    m7hr1_04b_evBoxOk 4 ⟨1951, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_134 :
    m7hr1_04b_evBoxOk 4 ⟨1955, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_135 :
    m7hr1_04b_evBoxOk 4 ⟨1959, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_136 :
    m7hr1_04b_evBoxOk 4 ⟨1963, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_137 :
    m7hr1_04b_evBoxOk 4 ⟨1967, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_138 :
    m7hr1_04b_evBoxOk 4 ⟨1971, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_139 :
    m7hr1_04b_evBoxOk 4 ⟨1975, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_140 :
    m7hr1_04b_evBoxOk 4 ⟨1979, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_141 :
    m7hr1_04b_evBoxOk 4 ⟨1983, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_142 :
    m7hr1_04b_evBoxOk 4 ⟨1987, 1991, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_143 :
    m7hr1_04b_evBoxOk 4 ⟨1991, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_144 :
    m7hr1_04b_evBoxOk 4 ⟨1995, 1999, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_145 :
    m7hr1_04b_evBoxOk 4 ⟨1999, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_146 :
    m7hr1_04b_evBoxOk 4 ⟨2003, 2007, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_147 :
    m7hr1_04b_evBoxOk 4 ⟨2007, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_148 :
    m7hr1_04b_evBoxOk 4 ⟨2011, 2015, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_149 :
    m7hr1_04b_evBoxOk 4 ⟨2015, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_150 :
    m7hr1_04b_evBoxOk 4 ⟨2019, 2023, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_151 :
    m7hr1_04b_evBoxOk 4 ⟨2023, 2027, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_152 :
    m7hr1_04b_evBoxOk 4 ⟨2027, 2031, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_153 :
    m7hr1_04b_evBoxOk 4 ⟨2031, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_154 :
    m7hr1_04b_evBoxOk 4 ⟨2035, 2039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_155 :
    m7hr1_04b_evBoxOk 4 ⟨2039, 2047, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_156 :
    m7hr1_04b_evBoxOk 4 ⟨2047, 2055, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_157 :
    m7hr1_04b_evBoxOk 4 ⟨2055, 2063, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_158 :
    m7hr1_04b_evBoxOk 4 ⟨2063, 2071, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_159 :
    m7hr1_04b_evBoxOk 4 ⟨2071, 2079, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_160 :
    m7hr1_04b_evBoxOk 4 ⟨2079, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_161 :
    m7hr1_04b_evBoxOk 4 ⟨2087, 2095, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_162 :
    m7hr1_04b_evBoxOk 4 ⟨2095, 2103, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_163 :
    m7hr1_04b_evBoxOk 4 ⟨2103, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_164 :
    m7hr1_04b_evBoxOk 4 ⟨2111, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_165 :
    m7hr1_04b_evBoxOk 4 ⟨2119, 2127, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_166 :
    m7hr1_04b_evBoxOk 4 ⟨2127, 2135, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_167 :
    m7hr1_04b_evBoxOk 4 ⟨2135, 2143, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_168 :
    m7hr1_04b_evBoxOk 4 ⟨2143, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_169 :
    m7hr1_04b_evBoxOk 4 ⟨2151, 2159, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_170 :
    m7hr1_04b_evBoxOk 4 ⟨2159, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_171 :
    m7hr1_04b_evBoxOk 4 ⟨2167, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_172 :
    m7hr1_04b_evBoxOk 4 ⟨2175, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_173 :
    m7hr1_04b_evBoxOk 4 ⟨2183, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_174 :
    m7hr1_04b_evBoxOk 4 ⟨2191, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_175 :
    m7hr1_04b_evBoxOk 4 ⟨2199, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_176 :
    m7hr1_04b_evBoxOk 4 ⟨2207, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_177 :
    m7hr1_04b_evBoxOk 4 ⟨2215, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_178 :
    m7hr1_04b_evBoxOk 4 ⟨2223, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_179 :
    m7hr1_04b_evBoxOk 4 ⟨2231, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_180 :
    m7hr1_04b_evBoxOk 4 ⟨2239, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_181 :
    m7hr1_04b_evBoxOk 4 ⟨2247, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_182 :
    m7hr1_04b_evBoxOk 4 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_183 :
    m7hr1_04b_evBoxOk 4 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_184 :
    m7hr1_04b_evBoxOk 4 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_185 :
    m7hr1_04b_evBoxOk 4 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_186 :
    m7hr1_04b_evBoxOk 4 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_187 :
    m7hr1_04b_evBoxOk 4 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_188 :
    m7hr1_04b_evBoxOk 4 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_189 :
    m7hr1_04b_evBoxOk 4 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_190 :
    m7hr1_04b_evBoxOk 4 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_191 :
    m7hr1_04b_evBoxOk 4 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_192 :
    m7hr1_04b_evBoxOk 4 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_193 :
    m7hr1_04b_evBoxOk 4 ⟨2343, 2351, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_194 :
    m7hr1_04b_evBoxOk 4 ⟨2351, 2359, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_195 :
    m7hr1_04b_evBoxOk 4 ⟨2359, 2367, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_196 :
    m7hr1_04b_evBoxOk 4 ⟨2367, 2375, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_197 :
    m7hr1_04b_evBoxOk 4 ⟨2375, 2383, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_198 :
    m7hr1_04b_evBoxOk 4 ⟨2383, 2391, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_199 :
    m7hr1_04b_evBoxOk 4 ⟨2391, 2399, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_200 :
    m7hr1_04b_evBoxOk 4 ⟨2399, 2407, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_201 :
    m7hr1_04b_evBoxOk 4 ⟨2407, 2415, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_202 :
    m7hr1_04b_evBoxOk 4 ⟨2415, 2423, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_203 :
    m7hr1_04b_evBoxOk 4 ⟨2423, 2431, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_204 :
    m7hr1_04b_evBoxOk 4 ⟨2431, 2439, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_205 :
    m7hr1_04b_evBoxOk 4 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_206 :
    m7hr1_04b_evBoxOk 4 ⟨2443, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_207 :
    m7hr1_04b_evBoxOk 4 ⟨2447, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_208 :
    m7hr1_04b_evBoxOk 4 ⟨2451, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_209 :
    m7hr1_04b_evBoxOk 4 ⟨2455, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_210 :
    m7hr1_04b_evBoxOk 4 ⟨2459, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_211 :
    m7hr1_04b_evBoxOk 4 ⟨2463, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_212 :
    m7hr1_04b_evBoxOk 4 ⟨2467, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_213 :
    m7hr1_04b_evBoxOk 4 ⟨2471, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_214 :
    m7hr1_04b_evBoxOk 4 ⟨2475, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_215 :
    m7hr1_04b_evBoxOk 4 ⟨2479, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_216 :
    m7hr1_04b_evBoxOk 4 ⟨2483, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_217 :
    m7hr1_04b_evBoxOk 4 ⟨2487, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_218 :
    m7hr1_04b_evBoxOk 4 ⟨2491, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_219 :
    m7hr1_04b_evBoxOk 4 ⟨2495, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_220 :
    m7hr1_04b_evBoxOk 4 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_221 :
    m7hr1_04b_evBoxOk 4 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_222 :
    m7hr1_04b_evBoxOk 4 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_223 :
    m7hr1_04b_evBoxOk 4 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_224 :
    m7hr1_04b_evBoxOk 4 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_225 :
    m7hr1_04b_evBoxOk 4 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_226 :
    m7hr1_04b_evBoxOk 4 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_227 :
    m7hr1_04b_evBoxOk 4 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_228 :
    m7hr1_04b_evBoxOk 4 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_229 :
    m7hr1_04b_evBoxOk 4 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_230 :
    m7hr1_04b_evBoxOk 4 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_231 :
    m7hr1_04b_evBoxOk 4 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_232 :
    m7hr1_04b_evBoxOk 4 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_233 :
    m7hr1_04b_evBoxOk 4 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_234 :
    m7hr1_04b_evBoxOk 4 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_235 :
    m7hr1_04b_evBoxOk 4 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_236 :
    m7hr1_04b_evBoxOk 4 ⟨2563, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_237 :
    m7hr1_04b_evBoxOk 4 ⟨2567, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_238 :
    m7hr1_04b_evBoxOk 4 ⟨2571, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_239 :
    m7hr1_04b_evBoxOk 4 ⟨2575, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_240 :
    m7hr1_04b_evBoxOk 4 ⟨2579, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_241 :
    m7hr1_04b_evBoxOk 4 ⟨2583, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_242 :
    m7hr1_04b_evBoxOk 4 ⟨2587, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_243 :
    m7hr1_04b_evBoxOk 4 ⟨2591, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_244 :
    m7hr1_04b_evBoxOk 4 ⟨2595, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_245 :
    m7hr1_04b_evBoxOk 4 ⟨2599, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_246 :
    m7hr1_04b_evBoxOk 4 ⟨2603, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_247 :
    m7hr1_04b_evBoxOk 4 ⟨2607, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_248 :
    m7hr1_04b_evBoxOk 4 ⟨2611, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_249 :
    m7hr1_04b_evBoxOk 4 ⟨2615, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_250 :
    m7hr1_04b_evBoxOk 4 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_251 :
    m7hr1_04b_evBoxOk 4 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_252 :
    m7hr1_04b_evBoxOk 4 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_253 :
    m7hr1_04b_evBoxOk 4 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_254 :
    m7hr1_04b_evBoxOk 4 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_255 :
    m7hr1_04b_evBoxOk 4 ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_256 :
    m7hr1_04b_evBoxOk 4 ⟨2643, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_257 :
    m7hr1_04b_evBoxOk 4 ⟨2647, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_258 :
    m7hr1_04b_evBoxOk 4 ⟨2651, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_259 :
    m7hr1_04b_evBoxOk 4 ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_260 :
    m7hr1_04b_evBoxOk 4 ⟨2659, 2667, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_261 :
    m7hr1_04b_evBoxOk 4 ⟨2667, 2675, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_262 :
    m7hr1_04b_evBoxOk 4 ⟨2675, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_263 :
    m7hr1_04b_evBoxOk 4 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_264 :
    m7hr1_04b_evBoxOk 4 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_265 :
    m7hr1_04b_evBoxOk 4 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_266 :
    m7hr1_04b_evBoxOk 4 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_267 :
    m7hr1_04b_evBoxOk 4 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_268 :
    m7hr1_04b_evBoxOk 4 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_269 :
    m7hr1_04b_evBoxOk 4 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_270 :
    m7hr1_04b_evBoxOk 4 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_271 :
    m7hr1_04b_evBoxOk 4 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_272 :
    m7hr1_04b_evBoxOk 4 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_273 :
    m7hr1_04b_evBoxOk 4 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_274 :
    m7hr1_04b_evBoxOk 4 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_275 :
    m7hr1_04b_evBoxOk 4 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_276 :
    m7hr1_04b_evBoxOk 4 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_277 :
    m7hr1_04b_evBoxOk 4 ⟨2795, 2803, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_278 :
    m7hr1_04b_evBoxOk 4 ⟨2803, 2819, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_279 :
    m7hr1_04b_evBoxOk 4 ⟨2819, 2835, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_280 :
    m7hr1_04b_evBoxOk 4 ⟨2835, 2851, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_281 :
    m7hr1_04b_evBoxOk 4 ⟨2851, 2867, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_282 :
    m7hr1_04b_evBoxOk 4 ⟨2867, 2883, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_283 :
    m7hr1_04b_evBoxOk 4 ⟨2883, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_284 :
    m7hr1_04b_evBoxOk 4 ⟨2899, 2915, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_285 :
    m7hr1_04b_evBoxOk 4 ⟨2915, 2931, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_286 :
    m7hr1_04b_evBoxOk 4 ⟨2931, 2947, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_287 :
    m7hr1_04b_evBoxOk 4 ⟨2947, 2963, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_288 :
    m7hr1_04b_evBoxOk 4 ⟨2963, 2979, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_289 :
    m7hr1_04b_evBoxOk 4 ⟨2979, 2995, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_290 :
    m7hr1_04b_evBoxOk 4 ⟨2995, 3011, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_291 :
    m7hr1_04b_evBoxOk 4 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_292 :
    m7hr1_04b_evBoxOk 4 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_293 :
    m7hr1_04b_evBoxOk 4 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_294 :
    m7hr1_04b_evBoxOk 4 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_295 :
    m7hr1_04b_evBoxOk 4 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_296 :
    m7hr1_04b_evBoxOk 4 ⟨3091, 3123, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_297 :
    m7hr1_04b_evBoxOk 4 ⟨3123, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_298 :
    m7hr1_04b_evBoxOk 4 ⟨3155, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_299 :
    m7hr1_04b_evBoxOk 4 ⟨3187, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_300 :
    m7hr1_04b_evBoxOk 4 ⟨3219, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_301 :
    m7hr1_04b_evBoxOk 4 ⟨3251, 3283, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_302 :
    m7hr1_04b_evBoxOk 4 ⟨3283, 3315, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_303 :
    m7hr1_04b_evBoxOk 4 ⟨3315, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_304 :
    m7hr1_04b_evBoxOk 4 ⟨3347, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_305 :
    m7hr1_04b_evBoxOk 4 ⟨3379, 3411, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_306 :
    m7hr1_04b_evBoxOk 4 ⟨3411, 3443, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_307 :
    m7hr1_04b_evBoxOk 4 ⟨3443, 3475, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_308 :
    m7hr1_04b_evBoxOk 4 ⟨3475, 3507, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_309 :
    m7hr1_04b_evBoxOk 4 ⟨3507, 3539, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_310 :
    m7hr1_04b_evBoxOk 4 ⟨3539, 3571, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_311 :
    m7hr1_04b_evBoxOk 4 ⟨3571, 3603, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_312 :
    m7hr1_04b_evBoxOk 4 ⟨3603, 3635, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_313 :
    m7hr1_04b_evBoxOk 4 ⟨3635, 3699, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_314 :
    m7hr1_04b_evBoxOk 4 ⟨3699, 3763, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_315 :
    m7hr1_04b_evBoxOk 4 ⟨3763, 3827, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_316 :
    m7hr1_04b_evBoxOk 4 ⟨3827, 3891, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_317 :
    m7hr1_04b_evBoxOk 4 ⟨3891, 3955, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_318 :
    m7hr1_04b_evBoxOk 4 ⟨3955, 4019, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_319 :
    m7hr1_04b_evBoxOk 4 ⟨4019, 4083, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_320 :
    m7hr1_04b_evBoxOk 4 ⟨4083, 4147, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_321 :
    m7hr1_04b_evBoxOk 4 ⟨4147, 4211, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_322 :
    m7hr1_04b_evBoxOk 4 ⟨4211, 4275, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_323 :
    m7hr1_04b_evBoxOk 4 ⟨4275, 4339, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_324 :
    m7hr1_04b_evBoxOk 4 ⟨4339, 4403, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_325 :
    m7hr1_04b_evBoxOk 4 ⟨4403, 4467, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_326 :
    m7hr1_04b_evBoxOk 4 ⟨4467, 4531, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_327 :
    m7hr1_04b_evBoxOk 4 ⟨4531, 4595, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_328 :
    m7hr1_04b_evBoxOk 4 ⟨4595, 4659, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_329 :
    m7hr1_04b_evBoxOk 4 ⟨4659, 4723, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_330 :
    m7hr1_04b_evBoxOk 4 ⟨4723, 4851, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_331 :
    m7hr1_04b_evBoxOk 4 ⟨4851, 4979, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_332 :
    m7hr1_04b_evBoxOk 4 ⟨4979, 5107, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_333 :
    m7hr1_04b_evBoxOk 4 ⟨5107, 5235, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_334 :
    m7hr1_04b_evBoxOk 4 ⟨5235, 5363, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_335 :
    m7hr1_04b_evBoxOk 4 ⟨5363, 5491, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_336 :
    m7hr1_04b_evBoxOk 4 ⟨5491, 5619, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_337 :
    m7hr1_04b_evBoxOk 4 ⟨5619, 5747, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_338 :
    m7hr1_04b_evBoxOk 4 ⟨5747, 5875, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_339 :
    m7hr1_04b_evBoxOk 4 ⟨5875, 6003, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_340 :
    m7hr1_04b_evBoxOk 4 ⟨6003, 6131, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_341 :
    m7hr1_04b_evBoxOk 4 ⟨6131, 6259, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_342 :
    m7hr1_04b_evBoxOk 4 ⟨6259, 6387, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_343 :
    m7hr1_04b_evBoxOk 4 ⟨6387, 6515, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_344 :
    m7hr1_04b_evBoxOk 4 ⟨6515, 6643, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_345 :
    m7hr1_04b_evBoxOk 4 ⟨6643, 6771, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_346 :
    m7hr1_04b_evBoxOk 4 ⟨6771, 6899, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_347 :
    m7hr1_04b_evBoxOk 4 ⟨6899, 7155, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_348 :
    m7hr1_04b_evBoxOk 4 ⟨7155, 7411, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_349 :
    m7hr1_04b_evBoxOk 4 ⟨7411, 7667, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_350 :
    m7hr1_04b_evBoxOk 4 ⟨7667, 7923, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_351 :
    m7hr1_04b_evBoxOk 4 ⟨7923, 8179, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_352 :
    m7hr1_04b_evBoxOk 4 ⟨8179, 8435, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_353 :
    m7hr1_04b_evBoxOk 4 ⟨8435, 8691, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_354 :
    m7hr1_04b_evBoxOk 4 ⟨8691, 8947, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_355 :
    m7hr1_04b_evBoxOk 4 ⟨8947, 9203, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_356 :
    m7hr1_04b_evBoxOk 4 ⟨9203, 9459, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_357 :
    m7hr1_04b_evBoxOk 4 ⟨9459, 9715, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_358 :
    m7hr1_04b_evBoxOk 4 ⟨9715, 9971, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_359 :
    m7hr1_04b_evBoxOk 4 ⟨9971, 10227, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_360 :
    m7hr1_04b_evBoxOk 4 ⟨10227, 10483, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_361 :
    m7hr1_04b_evBoxOk 4 ⟨10483, 10739, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_362 :
    m7hr1_04b_evBoxOk 4 ⟨10739, 10995, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_363 :
    m7hr1_04b_evBoxOk 4 ⟨10995, 11251, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_364 :
    m7hr1_04b_evBoxOk 4 ⟨11251, 11507, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_365 :
    m7hr1_04b_evBoxOk 4 ⟨11507, 12019, 256, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_366 :
    m7hr1_04b_evBoxOk 4 ⟨12019, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      1579 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      5 1 (m7hr1_04b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_59 <|
  hr
private theorem m7hr1_04b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      1899 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      1579 256 (m7hr1_04b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_119 <|
  hr
private theorem m7hr1_04b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      2239 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      1899 256 (m7hr1_04b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_179 <|
  hr
private theorem m7hr1_04b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      2579 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      2239 256 (m7hr1_04b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_239 <|
  hr
private theorem m7hr1_04b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      3219 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      2579 256 (m7hr1_04b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_299 <|
  hr
private theorem m7hr1_04b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      10227 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      3219 256 (m7hr1_04b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_359 <|
  hr
private theorem m7hr1_04b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      10227 256 m7hr1_04b_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_ev4_366 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7hr1_04b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_m11 m7hr1_04b_m12 m7hr1_04b_m22
      m7hr1_04b_m11Col m7hr1_04b_m12Col m7hr1_04b_m22Col
      m7hr1_04b_hsI m7hr1_04b_hσI m7hr1_04b_heI
      4 48 1
      5 1 m7hr1_04b_ev4_boxes = true :=
  m7hr1_04b_ev4_ok_s0 <|
  m7hr1_04b_ev4_ok_s1 <|
  m7hr1_04b_ev4_ok_s2 <|
  m7hr1_04b_ev4_ok_s3 <|
  m7hr1_04b_ev4_ok_s4 <|
  m7hr1_04b_ev4_ok_s5 <|
  m7hr1_04b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
