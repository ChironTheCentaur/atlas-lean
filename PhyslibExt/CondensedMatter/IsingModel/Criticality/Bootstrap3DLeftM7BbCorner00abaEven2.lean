/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abaCore

/-!
# Mixed Even Chunk 2 for `[0.51425,0.515]x[1.35375,1.354688]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7bbco_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aba_ev4_0 :
    m7bbco_00aba_evBoxOk 4 ⟨1280, 1281, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_1 :
    m7bbco_00aba_evBoxOk 4 ⟨1281, 1283, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_2 :
    m7bbco_00aba_evBoxOk 4 ⟨1283, 1287, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_3 :
    m7bbco_00aba_evBoxOk 4 ⟨1287, 1295, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_4 :
    m7bbco_00aba_evBoxOk 4 ⟨1295, 1303, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_5 :
    m7bbco_00aba_evBoxOk 4 ⟨1303, 1311, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_6 :
    m7bbco_00aba_evBoxOk 4 ⟨1311, 1319, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_7 :
    m7bbco_00aba_evBoxOk 4 ⟨1319, 1327, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_8 :
    m7bbco_00aba_evBoxOk 4 ⟨1327, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_9 :
    m7bbco_00aba_evBoxOk 4 ⟨1335, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_10 :
    m7bbco_00aba_evBoxOk 4 ⟨1343, 1351, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_11 :
    m7bbco_00aba_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_12 :
    m7bbco_00aba_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_13 :
    m7bbco_00aba_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_14 :
    m7bbco_00aba_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_15 :
    m7bbco_00aba_evBoxOk 4 ⟨1367, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_16 :
    m7bbco_00aba_evBoxOk 4 ⟨1371, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_17 :
    m7bbco_00aba_evBoxOk 4 ⟨1375, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_18 :
    m7bbco_00aba_evBoxOk 4 ⟨1379, 1383, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_19 :
    m7bbco_00aba_evBoxOk 4 ⟨1383, 1387, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_20 :
    m7bbco_00aba_evBoxOk 4 ⟨1387, 1391, 256, 22, 9, 2⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_21 :
    m7bbco_00aba_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_22 :
    m7bbco_00aba_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_23 :
    m7bbco_00aba_evBoxOk 4 ⟨1395, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_24 :
    m7bbco_00aba_evBoxOk 4 ⟨1397, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_25 :
    m7bbco_00aba_evBoxOk 4 ⟨1399, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_26 :
    m7bbco_00aba_evBoxOk 4 ⟨1401, 1405, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_27 :
    m7bbco_00aba_evBoxOk 4 ⟨1405, 1409, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_28 :
    m7bbco_00aba_evBoxOk 4 ⟨1409, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_29 :
    m7bbco_00aba_evBoxOk 4 ⟨1413, 1417, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_30 :
    m7bbco_00aba_evBoxOk 4 ⟨1417, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_31 :
    m7bbco_00aba_evBoxOk 4 ⟨1421, 1425, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_32 :
    m7bbco_00aba_evBoxOk 4 ⟨1425, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_33 :
    m7bbco_00aba_evBoxOk 4 ⟨1429, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_34 :
    m7bbco_00aba_evBoxOk 4 ⟨1433, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_35 :
    m7bbco_00aba_evBoxOk 4 ⟨1437, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_36 :
    m7bbco_00aba_evBoxOk 4 ⟨1441, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_37 :
    m7bbco_00aba_evBoxOk 4 ⟨1445, 1449, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_38 :
    m7bbco_00aba_evBoxOk 4 ⟨1449, 1453, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_39 :
    m7bbco_00aba_evBoxOk 4 ⟨1453, 1461, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_40 :
    m7bbco_00aba_evBoxOk 4 ⟨1461, 1469, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_41 :
    m7bbco_00aba_evBoxOk 4 ⟨1469, 1477, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_42 :
    m7bbco_00aba_evBoxOk 4 ⟨1477, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_43 :
    m7bbco_00aba_evBoxOk 4 ⟨1485, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_44 :
    m7bbco_00aba_evBoxOk 4 ⟨1493, 1501, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_45 :
    m7bbco_00aba_evBoxOk 4 ⟨1501, 1509, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_46 :
    m7bbco_00aba_evBoxOk 4 ⟨1509, 1517, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_47 :
    m7bbco_00aba_evBoxOk 4 ⟨1517, 1525, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_48 :
    m7bbco_00aba_evBoxOk 4 ⟨1525, 1533, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_49 :
    m7bbco_00aba_evBoxOk 4 ⟨1533, 1541, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_50 :
    m7bbco_00aba_evBoxOk 4 ⟨1541, 1549, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_51 :
    m7bbco_00aba_evBoxOk 4 ⟨1549, 1557, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_52 :
    m7bbco_00aba_evBoxOk 4 ⟨1557, 1565, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_53 :
    m7bbco_00aba_evBoxOk 4 ⟨1565, 1573, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_54 :
    m7bbco_00aba_evBoxOk 4 ⟨1573, 1581, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_55 :
    m7bbco_00aba_evBoxOk 4 ⟨1581, 1589, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_56 :
    m7bbco_00aba_evBoxOk 4 ⟨1589, 1597, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_57 :
    m7bbco_00aba_evBoxOk 4 ⟨1597, 1605, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_58 :
    m7bbco_00aba_evBoxOk 4 ⟨1605, 1613, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_59 :
    m7bbco_00aba_evBoxOk 4 ⟨1613, 1621, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_60 :
    m7bbco_00aba_evBoxOk 4 ⟨1621, 1629, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_61 :
    m7bbco_00aba_evBoxOk 4 ⟨1629, 1637, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_62 :
    m7bbco_00aba_evBoxOk 4 ⟨1637, 1645, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_63 :
    m7bbco_00aba_evBoxOk 4 ⟨1645, 1653, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_64 :
    m7bbco_00aba_evBoxOk 4 ⟨1653, 1661, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_65 :
    m7bbco_00aba_evBoxOk 4 ⟨1661, 1669, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_66 :
    m7bbco_00aba_evBoxOk 4 ⟨1669, 1677, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_67 :
    m7bbco_00aba_evBoxOk 4 ⟨1677, 1685, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_68 :
    m7bbco_00aba_evBoxOk 4 ⟨1685, 1693, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_69 :
    m7bbco_00aba_evBoxOk 4 ⟨1693, 1701, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_70 :
    m7bbco_00aba_evBoxOk 4 ⟨1701, 1709, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_71 :
    m7bbco_00aba_evBoxOk 4 ⟨1709, 1717, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_72 :
    m7bbco_00aba_evBoxOk 4 ⟨1717, 1725, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_73 :
    m7bbco_00aba_evBoxOk 4 ⟨1725, 1733, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_74 :
    m7bbco_00aba_evBoxOk 4 ⟨1733, 1741, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_75 :
    m7bbco_00aba_evBoxOk 4 ⟨1741, 1749, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_76 :
    m7bbco_00aba_evBoxOk 4 ⟨1749, 1757, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_77 :
    m7bbco_00aba_evBoxOk 4 ⟨1757, 1765, 256, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_78 :
    m7bbco_00aba_evBoxOk 4 ⟨1765, 1769, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_79 :
    m7bbco_00aba_evBoxOk 4 ⟨1769, 1773, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_80 :
    m7bbco_00aba_evBoxOk 4 ⟨1773, 1777, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_81 :
    m7bbco_00aba_evBoxOk 4 ⟨1777, 1781, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_82 :
    m7bbco_00aba_evBoxOk 4 ⟨1781, 1785, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_83 :
    m7bbco_00aba_evBoxOk 4 ⟨1785, 1789, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_84 :
    m7bbco_00aba_evBoxOk 4 ⟨1789, 1793, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_85 :
    m7bbco_00aba_evBoxOk 4 ⟨1793, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_86 :
    m7bbco_00aba_evBoxOk 4 ⟨1797, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_87 :
    m7bbco_00aba_evBoxOk 4 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_88 :
    m7bbco_00aba_evBoxOk 4 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_89 :
    m7bbco_00aba_evBoxOk 4 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_90 :
    m7bbco_00aba_evBoxOk 4 ⟨1813, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_91 :
    m7bbco_00aba_evBoxOk 4 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_92 :
    m7bbco_00aba_evBoxOk 4 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_93 :
    m7bbco_00aba_evBoxOk 4 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_94 :
    m7bbco_00aba_evBoxOk 4 ⟨1829, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_95 :
    m7bbco_00aba_evBoxOk 4 ⟨1833, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_96 :
    m7bbco_00aba_evBoxOk 4 ⟨1837, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_97 :
    m7bbco_00aba_evBoxOk 4 ⟨1841, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_98 :
    m7bbco_00aba_evBoxOk 4 ⟨1845, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_99 :
    m7bbco_00aba_evBoxOk 4 ⟨1849, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_100 :
    m7bbco_00aba_evBoxOk 4 ⟨1853, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_101 :
    m7bbco_00aba_evBoxOk 4 ⟨1857, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_102 :
    m7bbco_00aba_evBoxOk 4 ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_103 :
    m7bbco_00aba_evBoxOk 4 ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_104 :
    m7bbco_00aba_evBoxOk 4 ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_105 :
    m7bbco_00aba_evBoxOk 4 ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_106 :
    m7bbco_00aba_evBoxOk 4 ⟨1877, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_107 :
    m7bbco_00aba_evBoxOk 4 ⟨1881, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_108 :
    m7bbco_00aba_evBoxOk 4 ⟨1885, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_109 :
    m7bbco_00aba_evBoxOk 4 ⟨1889, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_110 :
    m7bbco_00aba_evBoxOk 4 ⟨1893, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_111 :
    m7bbco_00aba_evBoxOk 4 ⟨1897, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_112 :
    m7bbco_00aba_evBoxOk 4 ⟨1901, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_113 :
    m7bbco_00aba_evBoxOk 4 ⟨1905, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_114 :
    m7bbco_00aba_evBoxOk 4 ⟨1909, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_115 :
    m7bbco_00aba_evBoxOk 4 ⟨1913, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_116 :
    m7bbco_00aba_evBoxOk 4 ⟨1917, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_117 :
    m7bbco_00aba_evBoxOk 4 ⟨1921, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_118 :
    m7bbco_00aba_evBoxOk 4 ⟨1925, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_119 :
    m7bbco_00aba_evBoxOk 4 ⟨1929, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_120 :
    m7bbco_00aba_evBoxOk 4 ⟨1933, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_121 :
    m7bbco_00aba_evBoxOk 4 ⟨1937, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_122 :
    m7bbco_00aba_evBoxOk 4 ⟨1941, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_123 :
    m7bbco_00aba_evBoxOk 4 ⟨1945, 1949, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_124 :
    m7bbco_00aba_evBoxOk 4 ⟨1949, 1953, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_125 :
    m7bbco_00aba_evBoxOk 4 ⟨1953, 1957, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_126 :
    m7bbco_00aba_evBoxOk 4 ⟨1957, 1961, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_127 :
    m7bbco_00aba_evBoxOk 4 ⟨1961, 1965, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_128 :
    m7bbco_00aba_evBoxOk 4 ⟨1965, 1969, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_129 :
    m7bbco_00aba_evBoxOk 4 ⟨1969, 1973, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_130 :
    m7bbco_00aba_evBoxOk 4 ⟨1973, 1977, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_131 :
    m7bbco_00aba_evBoxOk 4 ⟨1977, 1981, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_132 :
    m7bbco_00aba_evBoxOk 4 ⟨1981, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_133 :
    m7bbco_00aba_evBoxOk 4 ⟨1985, 1993, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_134 :
    m7bbco_00aba_evBoxOk 4 ⟨1993, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_135 :
    m7bbco_00aba_evBoxOk 4 ⟨2001, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_136 :
    m7bbco_00aba_evBoxOk 4 ⟨2009, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_137 :
    m7bbco_00aba_evBoxOk 4 ⟨2017, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_138 :
    m7bbco_00aba_evBoxOk 4 ⟨2025, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_139 :
    m7bbco_00aba_evBoxOk 4 ⟨2033, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_140 :
    m7bbco_00aba_evBoxOk 4 ⟨2041, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_141 :
    m7bbco_00aba_evBoxOk 4 ⟨2049, 2057, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_142 :
    m7bbco_00aba_evBoxOk 4 ⟨2057, 2065, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_143 :
    m7bbco_00aba_evBoxOk 4 ⟨2065, 2073, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_144 :
    m7bbco_00aba_evBoxOk 4 ⟨2073, 2081, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_145 :
    m7bbco_00aba_evBoxOk 4 ⟨2081, 2089, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_146 :
    m7bbco_00aba_evBoxOk 4 ⟨2089, 2097, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_147 :
    m7bbco_00aba_evBoxOk 4 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_148 :
    m7bbco_00aba_evBoxOk 4 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_149 :
    m7bbco_00aba_evBoxOk 4 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_150 :
    m7bbco_00aba_evBoxOk 4 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_151 :
    m7bbco_00aba_evBoxOk 4 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_152 :
    m7bbco_00aba_evBoxOk 4 ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_153 :
    m7bbco_00aba_evBoxOk 4 ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_154 :
    m7bbco_00aba_evBoxOk 4 ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_155 :
    m7bbco_00aba_evBoxOk 4 ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_156 :
    m7bbco_00aba_evBoxOk 4 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_157 :
    m7bbco_00aba_evBoxOk 4 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_158 :
    m7bbco_00aba_evBoxOk 4 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_159 :
    m7bbco_00aba_evBoxOk 4 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_160 :
    m7bbco_00aba_evBoxOk 4 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_161 :
    m7bbco_00aba_evBoxOk 4 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_162 :
    m7bbco_00aba_evBoxOk 4 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_163 :
    m7bbco_00aba_evBoxOk 4 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_164 :
    m7bbco_00aba_evBoxOk 4 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_165 :
    m7bbco_00aba_evBoxOk 4 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_166 :
    m7bbco_00aba_evBoxOk 4 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_167 :
    m7bbco_00aba_evBoxOk 4 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_168 :
    m7bbco_00aba_evBoxOk 4 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_169 :
    m7bbco_00aba_evBoxOk 4 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_170 :
    m7bbco_00aba_evBoxOk 4 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_171 :
    m7bbco_00aba_evBoxOk 4 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_172 :
    m7bbco_00aba_evBoxOk 4 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_173 :
    m7bbco_00aba_evBoxOk 4 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_174 :
    m7bbco_00aba_evBoxOk 4 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_175 :
    m7bbco_00aba_evBoxOk 4 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_176 :
    m7bbco_00aba_evBoxOk 4 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_177 :
    m7bbco_00aba_evBoxOk 4 ⟨2337, 2345, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_178 :
    m7bbco_00aba_evBoxOk 4 ⟨2345, 2353, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_179 :
    m7bbco_00aba_evBoxOk 4 ⟨2353, 2361, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_180 :
    m7bbco_00aba_evBoxOk 4 ⟨2361, 2369, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_181 :
    m7bbco_00aba_evBoxOk 4 ⟨2369, 2377, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_182 :
    m7bbco_00aba_evBoxOk 4 ⟨2377, 2385, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_183 :
    m7bbco_00aba_evBoxOk 4 ⟨2385, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_184 :
    m7bbco_00aba_evBoxOk 4 ⟨2393, 2401, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_185 :
    m7bbco_00aba_evBoxOk 4 ⟨2401, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_186 :
    m7bbco_00aba_evBoxOk 4 ⟨2409, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_187 :
    m7bbco_00aba_evBoxOk 4 ⟨2417, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_188 :
    m7bbco_00aba_evBoxOk 4 ⟨2425, 2433, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_189 :
    m7bbco_00aba_evBoxOk 4 ⟨2433, 2441, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_190 :
    m7bbco_00aba_evBoxOk 4 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_191 :
    m7bbco_00aba_evBoxOk 4 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_192 :
    m7bbco_00aba_evBoxOk 4 ⟨2449, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_193 :
    m7bbco_00aba_evBoxOk 4 ⟨2453, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_194 :
    m7bbco_00aba_evBoxOk 4 ⟨2457, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_195 :
    m7bbco_00aba_evBoxOk 4 ⟨2461, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_196 :
    m7bbco_00aba_evBoxOk 4 ⟨2465, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_197 :
    m7bbco_00aba_evBoxOk 4 ⟨2469, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_198 :
    m7bbco_00aba_evBoxOk 4 ⟨2473, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_199 :
    m7bbco_00aba_evBoxOk 4 ⟨2477, 2481, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_200 :
    m7bbco_00aba_evBoxOk 4 ⟨2481, 2485, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_201 :
    m7bbco_00aba_evBoxOk 4 ⟨2485, 2489, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_202 :
    m7bbco_00aba_evBoxOk 4 ⟨2489, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_203 :
    m7bbco_00aba_evBoxOk 4 ⟨2493, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_204 :
    m7bbco_00aba_evBoxOk 4 ⟨2497, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_205 :
    m7bbco_00aba_evBoxOk 4 ⟨2501, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_206 :
    m7bbco_00aba_evBoxOk 4 ⟨2505, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_207 :
    m7bbco_00aba_evBoxOk 4 ⟨2509, 2513, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_208 :
    m7bbco_00aba_evBoxOk 4 ⟨2513, 2517, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_209 :
    m7bbco_00aba_evBoxOk 4 ⟨2517, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_210 :
    m7bbco_00aba_evBoxOk 4 ⟨2521, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_211 :
    m7bbco_00aba_evBoxOk 4 ⟨2525, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_212 :
    m7bbco_00aba_evBoxOk 4 ⟨2529, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_213 :
    m7bbco_00aba_evBoxOk 4 ⟨2533, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_214 :
    m7bbco_00aba_evBoxOk 4 ⟨2537, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_215 :
    m7bbco_00aba_evBoxOk 4 ⟨2541, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_216 :
    m7bbco_00aba_evBoxOk 4 ⟨2545, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_217 :
    m7bbco_00aba_evBoxOk 4 ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_218 :
    m7bbco_00aba_evBoxOk 4 ⟨2553, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_219 :
    m7bbco_00aba_evBoxOk 4 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_220 :
    m7bbco_00aba_evBoxOk 4 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_221 :
    m7bbco_00aba_evBoxOk 4 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_222 :
    m7bbco_00aba_evBoxOk 4 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_223 :
    m7bbco_00aba_evBoxOk 4 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_224 :
    m7bbco_00aba_evBoxOk 4 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_225 :
    m7bbco_00aba_evBoxOk 4 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_226 :
    m7bbco_00aba_evBoxOk 4 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_227 :
    m7bbco_00aba_evBoxOk 4 ⟨2589, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_228 :
    m7bbco_00aba_evBoxOk 4 ⟨2597, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_229 :
    m7bbco_00aba_evBoxOk 4 ⟨2605, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_230 :
    m7bbco_00aba_evBoxOk 4 ⟨2613, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_231 :
    m7bbco_00aba_evBoxOk 4 ⟨2621, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_232 :
    m7bbco_00aba_evBoxOk 4 ⟨2629, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_233 :
    m7bbco_00aba_evBoxOk 4 ⟨2637, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_234 :
    m7bbco_00aba_evBoxOk 4 ⟨2645, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_235 :
    m7bbco_00aba_evBoxOk 4 ⟨2653, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_236 :
    m7bbco_00aba_evBoxOk 4 ⟨2661, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_237 :
    m7bbco_00aba_evBoxOk 4 ⟨2669, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_238 :
    m7bbco_00aba_evBoxOk 4 ⟨2677, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_239 :
    m7bbco_00aba_evBoxOk 4 ⟨2685, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_240 :
    m7bbco_00aba_evBoxOk 4 ⟨2693, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_241 :
    m7bbco_00aba_evBoxOk 4 ⟨2701, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_242 :
    m7bbco_00aba_evBoxOk 4 ⟨2709, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_243 :
    m7bbco_00aba_evBoxOk 4 ⟨2717, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_244 :
    m7bbco_00aba_evBoxOk 4 ⟨2725, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_245 :
    m7bbco_00aba_evBoxOk 4 ⟨2733, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_246 :
    m7bbco_00aba_evBoxOk 4 ⟨2741, 2749, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_247 :
    m7bbco_00aba_evBoxOk 4 ⟨2749, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_248 :
    m7bbco_00aba_evBoxOk 4 ⟨2757, 2765, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_249 :
    m7bbco_00aba_evBoxOk 4 ⟨2765, 2781, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_250 :
    m7bbco_00aba_evBoxOk 4 ⟨2781, 2797, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_251 :
    m7bbco_00aba_evBoxOk 4 ⟨2797, 2813, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_252 :
    m7bbco_00aba_evBoxOk 4 ⟨2813, 2829, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_253 :
    m7bbco_00aba_evBoxOk 4 ⟨2829, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_254 :
    m7bbco_00aba_evBoxOk 4 ⟨2845, 2861, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_255 :
    m7bbco_00aba_evBoxOk 4 ⟨2861, 2877, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_256 :
    m7bbco_00aba_evBoxOk 4 ⟨2877, 2893, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_257 :
    m7bbco_00aba_evBoxOk 4 ⟨2893, 2909, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_258 :
    m7bbco_00aba_evBoxOk 4 ⟨2909, 2925, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_259 :
    m7bbco_00aba_evBoxOk 4 ⟨2925, 2941, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_260 :
    m7bbco_00aba_evBoxOk 4 ⟨2941, 2957, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_261 :
    m7bbco_00aba_evBoxOk 4 ⟨2957, 2973, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_262 :
    m7bbco_00aba_evBoxOk 4 ⟨2973, 2989, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_263 :
    m7bbco_00aba_evBoxOk 4 ⟨2989, 3005, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_264 :
    m7bbco_00aba_evBoxOk 4 ⟨3005, 3021, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_265 :
    m7bbco_00aba_evBoxOk 4 ⟨3021, 3037, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_266 :
    m7bbco_00aba_evBoxOk 4 ⟨3037, 3053, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_267 :
    m7bbco_00aba_evBoxOk 4 ⟨3053, 3085, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_268 :
    m7bbco_00aba_evBoxOk 4 ⟨3085, 3117, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_269 :
    m7bbco_00aba_evBoxOk 4 ⟨3117, 3149, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_270 :
    m7bbco_00aba_evBoxOk 4 ⟨3149, 3181, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_271 :
    m7bbco_00aba_evBoxOk 4 ⟨3181, 3213, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_272 :
    m7bbco_00aba_evBoxOk 4 ⟨3213, 3245, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_273 :
    m7bbco_00aba_evBoxOk 4 ⟨3245, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_274 :
    m7bbco_00aba_evBoxOk 4 ⟨3277, 3309, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_275 :
    m7bbco_00aba_evBoxOk 4 ⟨3309, 3341, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_276 :
    m7bbco_00aba_evBoxOk 4 ⟨3341, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_277 :
    m7bbco_00aba_evBoxOk 4 ⟨3373, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_278 :
    m7bbco_00aba_evBoxOk 4 ⟨3405, 3437, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_279 :
    m7bbco_00aba_evBoxOk 4 ⟨3437, 3469, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_280 :
    m7bbco_00aba_evBoxOk 4 ⟨3469, 3501, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_281 :
    m7bbco_00aba_evBoxOk 4 ⟨3501, 3533, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_282 :
    m7bbco_00aba_evBoxOk 4 ⟨3533, 3565, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_283 :
    m7bbco_00aba_evBoxOk 4 ⟨3565, 3597, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_284 :
    m7bbco_00aba_evBoxOk 4 ⟨3597, 3661, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_285 :
    m7bbco_00aba_evBoxOk 4 ⟨3661, 3725, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_286 :
    m7bbco_00aba_evBoxOk 4 ⟨3725, 3789, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_287 :
    m7bbco_00aba_evBoxOk 4 ⟨3789, 3853, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_288 :
    m7bbco_00aba_evBoxOk 4 ⟨3853, 3917, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_289 :
    m7bbco_00aba_evBoxOk 4 ⟨3917, 3981, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_290 :
    m7bbco_00aba_evBoxOk 4 ⟨3981, 4045, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_291 :
    m7bbco_00aba_evBoxOk 4 ⟨4045, 4109, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_292 :
    m7bbco_00aba_evBoxOk 4 ⟨4109, 4173, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_293 :
    m7bbco_00aba_evBoxOk 4 ⟨4173, 4237, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_294 :
    m7bbco_00aba_evBoxOk 4 ⟨4237, 4301, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_295 :
    m7bbco_00aba_evBoxOk 4 ⟨4301, 4365, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_296 :
    m7bbco_00aba_evBoxOk 4 ⟨4365, 4429, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_297 :
    m7bbco_00aba_evBoxOk 4 ⟨4429, 4493, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_298 :
    m7bbco_00aba_evBoxOk 4 ⟨4493, 4557, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_299 :
    m7bbco_00aba_evBoxOk 4 ⟨4557, 4621, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_300 :
    m7bbco_00aba_evBoxOk 4 ⟨4621, 4685, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_301 :
    m7bbco_00aba_evBoxOk 4 ⟨4685, 4813, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_302 :
    m7bbco_00aba_evBoxOk 4 ⟨4813, 4941, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_303 :
    m7bbco_00aba_evBoxOk 4 ⟨4941, 5069, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_304 :
    m7bbco_00aba_evBoxOk 4 ⟨5069, 5197, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_305 :
    m7bbco_00aba_evBoxOk 4 ⟨5197, 5325, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_306 :
    m7bbco_00aba_evBoxOk 4 ⟨5325, 5453, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_307 :
    m7bbco_00aba_evBoxOk 4 ⟨5453, 5581, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_308 :
    m7bbco_00aba_evBoxOk 4 ⟨5581, 5709, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_309 :
    m7bbco_00aba_evBoxOk 4 ⟨5709, 5837, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_310 :
    m7bbco_00aba_evBoxOk 4 ⟨5837, 5965, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_311 :
    m7bbco_00aba_evBoxOk 4 ⟨5965, 6093, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_312 :
    m7bbco_00aba_evBoxOk 4 ⟨6093, 6221, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_313 :
    m7bbco_00aba_evBoxOk 4 ⟨6221, 6349, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_314 :
    m7bbco_00aba_evBoxOk 4 ⟨6349, 6477, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_315 :
    m7bbco_00aba_evBoxOk 4 ⟨6477, 6605, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_316 :
    m7bbco_00aba_evBoxOk 4 ⟨6605, 6733, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_317 :
    m7bbco_00aba_evBoxOk 4 ⟨6733, 6861, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_318 :
    m7bbco_00aba_evBoxOk 4 ⟨6861, 7117, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_319 :
    m7bbco_00aba_evBoxOk 4 ⟨7117, 7373, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_320 :
    m7bbco_00aba_evBoxOk 4 ⟨7373, 7629, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_321 :
    m7bbco_00aba_evBoxOk 4 ⟨7629, 7885, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_322 :
    m7bbco_00aba_evBoxOk 4 ⟨7885, 8141, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_323 :
    m7bbco_00aba_evBoxOk 4 ⟨8141, 8397, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_324 :
    m7bbco_00aba_evBoxOk 4 ⟨8397, 8653, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_325 :
    m7bbco_00aba_evBoxOk 4 ⟨8653, 8909, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_326 :
    m7bbco_00aba_evBoxOk 4 ⟨8909, 9165, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_327 :
    m7bbco_00aba_evBoxOk 4 ⟨9165, 9421, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_328 :
    m7bbco_00aba_evBoxOk 4 ⟨9421, 9677, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_329 :
    m7bbco_00aba_evBoxOk 4 ⟨9677, 9933, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_330 :
    m7bbco_00aba_evBoxOk 4 ⟨9933, 10189, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_331 :
    m7bbco_00aba_evBoxOk 4 ⟨10189, 10445, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_332 :
    m7bbco_00aba_evBoxOk 4 ⟨10445, 10701, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_333 :
    m7bbco_00aba_evBoxOk 4 ⟨10701, 10957, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_334 :
    m7bbco_00aba_evBoxOk 4 ⟨10957, 11213, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_335 :
    m7bbco_00aba_evBoxOk 4 ⟨11213, 11469, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_336 :
    m7bbco_00aba_evBoxOk 4 ⟨11469, 11981, 256, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_337 :
    m7bbco_00aba_evBoxOk 4 ⟨11981, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      1621 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      5 1 (m7bbco_00aba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_59 <|
  hr
private theorem m7bbco_00aba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      1933 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      1621 256 (m7bbco_00aba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_119 <|
  hr
private theorem m7bbco_00aba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      2361 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      1933 256 (m7bbco_00aba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_179 <|
  hr
private theorem m7bbco_00aba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      2693 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      2361 256 (m7bbco_00aba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_239 <|
  hr
private theorem m7bbco_00aba_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      4621 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      2693 256 (m7bbco_00aba_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_299 <|
  hr
private theorem m7bbco_00aba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      4621 256 m7bbco_00aba_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_ev4_337 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbco_00aba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_m11 m7bbco_00aba_m12 m7bbco_00aba_m22
      m7bbco_00aba_m11Col m7bbco_00aba_m12Col m7bbco_00aba_m22Col
      m7bbco_00aba_hsI m7bbco_00aba_hσI m7bbco_00aba_heI
      4 48 1
      5 1 m7bbco_00aba_ev4_boxes = true :=
  m7bbco_00aba_ev4_ok_s0 <|
  m7bbco_00aba_ev4_ok_s1 <|
  m7bbco_00aba_ev4_ok_s2 <|
  m7bbco_00aba_ev4_ok_s3 <|
  m7bbco_00aba_ev4_ok_s4 <|
  m7bbco_00aba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
