/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16babCore

/-!
# Mixed Even Chunk 2 for `[0.5165,0.517]x[1.2825,1.28375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8b_16bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bab_ev4_0 :
    m8b_16bab_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_1 :
    m8b_16bab_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_2 :
    m8b_16bab_evBoxOk 4 ⟨1283, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_3 :
    m8b_16bab_evBoxOk 4 ⟨1287, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_4 :
    m8b_16bab_evBoxOk 4 ⟨1291, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_5 :
    m8b_16bab_evBoxOk 4 ⟨1295, 1299, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_6 :
    m8b_16bab_evBoxOk 4 ⟨1299, 1303, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_7 :
    m8b_16bab_evBoxOk 4 ⟨1303, 1307, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_8 :
    m8b_16bab_evBoxOk 4 ⟨1307, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_9 :
    m8b_16bab_evBoxOk 4 ⟨1311, 1315, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_10 :
    m8b_16bab_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_11 :
    m8b_16bab_evBoxOk 4 ⟨1317, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_12 :
    m8b_16bab_evBoxOk 4 ⟨1319, 1321, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_13 :
    m8b_16bab_evBoxOk 4 ⟨1321, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_14 :
    m8b_16bab_evBoxOk 4 ⟨1323, 1327, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_15 :
    m8b_16bab_evBoxOk 4 ⟨1327, 1331, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_16 :
    m8b_16bab_evBoxOk 4 ⟨1331, 1335, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_17 :
    m8b_16bab_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_18 :
    m8b_16bab_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_19 :
    m8b_16bab_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_20 :
    m8b_16bab_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_21 :
    m8b_16bab_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_22 :
    m8b_16bab_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_23 :
    m8b_16bab_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_24 :
    m8b_16bab_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_25 :
    m8b_16bab_evBoxOk 4 ⟨1367, 1371, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_26 :
    m8b_16bab_evBoxOk 4 ⟨1371, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_27 :
    m8b_16bab_evBoxOk 4 ⟨1379, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_28 :
    m8b_16bab_evBoxOk 4 ⟨1387, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_29 :
    m8b_16bab_evBoxOk 4 ⟨1395, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_30 :
    m8b_16bab_evBoxOk 4 ⟨1403, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_31 :
    m8b_16bab_evBoxOk 4 ⟨1411, 1419, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_32 :
    m8b_16bab_evBoxOk 4 ⟨1419, 1427, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_33 :
    m8b_16bab_evBoxOk 4 ⟨1427, 1435, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_34 :
    m8b_16bab_evBoxOk 4 ⟨1435, 1443, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_35 :
    m8b_16bab_evBoxOk 4 ⟨1443, 1451, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_36 :
    m8b_16bab_evBoxOk 4 ⟨1451, 1459, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_37 :
    m8b_16bab_evBoxOk 4 ⟨1459, 1467, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_38 :
    m8b_16bab_evBoxOk 4 ⟨1467, 1475, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_39 :
    m8b_16bab_evBoxOk 4 ⟨1475, 1483, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_40 :
    m8b_16bab_evBoxOk 4 ⟨1483, 1491, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_41 :
    m8b_16bab_evBoxOk 4 ⟨1491, 1499, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_42 :
    m8b_16bab_evBoxOk 4 ⟨1499, 1507, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_43 :
    m8b_16bab_evBoxOk 4 ⟨1507, 1515, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_44 :
    m8b_16bab_evBoxOk 4 ⟨1515, 1523, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_45 :
    m8b_16bab_evBoxOk 4 ⟨1523, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_46 :
    m8b_16bab_evBoxOk 4 ⟨1531, 1539, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_47 :
    m8b_16bab_evBoxOk 4 ⟨1539, 1547, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_48 :
    m8b_16bab_evBoxOk 4 ⟨1547, 1555, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_49 :
    m8b_16bab_evBoxOk 4 ⟨1555, 1563, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_50 :
    m8b_16bab_evBoxOk 4 ⟨1563, 1571, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_51 :
    m8b_16bab_evBoxOk 4 ⟨1571, 1579, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_52 :
    m8b_16bab_evBoxOk 4 ⟨1579, 1587, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_53 :
    m8b_16bab_evBoxOk 4 ⟨1587, 1595, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_54 :
    m8b_16bab_evBoxOk 4 ⟨1595, 1603, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_55 :
    m8b_16bab_evBoxOk 4 ⟨1603, 1611, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_56 :
    m8b_16bab_evBoxOk 4 ⟨1611, 1619, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_57 :
    m8b_16bab_evBoxOk 4 ⟨1619, 1627, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_58 :
    m8b_16bab_evBoxOk 4 ⟨1627, 1635, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_59 :
    m8b_16bab_evBoxOk 4 ⟨1635, 1643, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_60 :
    m8b_16bab_evBoxOk 4 ⟨1643, 1651, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_61 :
    m8b_16bab_evBoxOk 4 ⟨1651, 1659, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_62 :
    m8b_16bab_evBoxOk 4 ⟨1659, 1667, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_63 :
    m8b_16bab_evBoxOk 4 ⟨1667, 1675, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_64 :
    m8b_16bab_evBoxOk 4 ⟨1675, 1683, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_65 :
    m8b_16bab_evBoxOk 4 ⟨1683, 1691, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_66 :
    m8b_16bab_evBoxOk 4 ⟨1691, 1699, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_67 :
    m8b_16bab_evBoxOk 4 ⟨1699, 1707, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_68 :
    m8b_16bab_evBoxOk 4 ⟨1707, 1715, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_69 :
    m8b_16bab_evBoxOk 4 ⟨1715, 1723, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_70 :
    m8b_16bab_evBoxOk 4 ⟨1723, 1731, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_71 :
    m8b_16bab_evBoxOk 4 ⟨1731, 1739, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_72 :
    m8b_16bab_evBoxOk 4 ⟨1739, 1747, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_73 :
    m8b_16bab_evBoxOk 4 ⟨1747, 1755, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_74 :
    m8b_16bab_evBoxOk 4 ⟨1755, 1763, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_75 :
    m8b_16bab_evBoxOk 4 ⟨1763, 1771, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_76 :
    m8b_16bab_evBoxOk 4 ⟨1771, 1779, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_77 :
    m8b_16bab_evBoxOk 4 ⟨1779, 1787, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_78 :
    m8b_16bab_evBoxOk 4 ⟨1787, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_79 :
    m8b_16bab_evBoxOk 4 ⟨1795, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_80 :
    m8b_16bab_evBoxOk 4 ⟨1803, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_81 :
    m8b_16bab_evBoxOk 4 ⟨1811, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_82 :
    m8b_16bab_evBoxOk 4 ⟨1819, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_83 :
    m8b_16bab_evBoxOk 4 ⟨1827, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_84 :
    m8b_16bab_evBoxOk 4 ⟨1835, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_85 :
    m8b_16bab_evBoxOk 4 ⟨1843, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_86 :
    m8b_16bab_evBoxOk 4 ⟨1851, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_87 :
    m8b_16bab_evBoxOk 4 ⟨1859, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_88 :
    m8b_16bab_evBoxOk 4 ⟨1867, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_89 :
    m8b_16bab_evBoxOk 4 ⟨1875, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_90 :
    m8b_16bab_evBoxOk 4 ⟨1883, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_91 :
    m8b_16bab_evBoxOk 4 ⟨1891, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_92 :
    m8b_16bab_evBoxOk 4 ⟨1899, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_93 :
    m8b_16bab_evBoxOk 4 ⟨1907, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_94 :
    m8b_16bab_evBoxOk 4 ⟨1915, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_95 :
    m8b_16bab_evBoxOk 4 ⟨1923, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_96 :
    m8b_16bab_evBoxOk 4 ⟨1931, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_97 :
    m8b_16bab_evBoxOk 4 ⟨1939, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_98 :
    m8b_16bab_evBoxOk 4 ⟨1947, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_99 :
    m8b_16bab_evBoxOk 4 ⟨1955, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_100 :
    m8b_16bab_evBoxOk 4 ⟨1963, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_101 :
    m8b_16bab_evBoxOk 4 ⟨1971, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_102 :
    m8b_16bab_evBoxOk 4 ⟨1979, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_103 :
    m8b_16bab_evBoxOk 4 ⟨1987, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_104 :
    m8b_16bab_evBoxOk 4 ⟨1995, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_105 :
    m8b_16bab_evBoxOk 4 ⟨2003, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_106 :
    m8b_16bab_evBoxOk 4 ⟨2011, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_107 :
    m8b_16bab_evBoxOk 4 ⟨2019, 2027, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_108 :
    m8b_16bab_evBoxOk 4 ⟨2027, 2035, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_109 :
    m8b_16bab_evBoxOk 4 ⟨2035, 2043, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_110 :
    m8b_16bab_evBoxOk 4 ⟨2043, 2051, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_111 :
    m8b_16bab_evBoxOk 4 ⟨2051, 2059, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_112 :
    m8b_16bab_evBoxOk 4 ⟨2059, 2067, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_113 :
    m8b_16bab_evBoxOk 4 ⟨2067, 2075, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_114 :
    m8b_16bab_evBoxOk 4 ⟨2075, 2083, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_115 :
    m8b_16bab_evBoxOk 4 ⟨2083, 2091, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_116 :
    m8b_16bab_evBoxOk 4 ⟨2091, 2099, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_117 :
    m8b_16bab_evBoxOk 4 ⟨2099, 2107, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_118 :
    m8b_16bab_evBoxOk 4 ⟨2107, 2115, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_119 :
    m8b_16bab_evBoxOk 4 ⟨2115, 2123, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_120 :
    m8b_16bab_evBoxOk 4 ⟨2123, 2131, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_121 :
    m8b_16bab_evBoxOk 4 ⟨2131, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_122 :
    m8b_16bab_evBoxOk 4 ⟨2139, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_123 :
    m8b_16bab_evBoxOk 4 ⟨2147, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_124 :
    m8b_16bab_evBoxOk 4 ⟨2155, 2163, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_125 :
    m8b_16bab_evBoxOk 4 ⟨2163, 2171, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_126 :
    m8b_16bab_evBoxOk 4 ⟨2171, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_127 :
    m8b_16bab_evBoxOk 4 ⟨2179, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_128 :
    m8b_16bab_evBoxOk 4 ⟨2187, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_129 :
    m8b_16bab_evBoxOk 4 ⟨2195, 2203, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_130 :
    m8b_16bab_evBoxOk 4 ⟨2203, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_131 :
    m8b_16bab_evBoxOk 4 ⟨2211, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_132 :
    m8b_16bab_evBoxOk 4 ⟨2219, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_133 :
    m8b_16bab_evBoxOk 4 ⟨2227, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_134 :
    m8b_16bab_evBoxOk 4 ⟨2235, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_135 :
    m8b_16bab_evBoxOk 4 ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_136 :
    m8b_16bab_evBoxOk 4 ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_137 :
    m8b_16bab_evBoxOk 4 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_138 :
    m8b_16bab_evBoxOk 4 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_139 :
    m8b_16bab_evBoxOk 4 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_140 :
    m8b_16bab_evBoxOk 4 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_141 :
    m8b_16bab_evBoxOk 4 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_142 :
    m8b_16bab_evBoxOk 4 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_143 :
    m8b_16bab_evBoxOk 4 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_144 :
    m8b_16bab_evBoxOk 4 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_145 :
    m8b_16bab_evBoxOk 4 ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_146 :
    m8b_16bab_evBoxOk 4 ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_147 :
    m8b_16bab_evBoxOk 4 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_148 :
    m8b_16bab_evBoxOk 4 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_149 :
    m8b_16bab_evBoxOk 4 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_150 :
    m8b_16bab_evBoxOk 4 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_151 :
    m8b_16bab_evBoxOk 4 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_152 :
    m8b_16bab_evBoxOk 4 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_153 :
    m8b_16bab_evBoxOk 4 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_154 :
    m8b_16bab_evBoxOk 4 ⟨2395, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_155 :
    m8b_16bab_evBoxOk 4 ⟨2403, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_156 :
    m8b_16bab_evBoxOk 4 ⟨2411, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_157 :
    m8b_16bab_evBoxOk 4 ⟨2419, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_158 :
    m8b_16bab_evBoxOk 4 ⟨2427, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_159 :
    m8b_16bab_evBoxOk 4 ⟨2435, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_160 :
    m8b_16bab_evBoxOk 4 ⟨2443, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_161 :
    m8b_16bab_evBoxOk 4 ⟨2451, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_162 :
    m8b_16bab_evBoxOk 4 ⟨2459, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_163 :
    m8b_16bab_evBoxOk 4 ⟨2467, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_164 :
    m8b_16bab_evBoxOk 4 ⟨2475, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_165 :
    m8b_16bab_evBoxOk 4 ⟨2483, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_166 :
    m8b_16bab_evBoxOk 4 ⟨2491, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_167 :
    m8b_16bab_evBoxOk 4 ⟨2499, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_168 :
    m8b_16bab_evBoxOk 4 ⟨2507, 2515, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_169 :
    m8b_16bab_evBoxOk 4 ⟨2515, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_170 :
    m8b_16bab_evBoxOk 4 ⟨2523, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_171 :
    m8b_16bab_evBoxOk 4 ⟨2531, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_172 :
    m8b_16bab_evBoxOk 4 ⟨2539, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_173 :
    m8b_16bab_evBoxOk 4 ⟨2547, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_174 :
    m8b_16bab_evBoxOk 4 ⟨2555, 2563, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_175 :
    m8b_16bab_evBoxOk 4 ⟨2563, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_176 :
    m8b_16bab_evBoxOk 4 ⟨2579, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_177 :
    m8b_16bab_evBoxOk 4 ⟨2595, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_178 :
    m8b_16bab_evBoxOk 4 ⟨2611, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_179 :
    m8b_16bab_evBoxOk 4 ⟨2627, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_180 :
    m8b_16bab_evBoxOk 4 ⟨2643, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_181 :
    m8b_16bab_evBoxOk 4 ⟨2659, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_182 :
    m8b_16bab_evBoxOk 4 ⟨2675, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_183 :
    m8b_16bab_evBoxOk 4 ⟨2691, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_184 :
    m8b_16bab_evBoxOk 4 ⟨2707, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_185 :
    m8b_16bab_evBoxOk 4 ⟨2723, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_186 :
    m8b_16bab_evBoxOk 4 ⟨2739, 2755, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_187 :
    m8b_16bab_evBoxOk 4 ⟨2755, 2771, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_188 :
    m8b_16bab_evBoxOk 4 ⟨2771, 2787, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_189 :
    m8b_16bab_evBoxOk 4 ⟨2787, 2803, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_190 :
    m8b_16bab_evBoxOk 4 ⟨2803, 2819, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_191 :
    m8b_16bab_evBoxOk 4 ⟨2819, 2835, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_192 :
    m8b_16bab_evBoxOk 4 ⟨2835, 2851, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_193 :
    m8b_16bab_evBoxOk 4 ⟨2851, 2867, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_194 :
    m8b_16bab_evBoxOk 4 ⟨2867, 2883, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_195 :
    m8b_16bab_evBoxOk 4 ⟨2883, 2899, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_196 :
    m8b_16bab_evBoxOk 4 ⟨2899, 2915, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_197 :
    m8b_16bab_evBoxOk 4 ⟨2915, 2931, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_198 :
    m8b_16bab_evBoxOk 4 ⟨2931, 2947, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_199 :
    m8b_16bab_evBoxOk 4 ⟨2947, 2963, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_200 :
    m8b_16bab_evBoxOk 4 ⟨2963, 2979, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_201 :
    m8b_16bab_evBoxOk 4 ⟨2979, 2995, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_202 :
    m8b_16bab_evBoxOk 4 ⟨2995, 3011, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_203 :
    m8b_16bab_evBoxOk 4 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_204 :
    m8b_16bab_evBoxOk 4 ⟨3027, 3059, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_205 :
    m8b_16bab_evBoxOk 4 ⟨3059, 3091, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_206 :
    m8b_16bab_evBoxOk 4 ⟨3091, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_207 :
    m8b_16bab_evBoxOk 4 ⟨3123, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_208 :
    m8b_16bab_evBoxOk 4 ⟨3155, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_209 :
    m8b_16bab_evBoxOk 4 ⟨3187, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_210 :
    m8b_16bab_evBoxOk 4 ⟨3219, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_211 :
    m8b_16bab_evBoxOk 4 ⟨3251, 3283, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_212 :
    m8b_16bab_evBoxOk 4 ⟨3283, 3315, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_213 :
    m8b_16bab_evBoxOk 4 ⟨3315, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_214 :
    m8b_16bab_evBoxOk 4 ⟨3347, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_215 :
    m8b_16bab_evBoxOk 4 ⟨3379, 3411, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_216 :
    m8b_16bab_evBoxOk 4 ⟨3411, 3443, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_217 :
    m8b_16bab_evBoxOk 4 ⟨3443, 3475, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_218 :
    m8b_16bab_evBoxOk 4 ⟨3475, 3507, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_219 :
    m8b_16bab_evBoxOk 4 ⟨3507, 3539, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_220 :
    m8b_16bab_evBoxOk 4 ⟨3539, 3571, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_221 :
    m8b_16bab_evBoxOk 4 ⟨3571, 3603, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_222 :
    m8b_16bab_evBoxOk 4 ⟨3603, 3635, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_223 :
    m8b_16bab_evBoxOk 4 ⟨3635, 3667, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_224 :
    m8b_16bab_evBoxOk 4 ⟨3667, 3699, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_225 :
    m8b_16bab_evBoxOk 4 ⟨3699, 3731, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_226 :
    m8b_16bab_evBoxOk 4 ⟨3731, 3763, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_227 :
    m8b_16bab_evBoxOk 4 ⟨3763, 3827, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_228 :
    m8b_16bab_evBoxOk 4 ⟨3827, 3891, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_229 :
    m8b_16bab_evBoxOk 4 ⟨3891, 3955, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_230 :
    m8b_16bab_evBoxOk 4 ⟨3955, 4019, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_231 :
    m8b_16bab_evBoxOk 4 ⟨4019, 4083, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_232 :
    m8b_16bab_evBoxOk 4 ⟨4083, 4147, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_233 :
    m8b_16bab_evBoxOk 4 ⟨4147, 4211, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_234 :
    m8b_16bab_evBoxOk 4 ⟨4211, 4275, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_235 :
    m8b_16bab_evBoxOk 4 ⟨4275, 4339, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_236 :
    m8b_16bab_evBoxOk 4 ⟨4339, 4403, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_237 :
    m8b_16bab_evBoxOk 4 ⟨4403, 4467, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_238 :
    m8b_16bab_evBoxOk 4 ⟨4467, 4531, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_239 :
    m8b_16bab_evBoxOk 4 ⟨4531, 4595, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_240 :
    m8b_16bab_evBoxOk 4 ⟨4595, 4659, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_241 :
    m8b_16bab_evBoxOk 4 ⟨4659, 4723, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_242 :
    m8b_16bab_evBoxOk 4 ⟨4723, 4787, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_243 :
    m8b_16bab_evBoxOk 4 ⟨4787, 4851, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_244 :
    m8b_16bab_evBoxOk 4 ⟨4851, 4915, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_245 :
    m8b_16bab_evBoxOk 4 ⟨4915, 4979, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_246 :
    m8b_16bab_evBoxOk 4 ⟨4979, 5043, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_247 :
    m8b_16bab_evBoxOk 4 ⟨5043, 5107, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_248 :
    m8b_16bab_evBoxOk 4 ⟨5107, 5235, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_249 :
    m8b_16bab_evBoxOk 4 ⟨5235, 5363, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_250 :
    m8b_16bab_evBoxOk 4 ⟨5363, 5491, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_251 :
    m8b_16bab_evBoxOk 4 ⟨5491, 5619, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_252 :
    m8b_16bab_evBoxOk 4 ⟨5619, 5747, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_253 :
    m8b_16bab_evBoxOk 4 ⟨5747, 5875, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_254 :
    m8b_16bab_evBoxOk 4 ⟨5875, 6003, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_255 :
    m8b_16bab_evBoxOk 4 ⟨6003, 6131, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_256 :
    m8b_16bab_evBoxOk 4 ⟨6131, 6259, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_257 :
    m8b_16bab_evBoxOk 4 ⟨6259, 6387, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_258 :
    m8b_16bab_evBoxOk 4 ⟨6387, 6515, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_259 :
    m8b_16bab_evBoxOk 4 ⟨6515, 6643, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_260 :
    m8b_16bab_evBoxOk 4 ⟨6643, 6771, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_261 :
    m8b_16bab_evBoxOk 4 ⟨6771, 6899, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_262 :
    m8b_16bab_evBoxOk 4 ⟨6899, 7027, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_263 :
    m8b_16bab_evBoxOk 4 ⟨7027, 7155, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_264 :
    m8b_16bab_evBoxOk 4 ⟨7155, 7283, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_265 :
    m8b_16bab_evBoxOk 4 ⟨7283, 7411, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_266 :
    m8b_16bab_evBoxOk 4 ⟨7411, 7539, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_267 :
    m8b_16bab_evBoxOk 4 ⟨7539, 7667, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_268 :
    m8b_16bab_evBoxOk 4 ⟨7667, 7795, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_269 :
    m8b_16bab_evBoxOk 4 ⟨7795, 8051, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_270 :
    m8b_16bab_evBoxOk 4 ⟨8051, 8307, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_271 :
    m8b_16bab_evBoxOk 4 ⟨8307, 8563, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_272 :
    m8b_16bab_evBoxOk 4 ⟨8563, 8819, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_273 :
    m8b_16bab_evBoxOk 4 ⟨8819, 9075, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_274 :
    m8b_16bab_evBoxOk 4 ⟨9075, 9331, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_275 :
    m8b_16bab_evBoxOk 4 ⟨9331, 9587, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_276 :
    m8b_16bab_evBoxOk 4 ⟨9587, 9843, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_277 :
    m8b_16bab_evBoxOk 4 ⟨9843, 10099, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_278 :
    m8b_16bab_evBoxOk 4 ⟨10099, 10355, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_279 :
    m8b_16bab_evBoxOk 4 ⟨10355, 10611, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_280 :
    m8b_16bab_evBoxOk 4 ⟨10611, 10867, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_281 :
    m8b_16bab_evBoxOk 4 ⟨10867, 11123, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_282 :
    m8b_16bab_evBoxOk 4 ⟨11123, 11379, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_283 :
    m8b_16bab_evBoxOk 4 ⟨11379, 11635, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_284 :
    m8b_16bab_evBoxOk 4 ⟨11635, 11891, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_285 :
    m8b_16bab_evBoxOk 4 ⟨11891, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_16bab_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      1643 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      5 1 (m8b_16bab_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_59 <|
  hr
private theorem m8b_16bab_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      2123 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      1643 256 (m8b_16bab_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_119 <|
  hr
private theorem m8b_16bab_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      2643 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      2123 256 (m8b_16bab_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_179 <|
  hr
private theorem m8b_16bab_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      4595 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      2643 256 (m8b_16bab_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_239 <|
  hr
private theorem m8b_16bab_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      4595 256 m8b_16bab_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_ev4_285 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_16bab_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_m11 m8b_16bab_m12 m8b_16bab_m22
      m8b_16bab_m11Col m8b_16bab_m12Col m8b_16bab_m22Col
      m8b_16bab_hsI m8b_16bab_hσI m8b_16bab_heI
      4 48 1
      5 1 m8b_16bab_ev4_boxes = true :=
  m8b_16bab_ev4_ok_s0 <|
  m8b_16bab_ev4_ok_s1 <|
  m8b_16bab_ev4_ok_s2 <|
  m8b_16bab_ev4_ok_s3 <|
  m8b_16bab_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
