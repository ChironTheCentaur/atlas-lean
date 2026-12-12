/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08bCore

/-!
# Mixed Even Chunk 2 for `[0.5165,0.517]x[1.378,1.3785]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9sc_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_08b_ev4_0 :
    m9sc_08b_evBoxOk 4 ⟨1280, 1281, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_1 :
    m9sc_08b_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_2 :
    m9sc_08b_evBoxOk 4 ⟨1283, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_3 :
    m9sc_08b_evBoxOk 4 ⟨1287, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_4 :
    m9sc_08b_evBoxOk 4 ⟨1291, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_5 :
    m9sc_08b_evBoxOk 4 ⟨1295, 1303, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_6 :
    m9sc_08b_evBoxOk 4 ⟨1303, 1307, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_7 :
    m9sc_08b_evBoxOk 4 ⟨1307, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_8 :
    m9sc_08b_evBoxOk 4 ⟨1311, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_9 :
    m9sc_08b_evBoxOk 4 ⟨1315, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_10 :
    m9sc_08b_evBoxOk 4 ⟨1319, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_11 :
    m9sc_08b_evBoxOk 4 ⟨1323, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_12 :
    m9sc_08b_evBoxOk 4 ⟨1327, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_13 :
    m9sc_08b_evBoxOk 4 ⟨1331, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_14 :
    m9sc_08b_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_15 :
    m9sc_08b_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_16 :
    m9sc_08b_evBoxOk 4 ⟨1343, 1347, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_17 :
    m9sc_08b_evBoxOk 4 ⟨1347, 1351, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_18 :
    m9sc_08b_evBoxOk 4 ⟨1351, 1353, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_19 :
    m9sc_08b_evBoxOk 4 ⟨1353, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_20 :
    m9sc_08b_evBoxOk 4 ⟨1355, 1357, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_21 :
    m9sc_08b_evBoxOk 4 ⟨1357, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_22 :
    m9sc_08b_evBoxOk 4 ⟨1359, 1361, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_23 :
    m9sc_08b_evBoxOk 4 ⟨1361, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_24 :
    m9sc_08b_evBoxOk 4 ⟨1363, 1365, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_25 :
    m9sc_08b_evBoxOk 4 ⟨1365, 1367, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_26 :
    m9sc_08b_evBoxOk 4 ⟨1367, 1369, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_27 :
    m9sc_08b_evBoxOk 4 ⟨1369, 1371, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_28 :
    m9sc_08b_evBoxOk 4 ⟨1371, 1373, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_29 :
    m9sc_08b_evBoxOk 4 ⟨1373, 1375, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_30 :
    m9sc_08b_evBoxOk 4 ⟨1375, 1377, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_31 :
    m9sc_08b_evBoxOk 4 ⟨1377, 1379, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_32 :
    m9sc_08b_evBoxOk 4 ⟨1379, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_33 :
    m9sc_08b_evBoxOk 4 ⟨1381, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_34 :
    m9sc_08b_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_35 :
    m9sc_08b_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_36 :
    m9sc_08b_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_37 :
    m9sc_08b_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_38 :
    m9sc_08b_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_39 :
    m9sc_08b_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_40 :
    m9sc_08b_evBoxOk 4 ⟨1395, 1399, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_41 :
    m9sc_08b_evBoxOk 4 ⟨1399, 1403, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_42 :
    m9sc_08b_evBoxOk 4 ⟨1403, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_43 :
    m9sc_08b_evBoxOk 4 ⟨1407, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_44 :
    m9sc_08b_evBoxOk 4 ⟨1411, 1415, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_45 :
    m9sc_08b_evBoxOk 4 ⟨1415, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_46 :
    m9sc_08b_evBoxOk 4 ⟨1419, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_47 :
    m9sc_08b_evBoxOk 4 ⟨1423, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_48 :
    m9sc_08b_evBoxOk 4 ⟨1427, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_49 :
    m9sc_08b_evBoxOk 4 ⟨1431, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_50 :
    m9sc_08b_evBoxOk 4 ⟨1435, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_51 :
    m9sc_08b_evBoxOk 4 ⟨1439, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_52 :
    m9sc_08b_evBoxOk 4 ⟨1443, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_53 :
    m9sc_08b_evBoxOk 4 ⟨1447, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_54 :
    m9sc_08b_evBoxOk 4 ⟨1451, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_55 :
    m9sc_08b_evBoxOk 4 ⟨1455, 1459, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_56 :
    m9sc_08b_evBoxOk 4 ⟨1459, 1463, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_57 :
    m9sc_08b_evBoxOk 4 ⟨1463, 1467, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_58 :
    m9sc_08b_evBoxOk 4 ⟨1467, 1471, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_59 :
    m9sc_08b_evBoxOk 4 ⟨1471, 1475, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_60 :
    m9sc_08b_evBoxOk 4 ⟨1475, 1479, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_61 :
    m9sc_08b_evBoxOk 4 ⟨1479, 1483, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_62 :
    m9sc_08b_evBoxOk 4 ⟨1483, 1487, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_63 :
    m9sc_08b_evBoxOk 4 ⟨1487, 1491, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_64 :
    m9sc_08b_evBoxOk 4 ⟨1491, 1495, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_65 :
    m9sc_08b_evBoxOk 4 ⟨1495, 1499, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_66 :
    m9sc_08b_evBoxOk 4 ⟨1499, 1503, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_67 :
    m9sc_08b_evBoxOk 4 ⟨1503, 1507, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_68 :
    m9sc_08b_evBoxOk 4 ⟨1507, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_69 :
    m9sc_08b_evBoxOk 4 ⟨1511, 1515, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_70 :
    m9sc_08b_evBoxOk 4 ⟨1515, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_71 :
    m9sc_08b_evBoxOk 4 ⟨1519, 1523, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_72 :
    m9sc_08b_evBoxOk 4 ⟨1523, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_73 :
    m9sc_08b_evBoxOk 4 ⟨1527, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_74 :
    m9sc_08b_evBoxOk 4 ⟨1531, 1535, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_75 :
    m9sc_08b_evBoxOk 4 ⟨1535, 1539, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_76 :
    m9sc_08b_evBoxOk 4 ⟨1539, 1543, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_77 :
    m9sc_08b_evBoxOk 4 ⟨1543, 1547, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_78 :
    m9sc_08b_evBoxOk 4 ⟨1547, 1551, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_79 :
    m9sc_08b_evBoxOk 4 ⟨1551, 1555, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_80 :
    m9sc_08b_evBoxOk 4 ⟨1555, 1559, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_81 :
    m9sc_08b_evBoxOk 4 ⟨1559, 1563, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_82 :
    m9sc_08b_evBoxOk 4 ⟨1563, 1567, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_83 :
    m9sc_08b_evBoxOk 4 ⟨1567, 1571, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_84 :
    m9sc_08b_evBoxOk 4 ⟨1571, 1575, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_85 :
    m9sc_08b_evBoxOk 4 ⟨1575, 1579, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_86 :
    m9sc_08b_evBoxOk 4 ⟨1579, 1583, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_87 :
    m9sc_08b_evBoxOk 4 ⟨1583, 1587, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_88 :
    m9sc_08b_evBoxOk 4 ⟨1587, 1591, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_89 :
    m9sc_08b_evBoxOk 4 ⟨1591, 1595, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_90 :
    m9sc_08b_evBoxOk 4 ⟨1595, 1599, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_91 :
    m9sc_08b_evBoxOk 4 ⟨1599, 1603, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_92 :
    m9sc_08b_evBoxOk 4 ⟨1603, 1607, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_93 :
    m9sc_08b_evBoxOk 4 ⟨1607, 1611, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_94 :
    m9sc_08b_evBoxOk 4 ⟨1611, 1615, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_95 :
    m9sc_08b_evBoxOk 4 ⟨1615, 1619, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_96 :
    m9sc_08b_evBoxOk 4 ⟨1619, 1623, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_97 :
    m9sc_08b_evBoxOk 4 ⟨1623, 1627, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_98 :
    m9sc_08b_evBoxOk 4 ⟨1627, 1631, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_99 :
    m9sc_08b_evBoxOk 4 ⟨1631, 1635, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_100 :
    m9sc_08b_evBoxOk 4 ⟨1635, 1639, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_101 :
    m9sc_08b_evBoxOk 4 ⟨1639, 1643, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_102 :
    m9sc_08b_evBoxOk 4 ⟨1643, 1647, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_103 :
    m9sc_08b_evBoxOk 4 ⟨1647, 1651, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_104 :
    m9sc_08b_evBoxOk 4 ⟨1651, 1655, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_105 :
    m9sc_08b_evBoxOk 4 ⟨1655, 1663, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_106 :
    m9sc_08b_evBoxOk 4 ⟨1663, 1671, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_107 :
    m9sc_08b_evBoxOk 4 ⟨1671, 1679, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_108 :
    m9sc_08b_evBoxOk 4 ⟨1679, 1687, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_109 :
    m9sc_08b_evBoxOk 4 ⟨1687, 1695, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_110 :
    m9sc_08b_evBoxOk 4 ⟨1695, 1703, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_111 :
    m9sc_08b_evBoxOk 4 ⟨1703, 1711, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_112 :
    m9sc_08b_evBoxOk 4 ⟨1711, 1719, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_113 :
    m9sc_08b_evBoxOk 4 ⟨1719, 1727, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_114 :
    m9sc_08b_evBoxOk 4 ⟨1727, 1735, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_115 :
    m9sc_08b_evBoxOk 4 ⟨1735, 1743, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_116 :
    m9sc_08b_evBoxOk 4 ⟨1743, 1747, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_117 :
    m9sc_08b_evBoxOk 4 ⟨1747, 1751, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_118 :
    m9sc_08b_evBoxOk 4 ⟨1751, 1755, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_119 :
    m9sc_08b_evBoxOk 4 ⟨1755, 1759, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_120 :
    m9sc_08b_evBoxOk 4 ⟨1759, 1763, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_121 :
    m9sc_08b_evBoxOk 4 ⟨1763, 1767, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_122 :
    m9sc_08b_evBoxOk 4 ⟨1767, 1771, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_123 :
    m9sc_08b_evBoxOk 4 ⟨1771, 1775, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_124 :
    m9sc_08b_evBoxOk 4 ⟨1775, 1779, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_125 :
    m9sc_08b_evBoxOk 4 ⟨1779, 1783, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_126 :
    m9sc_08b_evBoxOk 4 ⟨1783, 1787, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_127 :
    m9sc_08b_evBoxOk 4 ⟨1787, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_128 :
    m9sc_08b_evBoxOk 4 ⟨1791, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_129 :
    m9sc_08b_evBoxOk 4 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_130 :
    m9sc_08b_evBoxOk 4 ⟨1799, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_131 :
    m9sc_08b_evBoxOk 4 ⟨1803, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_132 :
    m9sc_08b_evBoxOk 4 ⟨1807, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_133 :
    m9sc_08b_evBoxOk 4 ⟨1811, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_134 :
    m9sc_08b_evBoxOk 4 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_135 :
    m9sc_08b_evBoxOk 4 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_136 :
    m9sc_08b_evBoxOk 4 ⟨1823, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_137 :
    m9sc_08b_evBoxOk 4 ⟨1827, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_138 :
    m9sc_08b_evBoxOk 4 ⟨1831, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_139 :
    m9sc_08b_evBoxOk 4 ⟨1835, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_140 :
    m9sc_08b_evBoxOk 4 ⟨1839, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_141 :
    m9sc_08b_evBoxOk 4 ⟨1843, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_142 :
    m9sc_08b_evBoxOk 4 ⟨1847, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_143 :
    m9sc_08b_evBoxOk 4 ⟨1851, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_144 :
    m9sc_08b_evBoxOk 4 ⟨1855, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_145 :
    m9sc_08b_evBoxOk 4 ⟨1859, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_146 :
    m9sc_08b_evBoxOk 4 ⟨1863, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_147 :
    m9sc_08b_evBoxOk 4 ⟨1867, 1871, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_148 :
    m9sc_08b_evBoxOk 4 ⟨1871, 1875, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_149 :
    m9sc_08b_evBoxOk 4 ⟨1875, 1879, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_150 :
    m9sc_08b_evBoxOk 4 ⟨1879, 1883, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_151 :
    m9sc_08b_evBoxOk 4 ⟨1883, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_152 :
    m9sc_08b_evBoxOk 4 ⟨1885, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_153 :
    m9sc_08b_evBoxOk 4 ⟨1887, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_154 :
    m9sc_08b_evBoxOk 4 ⟨1889, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_155 :
    m9sc_08b_evBoxOk 4 ⟨1891, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_156 :
    m9sc_08b_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_157 :
    m9sc_08b_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_158 :
    m9sc_08b_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_159 :
    m9sc_08b_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_160 :
    m9sc_08b_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_161 :
    m9sc_08b_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_162 :
    m9sc_08b_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_163 :
    m9sc_08b_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_164 :
    m9sc_08b_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_165 :
    m9sc_08b_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_166 :
    m9sc_08b_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_167 :
    m9sc_08b_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_168 :
    m9sc_08b_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_169 :
    m9sc_08b_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_170 :
    m9sc_08b_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_171 :
    m9sc_08b_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_172 :
    m9sc_08b_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_173 :
    m9sc_08b_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_174 :
    m9sc_08b_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_175 :
    m9sc_08b_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_176 :
    m9sc_08b_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_177 :
    m9sc_08b_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_178 :
    m9sc_08b_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_179 :
    m9sc_08b_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_180 :
    m9sc_08b_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_181 :
    m9sc_08b_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_182 :
    m9sc_08b_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_183 :
    m9sc_08b_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_184 :
    m9sc_08b_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_185 :
    m9sc_08b_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_186 :
    m9sc_08b_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_187 :
    m9sc_08b_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_188 :
    m9sc_08b_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_189 :
    m9sc_08b_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_190 :
    m9sc_08b_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_191 :
    m9sc_08b_evBoxOk 4 ⟨1963, 1967, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_192 :
    m9sc_08b_evBoxOk 4 ⟨1967, 1971, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_193 :
    m9sc_08b_evBoxOk 4 ⟨1971, 1975, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_194 :
    m9sc_08b_evBoxOk 4 ⟨1975, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_195 :
    m9sc_08b_evBoxOk 4 ⟨1979, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_196 :
    m9sc_08b_evBoxOk 4 ⟨1983, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_197 :
    m9sc_08b_evBoxOk 4 ⟨1987, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_198 :
    m9sc_08b_evBoxOk 4 ⟨1991, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_199 :
    m9sc_08b_evBoxOk 4 ⟨1995, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_200 :
    m9sc_08b_evBoxOk 4 ⟨1999, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_201 :
    m9sc_08b_evBoxOk 4 ⟨2003, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_202 :
    m9sc_08b_evBoxOk 4 ⟨2007, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_203 :
    m9sc_08b_evBoxOk 4 ⟨2011, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_204 :
    m9sc_08b_evBoxOk 4 ⟨2015, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_205 :
    m9sc_08b_evBoxOk 4 ⟨2019, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_206 :
    m9sc_08b_evBoxOk 4 ⟨2023, 2027, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_207 :
    m9sc_08b_evBoxOk 4 ⟨2027, 2031, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_208 :
    m9sc_08b_evBoxOk 4 ⟨2031, 2035, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_209 :
    m9sc_08b_evBoxOk 4 ⟨2035, 2039, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_210 :
    m9sc_08b_evBoxOk 4 ⟨2039, 2043, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_211 :
    m9sc_08b_evBoxOk 4 ⟨2043, 2047, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_212 :
    m9sc_08b_evBoxOk 4 ⟨2047, 2051, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_213 :
    m9sc_08b_evBoxOk 4 ⟨2051, 2055, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_214 :
    m9sc_08b_evBoxOk 4 ⟨2055, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_215 :
    m9sc_08b_evBoxOk 4 ⟨2059, 2063, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_216 :
    m9sc_08b_evBoxOk 4 ⟨2063, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_217 :
    m9sc_08b_evBoxOk 4 ⟨2067, 2071, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_218 :
    m9sc_08b_evBoxOk 4 ⟨2071, 2075, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_219 :
    m9sc_08b_evBoxOk 4 ⟨2075, 2079, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_220 :
    m9sc_08b_evBoxOk 4 ⟨2079, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_221 :
    m9sc_08b_evBoxOk 4 ⟨2083, 2087, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_222 :
    m9sc_08b_evBoxOk 4 ⟨2087, 2091, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_223 :
    m9sc_08b_evBoxOk 4 ⟨2091, 2095, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_224 :
    m9sc_08b_evBoxOk 4 ⟨2095, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_225 :
    m9sc_08b_evBoxOk 4 ⟨2099, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_226 :
    m9sc_08b_evBoxOk 4 ⟨2103, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_227 :
    m9sc_08b_evBoxOk 4 ⟨2107, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_228 :
    m9sc_08b_evBoxOk 4 ⟨2111, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_229 :
    m9sc_08b_evBoxOk 4 ⟨2115, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_230 :
    m9sc_08b_evBoxOk 4 ⟨2119, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_231 :
    m9sc_08b_evBoxOk 4 ⟨2123, 2131, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_232 :
    m9sc_08b_evBoxOk 4 ⟨2131, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_233 :
    m9sc_08b_evBoxOk 4 ⟨2139, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_234 :
    m9sc_08b_evBoxOk 4 ⟨2147, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_235 :
    m9sc_08b_evBoxOk 4 ⟨2155, 2163, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_236 :
    m9sc_08b_evBoxOk 4 ⟨2163, 2171, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_237 :
    m9sc_08b_evBoxOk 4 ⟨2171, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_238 :
    m9sc_08b_evBoxOk 4 ⟨2179, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_239 :
    m9sc_08b_evBoxOk 4 ⟨2187, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_240 :
    m9sc_08b_evBoxOk 4 ⟨2195, 2203, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_241 :
    m9sc_08b_evBoxOk 4 ⟨2203, 2211, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_242 :
    m9sc_08b_evBoxOk 4 ⟨2211, 2219, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_243 :
    m9sc_08b_evBoxOk 4 ⟨2219, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_244 :
    m9sc_08b_evBoxOk 4 ⟨2227, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_245 :
    m9sc_08b_evBoxOk 4 ⟨2235, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_246 :
    m9sc_08b_evBoxOk 4 ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_247 :
    m9sc_08b_evBoxOk 4 ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_248 :
    m9sc_08b_evBoxOk 4 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_249 :
    m9sc_08b_evBoxOk 4 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_250 :
    m9sc_08b_evBoxOk 4 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_251 :
    m9sc_08b_evBoxOk 4 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_252 :
    m9sc_08b_evBoxOk 4 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_253 :
    m9sc_08b_evBoxOk 4 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_254 :
    m9sc_08b_evBoxOk 4 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_255 :
    m9sc_08b_evBoxOk 4 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_256 :
    m9sc_08b_evBoxOk 4 ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_257 :
    m9sc_08b_evBoxOk 4 ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_258 :
    m9sc_08b_evBoxOk 4 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_259 :
    m9sc_08b_evBoxOk 4 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_260 :
    m9sc_08b_evBoxOk 4 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_261 :
    m9sc_08b_evBoxOk 4 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_262 :
    m9sc_08b_evBoxOk 4 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_263 :
    m9sc_08b_evBoxOk 4 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_264 :
    m9sc_08b_evBoxOk 4 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_265 :
    m9sc_08b_evBoxOk 4 ⟨2395, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_266 :
    m9sc_08b_evBoxOk 4 ⟨2403, 2411, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_267 :
    m9sc_08b_evBoxOk 4 ⟨2411, 2419, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_268 :
    m9sc_08b_evBoxOk 4 ⟨2419, 2427, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_269 :
    m9sc_08b_evBoxOk 4 ⟨2427, 2435, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_270 :
    m9sc_08b_evBoxOk 4 ⟨2435, 2443, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_271 :
    m9sc_08b_evBoxOk 4 ⟨2443, 2451, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_272 :
    m9sc_08b_evBoxOk 4 ⟨2451, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_273 :
    m9sc_08b_evBoxOk 4 ⟨2459, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_274 :
    m9sc_08b_evBoxOk 4 ⟨2467, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_275 :
    m9sc_08b_evBoxOk 4 ⟨2475, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_276 :
    m9sc_08b_evBoxOk 4 ⟨2483, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_277 :
    m9sc_08b_evBoxOk 4 ⟨2491, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_278 :
    m9sc_08b_evBoxOk 4 ⟨2495, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_279 :
    m9sc_08b_evBoxOk 4 ⟨2499, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_280 :
    m9sc_08b_evBoxOk 4 ⟨2503, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_281 :
    m9sc_08b_evBoxOk 4 ⟨2507, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_282 :
    m9sc_08b_evBoxOk 4 ⟨2511, 2515, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_283 :
    m9sc_08b_evBoxOk 4 ⟨2515, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_284 :
    m9sc_08b_evBoxOk 4 ⟨2519, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_285 :
    m9sc_08b_evBoxOk 4 ⟨2523, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_286 :
    m9sc_08b_evBoxOk 4 ⟨2527, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_287 :
    m9sc_08b_evBoxOk 4 ⟨2531, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_288 :
    m9sc_08b_evBoxOk 4 ⟨2535, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_289 :
    m9sc_08b_evBoxOk 4 ⟨2539, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_290 :
    m9sc_08b_evBoxOk 4 ⟨2543, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_291 :
    m9sc_08b_evBoxOk 4 ⟨2547, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_292 :
    m9sc_08b_evBoxOk 4 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_293 :
    m9sc_08b_evBoxOk 4 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_294 :
    m9sc_08b_evBoxOk 4 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_295 :
    m9sc_08b_evBoxOk 4 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_296 :
    m9sc_08b_evBoxOk 4 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_297 :
    m9sc_08b_evBoxOk 4 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_298 :
    m9sc_08b_evBoxOk 4 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_299 :
    m9sc_08b_evBoxOk 4 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_300 :
    m9sc_08b_evBoxOk 4 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_301 :
    m9sc_08b_evBoxOk 4 ⟨2587, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_302 :
    m9sc_08b_evBoxOk 4 ⟨2591, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_303 :
    m9sc_08b_evBoxOk 4 ⟨2595, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_304 :
    m9sc_08b_evBoxOk 4 ⟨2599, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_305 :
    m9sc_08b_evBoxOk 4 ⟨2603, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_306 :
    m9sc_08b_evBoxOk 4 ⟨2607, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_307 :
    m9sc_08b_evBoxOk 4 ⟨2611, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_308 :
    m9sc_08b_evBoxOk 4 ⟨2615, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_309 :
    m9sc_08b_evBoxOk 4 ⟨2619, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_310 :
    m9sc_08b_evBoxOk 4 ⟨2623, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_311 :
    m9sc_08b_evBoxOk 4 ⟨2627, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_312 :
    m9sc_08b_evBoxOk 4 ⟨2631, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_313 :
    m9sc_08b_evBoxOk 4 ⟨2635, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_314 :
    m9sc_08b_evBoxOk 4 ⟨2639, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_315 :
    m9sc_08b_evBoxOk 4 ⟨2643, 2647, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_316 :
    m9sc_08b_evBoxOk 4 ⟨2647, 2651, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_317 :
    m9sc_08b_evBoxOk 4 ⟨2651, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_318 :
    m9sc_08b_evBoxOk 4 ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_319 :
    m9sc_08b_evBoxOk 4 ⟨2659, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_320 :
    m9sc_08b_evBoxOk 4 ⟨2663, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_321 :
    m9sc_08b_evBoxOk 4 ⟨2667, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_322 :
    m9sc_08b_evBoxOk 4 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_323 :
    m9sc_08b_evBoxOk 4 ⟨2675, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_324 :
    m9sc_08b_evBoxOk 4 ⟨2679, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_325 :
    m9sc_08b_evBoxOk 4 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_326 :
    m9sc_08b_evBoxOk 4 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_327 :
    m9sc_08b_evBoxOk 4 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_328 :
    m9sc_08b_evBoxOk 4 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_329 :
    m9sc_08b_evBoxOk 4 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_330 :
    m9sc_08b_evBoxOk 4 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_331 :
    m9sc_08b_evBoxOk 4 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_332 :
    m9sc_08b_evBoxOk 4 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_333 :
    m9sc_08b_evBoxOk 4 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_334 :
    m9sc_08b_evBoxOk 4 ⟨2719, 2727, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_335 :
    m9sc_08b_evBoxOk 4 ⟨2727, 2735, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_336 :
    m9sc_08b_evBoxOk 4 ⟨2735, 2743, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_337 :
    m9sc_08b_evBoxOk 4 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_338 :
    m9sc_08b_evBoxOk 4 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_339 :
    m9sc_08b_evBoxOk 4 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_340 :
    m9sc_08b_evBoxOk 4 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_341 :
    m9sc_08b_evBoxOk 4 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_342 :
    m9sc_08b_evBoxOk 4 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_343 :
    m9sc_08b_evBoxOk 4 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_344 :
    m9sc_08b_evBoxOk 4 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_345 :
    m9sc_08b_evBoxOk 4 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_346 :
    m9sc_08b_evBoxOk 4 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_347 :
    m9sc_08b_evBoxOk 4 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_348 :
    m9sc_08b_evBoxOk 4 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_349 :
    m9sc_08b_evBoxOk 4 ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_350 :
    m9sc_08b_evBoxOk 4 ⟨2847, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_351 :
    m9sc_08b_evBoxOk 4 ⟨2855, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_352 :
    m9sc_08b_evBoxOk 4 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_353 :
    m9sc_08b_evBoxOk 4 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_354 :
    m9sc_08b_evBoxOk 4 ⟨2879, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_355 :
    m9sc_08b_evBoxOk 4 ⟨2887, 2903, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_356 :
    m9sc_08b_evBoxOk 4 ⟨2903, 2919, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_357 :
    m9sc_08b_evBoxOk 4 ⟨2919, 2935, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_358 :
    m9sc_08b_evBoxOk 4 ⟨2935, 2951, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_359 :
    m9sc_08b_evBoxOk 4 ⟨2951, 2967, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_360 :
    m9sc_08b_evBoxOk 4 ⟨2967, 2983, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_361 :
    m9sc_08b_evBoxOk 4 ⟨2983, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_362 :
    m9sc_08b_evBoxOk 4 ⟨2999, 3015, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_363 :
    m9sc_08b_evBoxOk 4 ⟨3015, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_364 :
    m9sc_08b_evBoxOk 4 ⟨3031, 3047, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_365 :
    m9sc_08b_evBoxOk 4 ⟨3047, 3063, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_366 :
    m9sc_08b_evBoxOk 4 ⟨3063, 3079, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_367 :
    m9sc_08b_evBoxOk 4 ⟨3079, 3095, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_368 :
    m9sc_08b_evBoxOk 4 ⟨3095, 3111, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_369 :
    m9sc_08b_evBoxOk 4 ⟨3111, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_370 :
    m9sc_08b_evBoxOk 4 ⟨3127, 3143, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_371 :
    m9sc_08b_evBoxOk 4 ⟨3143, 3159, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_372 :
    m9sc_08b_evBoxOk 4 ⟨3159, 3175, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_373 :
    m9sc_08b_evBoxOk 4 ⟨3175, 3191, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_374 :
    m9sc_08b_evBoxOk 4 ⟨3191, 3207, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_375 :
    m9sc_08b_evBoxOk 4 ⟨3207, 3239, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_376 :
    m9sc_08b_evBoxOk 4 ⟨3239, 3271, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_377 :
    m9sc_08b_evBoxOk 4 ⟨3271, 3303, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_378 :
    m9sc_08b_evBoxOk 4 ⟨3303, 3335, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_379 :
    m9sc_08b_evBoxOk 4 ⟨3335, 3367, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_380 :
    m9sc_08b_evBoxOk 4 ⟨3367, 3399, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_381 :
    m9sc_08b_evBoxOk 4 ⟨3399, 3431, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_382 :
    m9sc_08b_evBoxOk 4 ⟨3431, 3463, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_383 :
    m9sc_08b_evBoxOk 4 ⟨3463, 3495, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_384 :
    m9sc_08b_evBoxOk 4 ⟨3495, 3527, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_385 :
    m9sc_08b_evBoxOk 4 ⟨3527, 3559, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_386 :
    m9sc_08b_evBoxOk 4 ⟨3559, 3591, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_387 :
    m9sc_08b_evBoxOk 4 ⟨3591, 3623, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_388 :
    m9sc_08b_evBoxOk 4 ⟨3623, 3655, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_389 :
    m9sc_08b_evBoxOk 4 ⟨3655, 3687, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_390 :
    m9sc_08b_evBoxOk 4 ⟨3687, 3719, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_391 :
    m9sc_08b_evBoxOk 4 ⟨3719, 3751, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_392 :
    m9sc_08b_evBoxOk 4 ⟨3751, 3783, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_393 :
    m9sc_08b_evBoxOk 4 ⟨3783, 3815, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_394 :
    m9sc_08b_evBoxOk 4 ⟨3815, 3847, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_395 :
    m9sc_08b_evBoxOk 4 ⟨3847, 3879, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_396 :
    m9sc_08b_evBoxOk 4 ⟨3879, 3943, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_397 :
    m9sc_08b_evBoxOk 4 ⟨3943, 4007, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_398 :
    m9sc_08b_evBoxOk 4 ⟨4007, 4071, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_399 :
    m9sc_08b_evBoxOk 4 ⟨4071, 4135, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_400 :
    m9sc_08b_evBoxOk 4 ⟨4135, 4199, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_401 :
    m9sc_08b_evBoxOk 4 ⟨4199, 4263, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_402 :
    m9sc_08b_evBoxOk 4 ⟨4263, 4327, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_403 :
    m9sc_08b_evBoxOk 4 ⟨4327, 4391, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_404 :
    m9sc_08b_evBoxOk 4 ⟨4391, 4455, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_405 :
    m9sc_08b_evBoxOk 4 ⟨4455, 4519, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_406 :
    m9sc_08b_evBoxOk 4 ⟨4519, 4583, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_407 :
    m9sc_08b_evBoxOk 4 ⟨4583, 4647, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_408 :
    m9sc_08b_evBoxOk 4 ⟨4647, 4711, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_409 :
    m9sc_08b_evBoxOk 4 ⟨4711, 4775, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_410 :
    m9sc_08b_evBoxOk 4 ⟨4775, 4839, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_411 :
    m9sc_08b_evBoxOk 4 ⟨4839, 4903, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_412 :
    m9sc_08b_evBoxOk 4 ⟨4903, 4967, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_413 :
    m9sc_08b_evBoxOk 4 ⟨4967, 5031, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_414 :
    m9sc_08b_evBoxOk 4 ⟨5031, 5095, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_415 :
    m9sc_08b_evBoxOk 4 ⟨5095, 5159, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_416 :
    m9sc_08b_evBoxOk 4 ⟨5159, 5223, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_417 :
    m9sc_08b_evBoxOk 4 ⟨5223, 5287, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_418 :
    m9sc_08b_evBoxOk 4 ⟨5287, 5415, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_419 :
    m9sc_08b_evBoxOk 4 ⟨5415, 5543, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_420 :
    m9sc_08b_evBoxOk 4 ⟨5543, 5671, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_421 :
    m9sc_08b_evBoxOk 4 ⟨5671, 5799, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_422 :
    m9sc_08b_evBoxOk 4 ⟨5799, 5927, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_423 :
    m9sc_08b_evBoxOk 4 ⟨5927, 6055, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_424 :
    m9sc_08b_evBoxOk 4 ⟨6055, 6183, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_425 :
    m9sc_08b_evBoxOk 4 ⟨6183, 6311, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_426 :
    m9sc_08b_evBoxOk 4 ⟨6311, 6439, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_427 :
    m9sc_08b_evBoxOk 4 ⟨6439, 6567, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_428 :
    m9sc_08b_evBoxOk 4 ⟨6567, 6695, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_429 :
    m9sc_08b_evBoxOk 4 ⟨6695, 6823, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_430 :
    m9sc_08b_evBoxOk 4 ⟨6823, 6951, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_431 :
    m9sc_08b_evBoxOk 4 ⟨6951, 7079, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_432 :
    m9sc_08b_evBoxOk 4 ⟨7079, 7207, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_433 :
    m9sc_08b_evBoxOk 4 ⟨7207, 7335, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_434 :
    m9sc_08b_evBoxOk 4 ⟨7335, 7463, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_435 :
    m9sc_08b_evBoxOk 4 ⟨7463, 7591, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_436 :
    m9sc_08b_evBoxOk 4 ⟨7591, 7719, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_437 :
    m9sc_08b_evBoxOk 4 ⟨7719, 7847, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_438 :
    m9sc_08b_evBoxOk 4 ⟨7847, 7975, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_439 :
    m9sc_08b_evBoxOk 4 ⟨7975, 8103, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_440 :
    m9sc_08b_evBoxOk 4 ⟨8103, 8231, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_441 :
    m9sc_08b_evBoxOk 4 ⟨8231, 8487, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_442 :
    m9sc_08b_evBoxOk 4 ⟨8487, 8743, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_443 :
    m9sc_08b_evBoxOk 4 ⟨8743, 8999, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_444 :
    m9sc_08b_evBoxOk 4 ⟨8999, 9255, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_445 :
    m9sc_08b_evBoxOk 4 ⟨9255, 9511, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_446 :
    m9sc_08b_evBoxOk 4 ⟨9511, 9767, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_447 :
    m9sc_08b_evBoxOk 4 ⟨9767, 10023, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_448 :
    m9sc_08b_evBoxOk 4 ⟨10023, 10279, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_449 :
    m9sc_08b_evBoxOk 4 ⟨10279, 10535, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_450 :
    m9sc_08b_evBoxOk 4 ⟨10535, 10791, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_451 :
    m9sc_08b_evBoxOk 4 ⟨10791, 11047, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_452 :
    m9sc_08b_evBoxOk 4 ⟨11047, 11303, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_453 :
    m9sc_08b_evBoxOk 4 ⟨11303, 11559, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_454 :
    m9sc_08b_evBoxOk 4 ⟨11559, 11815, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_455 :
    m9sc_08b_evBoxOk 4 ⟨23630, 24103, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_456 :
    m9sc_08b_evBoxOk 4 ⟨24103, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      1475 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      5 1 (m9sc_08b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_59 <|
  hr
private theorem m9sc_08b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      1759 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      1475 256 (m9sc_08b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_119 <|
  hr
private theorem m9sc_08b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      1941 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      1759 256 (m9sc_08b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_179 <|
  hr
private theorem m9sc_08b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      2195 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      1941 256 (m9sc_08b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_239 <|
  hr
private theorem m9sc_08b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      2583 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      2195 256 (m9sc_08b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_299 <|
  hr
private theorem m9sc_08b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      2967 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      2583 256 (m9sc_08b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_359 <|
  hr
private theorem m9sc_08b_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      5543 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      2967 256 (m9sc_08b_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_419 <|
  hr
private theorem m9sc_08b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      5543 256 m9sc_08b_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_ev4_456 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sc_08b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_m11 m9sc_08b_m12 m9sc_08b_m22
      m9sc_08b_m11Col m9sc_08b_m12Col m9sc_08b_m22Col
      m9sc_08b_hsI m9sc_08b_hσI m9sc_08b_heI
      4 48 1
      5 1 m9sc_08b_ev4_boxes = true :=
  m9sc_08b_ev4_ok_s0 <|
  m9sc_08b_ev4_ok_s1 <|
  m9sc_08b_ev4_ok_s2 <|
  m9sc_08b_ev4_ok_s3 <|
  m9sc_08b_ev4_ok_s4 <|
  m9sc_08b_ev4_ok_s5 <|
  m9sc_08b_ev4_ok_s6 <|
  m9sc_08b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
