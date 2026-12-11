/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00aCore

/-!
# Mixed Even Chunk 2 for `[0.5177,0.51805]x[1.3935,1.394]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6p1d_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00a_ev4_0 :
    b6p1d_00a_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_1 :
    b6p1d_00a_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_2 :
    b6p1d_00a_evBoxOk 4 ⟨1283, 1287, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_3 :
    b6p1d_00a_evBoxOk 4 ⟨1287, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_4 :
    b6p1d_00a_evBoxOk 4 ⟨1291, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_5 :
    b6p1d_00a_evBoxOk 4 ⟨1295, 1299, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_6 :
    b6p1d_00a_evBoxOk 4 ⟨1299, 1303, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_7 :
    b6p1d_00a_evBoxOk 4 ⟨1303, 1307, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_8 :
    b6p1d_00a_evBoxOk 4 ⟨1307, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_9 :
    b6p1d_00a_evBoxOk 4 ⟨1311, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_10 :
    b6p1d_00a_evBoxOk 4 ⟨1315, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_11 :
    b6p1d_00a_evBoxOk 4 ⟨1319, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_12 :
    b6p1d_00a_evBoxOk 4 ⟨1323, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_13 :
    b6p1d_00a_evBoxOk 4 ⟨1327, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_14 :
    b6p1d_00a_evBoxOk 4 ⟨1331, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_15 :
    b6p1d_00a_evBoxOk 4 ⟨1335, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_16 :
    b6p1d_00a_evBoxOk 4 ⟨1339, 1343, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_17 :
    b6p1d_00a_evBoxOk 4 ⟨1343, 1347, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_18 :
    b6p1d_00a_evBoxOk 4 ⟨1347, 1351, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_19 :
    b6p1d_00a_evBoxOk 4 ⟨1351, 1355, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_20 :
    b6p1d_00a_evBoxOk 4 ⟨1355, 1359, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_21 :
    b6p1d_00a_evBoxOk 4 ⟨1359, 1363, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_22 :
    b6p1d_00a_evBoxOk 4 ⟨1363, 1365, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_23 :
    b6p1d_00a_evBoxOk 4 ⟨1365, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_24 :
    b6p1d_00a_evBoxOk 4 ⟨1367, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_25 :
    b6p1d_00a_evBoxOk 4 ⟨1369, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_26 :
    b6p1d_00a_evBoxOk 4 ⟨1371, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_27 :
    b6p1d_00a_evBoxOk 4 ⟨1373, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_28 :
    b6p1d_00a_evBoxOk 4 ⟨1375, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_29 :
    b6p1d_00a_evBoxOk 4 ⟨1377, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_30 :
    b6p1d_00a_evBoxOk 4 ⟨1379, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_31 :
    b6p1d_00a_evBoxOk 4 ⟨1381, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_32 :
    b6p1d_00a_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_33 :
    b6p1d_00a_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_34 :
    b6p1d_00a_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_35 :
    b6p1d_00a_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_36 :
    b6p1d_00a_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_37 :
    b6p1d_00a_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_38 :
    b6p1d_00a_evBoxOk 4 ⟨1395, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_39 :
    b6p1d_00a_evBoxOk 4 ⟨1397, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_40 :
    b6p1d_00a_evBoxOk 4 ⟨1399, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_41 :
    b6p1d_00a_evBoxOk 4 ⟨1401, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_42 :
    b6p1d_00a_evBoxOk 4 ⟨1403, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_43 :
    b6p1d_00a_evBoxOk 4 ⟨1405, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_44 :
    b6p1d_00a_evBoxOk 4 ⟨1407, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_45 :
    b6p1d_00a_evBoxOk 4 ⟨1409, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_46 :
    b6p1d_00a_evBoxOk 4 ⟨1411, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_47 :
    b6p1d_00a_evBoxOk 4 ⟨1413, 1415, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_48 :
    b6p1d_00a_evBoxOk 4 ⟨1415, 1417, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_49 :
    b6p1d_00a_evBoxOk 4 ⟨1417, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_50 :
    b6p1d_00a_evBoxOk 4 ⟨1419, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_51 :
    b6p1d_00a_evBoxOk 4 ⟨1421, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_52 :
    b6p1d_00a_evBoxOk 4 ⟨1423, 1425, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_53 :
    b6p1d_00a_evBoxOk 4 ⟨1425, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_54 :
    b6p1d_00a_evBoxOk 4 ⟨1427, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_55 :
    b6p1d_00a_evBoxOk 4 ⟨1429, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_56 :
    b6p1d_00a_evBoxOk 4 ⟨1431, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_57 :
    b6p1d_00a_evBoxOk 4 ⟨1433, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_58 :
    b6p1d_00a_evBoxOk 4 ⟨1435, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_59 :
    b6p1d_00a_evBoxOk 4 ⟨1437, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_60 :
    b6p1d_00a_evBoxOk 4 ⟨1439, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_61 :
    b6p1d_00a_evBoxOk 4 ⟨1441, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_62 :
    b6p1d_00a_evBoxOk 4 ⟨1443, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_63 :
    b6p1d_00a_evBoxOk 4 ⟨1445, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_64 :
    b6p1d_00a_evBoxOk 4 ⟨1447, 1451, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_65 :
    b6p1d_00a_evBoxOk 4 ⟨1451, 1455, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_66 :
    b6p1d_00a_evBoxOk 4 ⟨1455, 1459, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_67 :
    b6p1d_00a_evBoxOk 4 ⟨1459, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_68 :
    b6p1d_00a_evBoxOk 4 ⟨1463, 1467, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_69 :
    b6p1d_00a_evBoxOk 4 ⟨1467, 1471, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_70 :
    b6p1d_00a_evBoxOk 4 ⟨1471, 1475, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_71 :
    b6p1d_00a_evBoxOk 4 ⟨1475, 1479, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_72 :
    b6p1d_00a_evBoxOk 4 ⟨1479, 1483, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_73 :
    b6p1d_00a_evBoxOk 4 ⟨1483, 1487, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_74 :
    b6p1d_00a_evBoxOk 4 ⟨1487, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_75 :
    b6p1d_00a_evBoxOk 4 ⟨1491, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_76 :
    b6p1d_00a_evBoxOk 4 ⟨1495, 1499, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_77 :
    b6p1d_00a_evBoxOk 4 ⟨1499, 1503, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_78 :
    b6p1d_00a_evBoxOk 4 ⟨1503, 1507, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_79 :
    b6p1d_00a_evBoxOk 4 ⟨1507, 1511, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_80 :
    b6p1d_00a_evBoxOk 4 ⟨1511, 1515, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_81 :
    b6p1d_00a_evBoxOk 4 ⟨1515, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_82 :
    b6p1d_00a_evBoxOk 4 ⟨1519, 1523, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_83 :
    b6p1d_00a_evBoxOk 4 ⟨1523, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_84 :
    b6p1d_00a_evBoxOk 4 ⟨1527, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_85 :
    b6p1d_00a_evBoxOk 4 ⟨1531, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_86 :
    b6p1d_00a_evBoxOk 4 ⟨1535, 1539, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_87 :
    b6p1d_00a_evBoxOk 4 ⟨1539, 1543, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_88 :
    b6p1d_00a_evBoxOk 4 ⟨1543, 1547, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_89 :
    b6p1d_00a_evBoxOk 4 ⟨1547, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_90 :
    b6p1d_00a_evBoxOk 4 ⟨1551, 1555, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_91 :
    b6p1d_00a_evBoxOk 4 ⟨1555, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_92 :
    b6p1d_00a_evBoxOk 4 ⟨1559, 1563, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_93 :
    b6p1d_00a_evBoxOk 4 ⟨1563, 1567, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_94 :
    b6p1d_00a_evBoxOk 4 ⟨1567, 1571, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_95 :
    b6p1d_00a_evBoxOk 4 ⟨1571, 1575, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_96 :
    b6p1d_00a_evBoxOk 4 ⟨1575, 1579, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_97 :
    b6p1d_00a_evBoxOk 4 ⟨1579, 1583, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_98 :
    b6p1d_00a_evBoxOk 4 ⟨1583, 1587, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_99 :
    b6p1d_00a_evBoxOk 4 ⟨1587, 1591, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_100 :
    b6p1d_00a_evBoxOk 4 ⟨1591, 1595, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_101 :
    b6p1d_00a_evBoxOk 4 ⟨1595, 1599, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_102 :
    b6p1d_00a_evBoxOk 4 ⟨1599, 1603, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_103 :
    b6p1d_00a_evBoxOk 4 ⟨1603, 1607, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_104 :
    b6p1d_00a_evBoxOk 4 ⟨1607, 1611, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_105 :
    b6p1d_00a_evBoxOk 4 ⟨1611, 1615, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_106 :
    b6p1d_00a_evBoxOk 4 ⟨1615, 1619, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_107 :
    b6p1d_00a_evBoxOk 4 ⟨1619, 1627, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_108 :
    b6p1d_00a_evBoxOk 4 ⟨1627, 1635, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_109 :
    b6p1d_00a_evBoxOk 4 ⟨1635, 1643, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_110 :
    b6p1d_00a_evBoxOk 4 ⟨1643, 1651, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_111 :
    b6p1d_00a_evBoxOk 4 ⟨1651, 1659, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_112 :
    b6p1d_00a_evBoxOk 4 ⟨1659, 1667, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_113 :
    b6p1d_00a_evBoxOk 4 ⟨1667, 1675, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_114 :
    b6p1d_00a_evBoxOk 4 ⟨1675, 1683, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_115 :
    b6p1d_00a_evBoxOk 4 ⟨1683, 1691, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_116 :
    b6p1d_00a_evBoxOk 4 ⟨1691, 1699, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_117 :
    b6p1d_00a_evBoxOk 4 ⟨1699, 1707, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_118 :
    b6p1d_00a_evBoxOk 4 ⟨1707, 1715, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_119 :
    b6p1d_00a_evBoxOk 4 ⟨1715, 1723, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_120 :
    b6p1d_00a_evBoxOk 4 ⟨1723, 1731, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_121 :
    b6p1d_00a_evBoxOk 4 ⟨1731, 1739, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_122 :
    b6p1d_00a_evBoxOk 4 ⟨1739, 1743, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_123 :
    b6p1d_00a_evBoxOk 4 ⟨1743, 1747, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_124 :
    b6p1d_00a_evBoxOk 4 ⟨1747, 1751, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_125 :
    b6p1d_00a_evBoxOk 4 ⟨1751, 1755, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_126 :
    b6p1d_00a_evBoxOk 4 ⟨1755, 1759, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_127 :
    b6p1d_00a_evBoxOk 4 ⟨1759, 1763, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_128 :
    b6p1d_00a_evBoxOk 4 ⟨1763, 1767, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_129 :
    b6p1d_00a_evBoxOk 4 ⟨1767, 1771, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_130 :
    b6p1d_00a_evBoxOk 4 ⟨1771, 1775, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_131 :
    b6p1d_00a_evBoxOk 4 ⟨1775, 1779, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_132 :
    b6p1d_00a_evBoxOk 4 ⟨1779, 1783, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_133 :
    b6p1d_00a_evBoxOk 4 ⟨1783, 1787, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_134 :
    b6p1d_00a_evBoxOk 4 ⟨1787, 1791, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_135 :
    b6p1d_00a_evBoxOk 4 ⟨1791, 1795, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_136 :
    b6p1d_00a_evBoxOk 4 ⟨1795, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_137 :
    b6p1d_00a_evBoxOk 4 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_138 :
    b6p1d_00a_evBoxOk 4 ⟨1803, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_139 :
    b6p1d_00a_evBoxOk 4 ⟨1807, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_140 :
    b6p1d_00a_evBoxOk 4 ⟨1811, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_141 :
    b6p1d_00a_evBoxOk 4 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_142 :
    b6p1d_00a_evBoxOk 4 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_143 :
    b6p1d_00a_evBoxOk 4 ⟨1823, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_144 :
    b6p1d_00a_evBoxOk 4 ⟨1827, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_145 :
    b6p1d_00a_evBoxOk 4 ⟨1831, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_146 :
    b6p1d_00a_evBoxOk 4 ⟨1835, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_147 :
    b6p1d_00a_evBoxOk 4 ⟨1839, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_148 :
    b6p1d_00a_evBoxOk 4 ⟨1843, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_149 :
    b6p1d_00a_evBoxOk 4 ⟨1847, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_150 :
    b6p1d_00a_evBoxOk 4 ⟨1851, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_151 :
    b6p1d_00a_evBoxOk 4 ⟨1855, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_152 :
    b6p1d_00a_evBoxOk 4 ⟨1859, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_153 :
    b6p1d_00a_evBoxOk 4 ⟨1863, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_154 :
    b6p1d_00a_evBoxOk 4 ⟨1867, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_155 :
    b6p1d_00a_evBoxOk 4 ⟨1871, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_156 :
    b6p1d_00a_evBoxOk 4 ⟨1875, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_157 :
    b6p1d_00a_evBoxOk 4 ⟨1879, 1883, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_158 :
    b6p1d_00a_evBoxOk 4 ⟨1883, 1887, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_159 :
    b6p1d_00a_evBoxOk 4 ⟨1887, 1891, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_160 :
    b6p1d_00a_evBoxOk 4 ⟨1891, 1895, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_161 :
    b6p1d_00a_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_162 :
    b6p1d_00a_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_163 :
    b6p1d_00a_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_164 :
    b6p1d_00a_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_165 :
    b6p1d_00a_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_166 :
    b6p1d_00a_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_167 :
    b6p1d_00a_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_168 :
    b6p1d_00a_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_169 :
    b6p1d_00a_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_170 :
    b6p1d_00a_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_171 :
    b6p1d_00a_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_172 :
    b6p1d_00a_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_173 :
    b6p1d_00a_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_174 :
    b6p1d_00a_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_175 :
    b6p1d_00a_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_176 :
    b6p1d_00a_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_177 :
    b6p1d_00a_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_178 :
    b6p1d_00a_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_179 :
    b6p1d_00a_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_180 :
    b6p1d_00a_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_181 :
    b6p1d_00a_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_182 :
    b6p1d_00a_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_183 :
    b6p1d_00a_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_184 :
    b6p1d_00a_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_185 :
    b6p1d_00a_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_186 :
    b6p1d_00a_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_187 :
    b6p1d_00a_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_188 :
    b6p1d_00a_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_189 :
    b6p1d_00a_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_190 :
    b6p1d_00a_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_191 :
    b6p1d_00a_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_192 :
    b6p1d_00a_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_193 :
    b6p1d_00a_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_194 :
    b6p1d_00a_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_195 :
    b6p1d_00a_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_196 :
    b6p1d_00a_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_197 :
    b6p1d_00a_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_198 :
    b6p1d_00a_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_199 :
    b6p1d_00a_evBoxOk 4 ⟨1971, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_200 :
    b6p1d_00a_evBoxOk 4 ⟨1973, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_201 :
    b6p1d_00a_evBoxOk 4 ⟨1975, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_202 :
    b6p1d_00a_evBoxOk 4 ⟨1977, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_203 :
    b6p1d_00a_evBoxOk 4 ⟨1979, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_204 :
    b6p1d_00a_evBoxOk 4 ⟨1981, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_205 :
    b6p1d_00a_evBoxOk 4 ⟨1983, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_206 :
    b6p1d_00a_evBoxOk 4 ⟨1985, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_207 :
    b6p1d_00a_evBoxOk 4 ⟨1987, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_208 :
    b6p1d_00a_evBoxOk 4 ⟨1989, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_209 :
    b6p1d_00a_evBoxOk 4 ⟨1991, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_210 :
    b6p1d_00a_evBoxOk 4 ⟨1993, 1997, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_211 :
    b6p1d_00a_evBoxOk 4 ⟨1997, 2001, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_212 :
    b6p1d_00a_evBoxOk 4 ⟨2001, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_213 :
    b6p1d_00a_evBoxOk 4 ⟨2005, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_214 :
    b6p1d_00a_evBoxOk 4 ⟨2009, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_215 :
    b6p1d_00a_evBoxOk 4 ⟨2013, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_216 :
    b6p1d_00a_evBoxOk 4 ⟨2017, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_217 :
    b6p1d_00a_evBoxOk 4 ⟨2021, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_218 :
    b6p1d_00a_evBoxOk 4 ⟨2025, 2029, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_219 :
    b6p1d_00a_evBoxOk 4 ⟨2029, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_220 :
    b6p1d_00a_evBoxOk 4 ⟨2033, 2037, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_221 :
    b6p1d_00a_evBoxOk 4 ⟨2037, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_222 :
    b6p1d_00a_evBoxOk 4 ⟨2041, 2045, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_223 :
    b6p1d_00a_evBoxOk 4 ⟨2045, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_224 :
    b6p1d_00a_evBoxOk 4 ⟨2049, 2053, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_225 :
    b6p1d_00a_evBoxOk 4 ⟨2053, 2057, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_226 :
    b6p1d_00a_evBoxOk 4 ⟨2057, 2061, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_227 :
    b6p1d_00a_evBoxOk 4 ⟨2061, 2065, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_228 :
    b6p1d_00a_evBoxOk 4 ⟨2065, 2069, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_229 :
    b6p1d_00a_evBoxOk 4 ⟨2069, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_230 :
    b6p1d_00a_evBoxOk 4 ⟨2073, 2077, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_231 :
    b6p1d_00a_evBoxOk 4 ⟨2077, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_232 :
    b6p1d_00a_evBoxOk 4 ⟨2081, 2085, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_233 :
    b6p1d_00a_evBoxOk 4 ⟨2085, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_234 :
    b6p1d_00a_evBoxOk 4 ⟨2089, 2093, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_235 :
    b6p1d_00a_evBoxOk 4 ⟨2093, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_236 :
    b6p1d_00a_evBoxOk 4 ⟨2097, 2101, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_237 :
    b6p1d_00a_evBoxOk 4 ⟨2101, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_238 :
    b6p1d_00a_evBoxOk 4 ⟨2105, 2109, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_239 :
    b6p1d_00a_evBoxOk 4 ⟨2109, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_240 :
    b6p1d_00a_evBoxOk 4 ⟨2113, 2117, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_241 :
    b6p1d_00a_evBoxOk 4 ⟨2117, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_242 :
    b6p1d_00a_evBoxOk 4 ⟨2121, 2125, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_243 :
    b6p1d_00a_evBoxOk 4 ⟨2125, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_244 :
    b6p1d_00a_evBoxOk 4 ⟨2129, 2133, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_245 :
    b6p1d_00a_evBoxOk 4 ⟨2133, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_246 :
    b6p1d_00a_evBoxOk 4 ⟨2137, 2141, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_247 :
    b6p1d_00a_evBoxOk 4 ⟨2141, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_248 :
    b6p1d_00a_evBoxOk 4 ⟨2145, 2149, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_249 :
    b6p1d_00a_evBoxOk 4 ⟨2149, 2157, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_250 :
    b6p1d_00a_evBoxOk 4 ⟨2157, 2165, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_251 :
    b6p1d_00a_evBoxOk 4 ⟨2165, 2173, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_252 :
    b6p1d_00a_evBoxOk 4 ⟨2173, 2181, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_253 :
    b6p1d_00a_evBoxOk 4 ⟨2181, 2189, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_254 :
    b6p1d_00a_evBoxOk 4 ⟨2189, 2197, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_255 :
    b6p1d_00a_evBoxOk 4 ⟨2197, 2205, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_256 :
    b6p1d_00a_evBoxOk 4 ⟨2205, 2213, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_257 :
    b6p1d_00a_evBoxOk 4 ⟨2213, 2221, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_258 :
    b6p1d_00a_evBoxOk 4 ⟨2221, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_259 :
    b6p1d_00a_evBoxOk 4 ⟨2229, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_260 :
    b6p1d_00a_evBoxOk 4 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_261 :
    b6p1d_00a_evBoxOk 4 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_262 :
    b6p1d_00a_evBoxOk 4 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_263 :
    b6p1d_00a_evBoxOk 4 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_264 :
    b6p1d_00a_evBoxOk 4 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_265 :
    b6p1d_00a_evBoxOk 4 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_266 :
    b6p1d_00a_evBoxOk 4 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_267 :
    b6p1d_00a_evBoxOk 4 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_268 :
    b6p1d_00a_evBoxOk 4 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_269 :
    b6p1d_00a_evBoxOk 4 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_270 :
    b6p1d_00a_evBoxOk 4 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_271 :
    b6p1d_00a_evBoxOk 4 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_272 :
    b6p1d_00a_evBoxOk 4 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_273 :
    b6p1d_00a_evBoxOk 4 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_274 :
    b6p1d_00a_evBoxOk 4 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_275 :
    b6p1d_00a_evBoxOk 4 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_276 :
    b6p1d_00a_evBoxOk 4 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_277 :
    b6p1d_00a_evBoxOk 4 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_278 :
    b6p1d_00a_evBoxOk 4 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_279 :
    b6p1d_00a_evBoxOk 4 ⟨2389, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_280 :
    b6p1d_00a_evBoxOk 4 ⟨2397, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_281 :
    b6p1d_00a_evBoxOk 4 ⟨2405, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_282 :
    b6p1d_00a_evBoxOk 4 ⟨2413, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_283 :
    b6p1d_00a_evBoxOk 4 ⟨2421, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_284 :
    b6p1d_00a_evBoxOk 4 ⟨2429, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_285 :
    b6p1d_00a_evBoxOk 4 ⟨2437, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_286 :
    b6p1d_00a_evBoxOk 4 ⟨2445, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_287 :
    b6p1d_00a_evBoxOk 4 ⟨2453, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_288 :
    b6p1d_00a_evBoxOk 4 ⟨2461, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_289 :
    b6p1d_00a_evBoxOk 4 ⟨2469, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_290 :
    b6p1d_00a_evBoxOk 4 ⟨2477, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_291 :
    b6p1d_00a_evBoxOk 4 ⟨2485, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_292 :
    b6p1d_00a_evBoxOk 4 ⟨2493, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_293 :
    b6p1d_00a_evBoxOk 4 ⟨2501, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_294 :
    b6p1d_00a_evBoxOk 4 ⟨2509, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_295 :
    b6p1d_00a_evBoxOk 4 ⟨2517, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_296 :
    b6p1d_00a_evBoxOk 4 ⟨2525, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_297 :
    b6p1d_00a_evBoxOk 4 ⟨2533, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_298 :
    b6p1d_00a_evBoxOk 4 ⟨2541, 2549, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_299 :
    b6p1d_00a_evBoxOk 4 ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_300 :
    b6p1d_00a_evBoxOk 4 ⟨2553, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_301 :
    b6p1d_00a_evBoxOk 4 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_302 :
    b6p1d_00a_evBoxOk 4 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_303 :
    b6p1d_00a_evBoxOk 4 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_304 :
    b6p1d_00a_evBoxOk 4 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_305 :
    b6p1d_00a_evBoxOk 4 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_306 :
    b6p1d_00a_evBoxOk 4 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_307 :
    b6p1d_00a_evBoxOk 4 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_308 :
    b6p1d_00a_evBoxOk 4 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_309 :
    b6p1d_00a_evBoxOk 4 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_310 :
    b6p1d_00a_evBoxOk 4 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_311 :
    b6p1d_00a_evBoxOk 4 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_312 :
    b6p1d_00a_evBoxOk 4 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_313 :
    b6p1d_00a_evBoxOk 4 ⟨2605, 2609, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_314 :
    b6p1d_00a_evBoxOk 4 ⟨2609, 2613, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_315 :
    b6p1d_00a_evBoxOk 4 ⟨2613, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_316 :
    b6p1d_00a_evBoxOk 4 ⟨2617, 2621, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_317 :
    b6p1d_00a_evBoxOk 4 ⟨2621, 2625, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_318 :
    b6p1d_00a_evBoxOk 4 ⟨2625, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_319 :
    b6p1d_00a_evBoxOk 4 ⟨2629, 2633, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_320 :
    b6p1d_00a_evBoxOk 4 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_321 :
    b6p1d_00a_evBoxOk 4 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_322 :
    b6p1d_00a_evBoxOk 4 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_323 :
    b6p1d_00a_evBoxOk 4 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_324 :
    b6p1d_00a_evBoxOk 4 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_325 :
    b6p1d_00a_evBoxOk 4 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_326 :
    b6p1d_00a_evBoxOk 4 ⟨2657, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_327 :
    b6p1d_00a_evBoxOk 4 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_328 :
    b6p1d_00a_evBoxOk 4 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_329 :
    b6p1d_00a_evBoxOk 4 ⟨2669, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_330 :
    b6p1d_00a_evBoxOk 4 ⟨2673, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_331 :
    b6p1d_00a_evBoxOk 4 ⟨2677, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_332 :
    b6p1d_00a_evBoxOk 4 ⟨2681, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_333 :
    b6p1d_00a_evBoxOk 4 ⟨2685, 2689, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_334 :
    b6p1d_00a_evBoxOk 4 ⟨2689, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_335 :
    b6p1d_00a_evBoxOk 4 ⟨2693, 2697, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_336 :
    b6p1d_00a_evBoxOk 4 ⟨2697, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_337 :
    b6p1d_00a_evBoxOk 4 ⟨2701, 2705, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_338 :
    b6p1d_00a_evBoxOk 4 ⟨2705, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_339 :
    b6p1d_00a_evBoxOk 4 ⟨2709, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_340 :
    b6p1d_00a_evBoxOk 4 ⟨2713, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_341 :
    b6p1d_00a_evBoxOk 4 ⟨2717, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_342 :
    b6p1d_00a_evBoxOk 4 ⟨2721, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_343 :
    b6p1d_00a_evBoxOk 4 ⟨2725, 2729, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_344 :
    b6p1d_00a_evBoxOk 4 ⟨2729, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_345 :
    b6p1d_00a_evBoxOk 4 ⟨2733, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_346 :
    b6p1d_00a_evBoxOk 4 ⟨2737, 2745, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_347 :
    b6p1d_00a_evBoxOk 4 ⟨2745, 2753, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_348 :
    b6p1d_00a_evBoxOk 4 ⟨2753, 2761, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_349 :
    b6p1d_00a_evBoxOk 4 ⟨2761, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_350 :
    b6p1d_00a_evBoxOk 4 ⟨2769, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_351 :
    b6p1d_00a_evBoxOk 4 ⟨2777, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_352 :
    b6p1d_00a_evBoxOk 4 ⟨2785, 2793, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_353 :
    b6p1d_00a_evBoxOk 4 ⟨2793, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_354 :
    b6p1d_00a_evBoxOk 4 ⟨2801, 2809, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_355 :
    b6p1d_00a_evBoxOk 4 ⟨2809, 2817, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_356 :
    b6p1d_00a_evBoxOk 4 ⟨2817, 2825, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_357 :
    b6p1d_00a_evBoxOk 4 ⟨2825, 2833, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_358 :
    b6p1d_00a_evBoxOk 4 ⟨2833, 2841, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_359 :
    b6p1d_00a_evBoxOk 4 ⟨2841, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_360 :
    b6p1d_00a_evBoxOk 4 ⟨2849, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_361 :
    b6p1d_00a_evBoxOk 4 ⟨2857, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_362 :
    b6p1d_00a_evBoxOk 4 ⟨2865, 2873, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_363 :
    b6p1d_00a_evBoxOk 4 ⟨2873, 2881, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_364 :
    b6p1d_00a_evBoxOk 4 ⟨2881, 2889, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_365 :
    b6p1d_00a_evBoxOk 4 ⟨2889, 2897, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_366 :
    b6p1d_00a_evBoxOk 4 ⟨2897, 2913, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_367 :
    b6p1d_00a_evBoxOk 4 ⟨2913, 2929, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_368 :
    b6p1d_00a_evBoxOk 4 ⟨2929, 2945, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_369 :
    b6p1d_00a_evBoxOk 4 ⟨2945, 2961, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_370 :
    b6p1d_00a_evBoxOk 4 ⟨2961, 2977, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_371 :
    b6p1d_00a_evBoxOk 4 ⟨2977, 2993, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_372 :
    b6p1d_00a_evBoxOk 4 ⟨2993, 3009, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_373 :
    b6p1d_00a_evBoxOk 4 ⟨3009, 3025, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_374 :
    b6p1d_00a_evBoxOk 4 ⟨3025, 3041, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_375 :
    b6p1d_00a_evBoxOk 4 ⟨3041, 3057, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_376 :
    b6p1d_00a_evBoxOk 4 ⟨3057, 3073, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_377 :
    b6p1d_00a_evBoxOk 4 ⟨3073, 3089, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_378 :
    b6p1d_00a_evBoxOk 4 ⟨3089, 3105, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_379 :
    b6p1d_00a_evBoxOk 4 ⟨3105, 3121, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_380 :
    b6p1d_00a_evBoxOk 4 ⟨3121, 3137, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_381 :
    b6p1d_00a_evBoxOk 4 ⟨3137, 3153, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_382 :
    b6p1d_00a_evBoxOk 4 ⟨3153, 3169, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_383 :
    b6p1d_00a_evBoxOk 4 ⟨3169, 3185, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_384 :
    b6p1d_00a_evBoxOk 4 ⟨3185, 3217, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_385 :
    b6p1d_00a_evBoxOk 4 ⟨3217, 3249, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_386 :
    b6p1d_00a_evBoxOk 4 ⟨3249, 3281, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_387 :
    b6p1d_00a_evBoxOk 4 ⟨3281, 3313, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_388 :
    b6p1d_00a_evBoxOk 4 ⟨3313, 3345, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_389 :
    b6p1d_00a_evBoxOk 4 ⟨3345, 3377, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_390 :
    b6p1d_00a_evBoxOk 4 ⟨3377, 3409, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_391 :
    b6p1d_00a_evBoxOk 4 ⟨3409, 3441, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_392 :
    b6p1d_00a_evBoxOk 4 ⟨3441, 3473, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_393 :
    b6p1d_00a_evBoxOk 4 ⟨3473, 3505, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_394 :
    b6p1d_00a_evBoxOk 4 ⟨3505, 3537, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_395 :
    b6p1d_00a_evBoxOk 4 ⟨3537, 3569, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_396 :
    b6p1d_00a_evBoxOk 4 ⟨3569, 3601, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_397 :
    b6p1d_00a_evBoxOk 4 ⟨3601, 3633, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_398 :
    b6p1d_00a_evBoxOk 4 ⟨3633, 3665, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_399 :
    b6p1d_00a_evBoxOk 4 ⟨3665, 3697, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_400 :
    b6p1d_00a_evBoxOk 4 ⟨3697, 3729, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_401 :
    b6p1d_00a_evBoxOk 4 ⟨3729, 3761, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_402 :
    b6p1d_00a_evBoxOk 4 ⟨3761, 3793, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_403 :
    b6p1d_00a_evBoxOk 4 ⟨3793, 3857, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_404 :
    b6p1d_00a_evBoxOk 4 ⟨3857, 3921, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_405 :
    b6p1d_00a_evBoxOk 4 ⟨3921, 3985, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_406 :
    b6p1d_00a_evBoxOk 4 ⟨3985, 4049, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_407 :
    b6p1d_00a_evBoxOk 4 ⟨4049, 4113, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_408 :
    b6p1d_00a_evBoxOk 4 ⟨4113, 4177, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_409 :
    b6p1d_00a_evBoxOk 4 ⟨4177, 4241, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_410 :
    b6p1d_00a_evBoxOk 4 ⟨4241, 4305, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_411 :
    b6p1d_00a_evBoxOk 4 ⟨4305, 4369, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_412 :
    b6p1d_00a_evBoxOk 4 ⟨4369, 4433, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_413 :
    b6p1d_00a_evBoxOk 4 ⟨4433, 4497, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_414 :
    b6p1d_00a_evBoxOk 4 ⟨4497, 4561, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_415 :
    b6p1d_00a_evBoxOk 4 ⟨4561, 4625, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_416 :
    b6p1d_00a_evBoxOk 4 ⟨4625, 4689, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_417 :
    b6p1d_00a_evBoxOk 4 ⟨4689, 4753, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_418 :
    b6p1d_00a_evBoxOk 4 ⟨4753, 4817, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_419 :
    b6p1d_00a_evBoxOk 4 ⟨4817, 4881, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_420 :
    b6p1d_00a_evBoxOk 4 ⟨4881, 4945, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_421 :
    b6p1d_00a_evBoxOk 4 ⟨4945, 5009, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_422 :
    b6p1d_00a_evBoxOk 4 ⟨5009, 5137, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_423 :
    b6p1d_00a_evBoxOk 4 ⟨5137, 5265, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_424 :
    b6p1d_00a_evBoxOk 4 ⟨5265, 5393, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_425 :
    b6p1d_00a_evBoxOk 4 ⟨5393, 5521, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_426 :
    b6p1d_00a_evBoxOk 4 ⟨5521, 5649, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_427 :
    b6p1d_00a_evBoxOk 4 ⟨5649, 5777, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_428 :
    b6p1d_00a_evBoxOk 4 ⟨5777, 5905, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_429 :
    b6p1d_00a_evBoxOk 4 ⟨5905, 6033, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_430 :
    b6p1d_00a_evBoxOk 4 ⟨6033, 6161, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_431 :
    b6p1d_00a_evBoxOk 4 ⟨6161, 6289, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_432 :
    b6p1d_00a_evBoxOk 4 ⟨6289, 6417, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_433 :
    b6p1d_00a_evBoxOk 4 ⟨6417, 6545, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_434 :
    b6p1d_00a_evBoxOk 4 ⟨6545, 6673, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_435 :
    b6p1d_00a_evBoxOk 4 ⟨6673, 6801, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_436 :
    b6p1d_00a_evBoxOk 4 ⟨6801, 6929, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_437 :
    b6p1d_00a_evBoxOk 4 ⟨6929, 7057, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_438 :
    b6p1d_00a_evBoxOk 4 ⟨7057, 7185, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_439 :
    b6p1d_00a_evBoxOk 4 ⟨7185, 7313, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_440 :
    b6p1d_00a_evBoxOk 4 ⟨7313, 7441, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_441 :
    b6p1d_00a_evBoxOk 4 ⟨7441, 7697, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_442 :
    b6p1d_00a_evBoxOk 4 ⟨7697, 7953, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_443 :
    b6p1d_00a_evBoxOk 4 ⟨7953, 8209, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_444 :
    b6p1d_00a_evBoxOk 4 ⟨8209, 8465, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_445 :
    b6p1d_00a_evBoxOk 4 ⟨8465, 8721, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_446 :
    b6p1d_00a_evBoxOk 4 ⟨8721, 8977, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_447 :
    b6p1d_00a_evBoxOk 4 ⟨8977, 9233, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_448 :
    b6p1d_00a_evBoxOk 4 ⟨9233, 9489, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_449 :
    b6p1d_00a_evBoxOk 4 ⟨9489, 9745, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_450 :
    b6p1d_00a_evBoxOk 4 ⟨9745, 10001, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_451 :
    b6p1d_00a_evBoxOk 4 ⟨10001, 10257, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_452 :
    b6p1d_00a_evBoxOk 4 ⟨10257, 10513, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_453 :
    b6p1d_00a_evBoxOk 4 ⟨10513, 10769, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_454 :
    b6p1d_00a_evBoxOk 4 ⟨10769, 11025, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_455 :
    b6p1d_00a_evBoxOk 4 ⟨11025, 11281, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_456 :
    b6p1d_00a_evBoxOk 4 ⟨11281, 11537, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_457 :
    b6p1d_00a_evBoxOk 4 ⟨11537, 11793, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_458 :
    b6p1d_00a_evBoxOk 4 ⟨23586, 24081, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_459 :
    b6p1d_00a_evBoxOk 4 ⟨24081, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      1439 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      5 1 (b6p1d_00a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_59 <|
  hr
private theorem b6p1d_00a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      1723 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      1439 256 (b6p1d_00a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_119 <|
  hr
private theorem b6p1d_00a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      1933 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      1723 256 (b6p1d_00a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_179 <|
  hr
private theorem b6p1d_00a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      2113 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      1933 256 (b6p1d_00a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_239 <|
  hr
private theorem b6p1d_00a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      2553 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      2113 256 (b6p1d_00a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_299 <|
  hr
private theorem b6p1d_00a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      2849 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      2553 256 (b6p1d_00a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_359 <|
  hr
private theorem b6p1d_00a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      4881 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      2849 256 (b6p1d_00a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_419 <|
  hr
private theorem b6p1d_00a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      4881 256 b6p1d_00a_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00a_ev4_459 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6p1d_00a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00a_m11 b6p1d_00a_m12 b6p1d_00a_m22
      b6p1d_00a_m11Col b6p1d_00a_m12Col b6p1d_00a_m22Col
      b6p1d_00a_hsI b6p1d_00a_hσI b6p1d_00a_heI
      4 48 1
      5 1 b6p1d_00a_ev4_boxes = true :=
  b6p1d_00a_ev4_ok_s0 <|
  b6p1d_00a_ev4_ok_s1 <|
  b6p1d_00a_ev4_ok_s2 <|
  b6p1d_00a_ev4_ok_s3 <|
  b6p1d_00a_ev4_ok_s4 <|
  b6p1d_00a_ev4_ok_s5 <|
  b6p1d_00a_ev4_ok_s6 <|
  b6p1d_00a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
