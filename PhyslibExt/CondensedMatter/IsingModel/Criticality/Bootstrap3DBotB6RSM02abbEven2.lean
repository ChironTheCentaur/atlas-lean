/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Even Chunk 2 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_ev4_0 :
    b6rsm_02abb_evBoxOk 4 ⟨1280, 1281, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_1 :
    b6rsm_02abb_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_2 :
    b6rsm_02abb_evBoxOk 4 ⟨1283, 1285, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_3 :
    b6rsm_02abb_evBoxOk 4 ⟨1285, 1289, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_4 :
    b6rsm_02abb_evBoxOk 4 ⟨1289, 1293, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_5 :
    b6rsm_02abb_evBoxOk 4 ⟨1293, 1297, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_6 :
    b6rsm_02abb_evBoxOk 4 ⟨1297, 1301, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_7 :
    b6rsm_02abb_evBoxOk 4 ⟨1301, 1305, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_8 :
    b6rsm_02abb_evBoxOk 4 ⟨1305, 1309, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_9 :
    b6rsm_02abb_evBoxOk 4 ⟨1309, 1313, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_10 :
    b6rsm_02abb_evBoxOk 4 ⟨1313, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_11 :
    b6rsm_02abb_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_12 :
    b6rsm_02abb_evBoxOk 4 ⟨1317, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_13 :
    b6rsm_02abb_evBoxOk 4 ⟨1319, 1321, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_14 :
    b6rsm_02abb_evBoxOk 4 ⟨1321, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_15 :
    b6rsm_02abb_evBoxOk 4 ⟨1323, 1325, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_16 :
    b6rsm_02abb_evBoxOk 4 ⟨1325, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_17 :
    b6rsm_02abb_evBoxOk 4 ⟨1327, 1329, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_18 :
    b6rsm_02abb_evBoxOk 4 ⟨1329, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_19 :
    b6rsm_02abb_evBoxOk 4 ⟨1331, 1333, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_20 :
    b6rsm_02abb_evBoxOk 4 ⟨1333, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_21 :
    b6rsm_02abb_evBoxOk 4 ⟨1335, 1337, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_22 :
    b6rsm_02abb_evBoxOk 4 ⟨1337, 1341, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_23 :
    b6rsm_02abb_evBoxOk 4 ⟨1341, 1345, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_24 :
    b6rsm_02abb_evBoxOk 4 ⟨1345, 1349, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_25 :
    b6rsm_02abb_evBoxOk 4 ⟨1349, 1353, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_26 :
    b6rsm_02abb_evBoxOk 4 ⟨1353, 1357, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_27 :
    b6rsm_02abb_evBoxOk 4 ⟨1357, 1361, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_28 :
    b6rsm_02abb_evBoxOk 4 ⟨1361, 1365, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_29 :
    b6rsm_02abb_evBoxOk 4 ⟨1365, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_30 :
    b6rsm_02abb_evBoxOk 4 ⟨1369, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_31 :
    b6rsm_02abb_evBoxOk 4 ⟨1373, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_32 :
    b6rsm_02abb_evBoxOk 4 ⟨1377, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_33 :
    b6rsm_02abb_evBoxOk 4 ⟨1381, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_34 :
    b6rsm_02abb_evBoxOk 4 ⟨1385, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_35 :
    b6rsm_02abb_evBoxOk 4 ⟨1389, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_36 :
    b6rsm_02abb_evBoxOk 4 ⟨1393, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_37 :
    b6rsm_02abb_evBoxOk 4 ⟨1397, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_38 :
    b6rsm_02abb_evBoxOk 4 ⟨1401, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_39 :
    b6rsm_02abb_evBoxOk 4 ⟨1405, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_40 :
    b6rsm_02abb_evBoxOk 4 ⟨1409, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_41 :
    b6rsm_02abb_evBoxOk 4 ⟨1413, 1417, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_42 :
    b6rsm_02abb_evBoxOk 4 ⟨1417, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_43 :
    b6rsm_02abb_evBoxOk 4 ⟨1421, 1425, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_44 :
    b6rsm_02abb_evBoxOk 4 ⟨1425, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_45 :
    b6rsm_02abb_evBoxOk 4 ⟨1427, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_46 :
    b6rsm_02abb_evBoxOk 4 ⟨1429, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_47 :
    b6rsm_02abb_evBoxOk 4 ⟨1431, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_48 :
    b6rsm_02abb_evBoxOk 4 ⟨1433, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_49 :
    b6rsm_02abb_evBoxOk 4 ⟨1435, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_50 :
    b6rsm_02abb_evBoxOk 4 ⟨1437, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_51 :
    b6rsm_02abb_evBoxOk 4 ⟨1439, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_52 :
    b6rsm_02abb_evBoxOk 4 ⟨1441, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_53 :
    b6rsm_02abb_evBoxOk 4 ⟨1443, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_54 :
    b6rsm_02abb_evBoxOk 4 ⟨1445, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_55 :
    b6rsm_02abb_evBoxOk 4 ⟨1447, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_56 :
    b6rsm_02abb_evBoxOk 4 ⟨1449, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_57 :
    b6rsm_02abb_evBoxOk 4 ⟨1451, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_58 :
    b6rsm_02abb_evBoxOk 4 ⟨1453, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_59 :
    b6rsm_02abb_evBoxOk 4 ⟨1455, 1457, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_60 :
    b6rsm_02abb_evBoxOk 4 ⟨1457, 1459, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_61 :
    b6rsm_02abb_evBoxOk 4 ⟨1459, 1461, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_62 :
    b6rsm_02abb_evBoxOk 4 ⟨1461, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_63 :
    b6rsm_02abb_evBoxOk 4 ⟨1463, 1465, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_64 :
    b6rsm_02abb_evBoxOk 4 ⟨1465, 1467, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_65 :
    b6rsm_02abb_evBoxOk 4 ⟨1467, 1469, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_66 :
    b6rsm_02abb_evBoxOk 4 ⟨1469, 1471, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_67 :
    b6rsm_02abb_evBoxOk 4 ⟨1471, 1473, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_68 :
    b6rsm_02abb_evBoxOk 4 ⟨1473, 1475, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_69 :
    b6rsm_02abb_evBoxOk 4 ⟨1475, 1477, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_70 :
    b6rsm_02abb_evBoxOk 4 ⟨1477, 1479, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_71 :
    b6rsm_02abb_evBoxOk 4 ⟨1479, 1481, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_72 :
    b6rsm_02abb_evBoxOk 4 ⟨1481, 1483, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_73 :
    b6rsm_02abb_evBoxOk 4 ⟨1483, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_74 :
    b6rsm_02abb_evBoxOk 4 ⟨1485, 1487, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_75 :
    b6rsm_02abb_evBoxOk 4 ⟨1487, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_76 :
    b6rsm_02abb_evBoxOk 4 ⟨1489, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_77 :
    b6rsm_02abb_evBoxOk 4 ⟨1491, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_78 :
    b6rsm_02abb_evBoxOk 4 ⟨1493, 1497, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_79 :
    b6rsm_02abb_evBoxOk 4 ⟨1497, 1501, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_80 :
    b6rsm_02abb_evBoxOk 4 ⟨1501, 1505, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_81 :
    b6rsm_02abb_evBoxOk 4 ⟨1505, 1509, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_82 :
    b6rsm_02abb_evBoxOk 4 ⟨1509, 1513, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_83 :
    b6rsm_02abb_evBoxOk 4 ⟨1513, 1517, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_84 :
    b6rsm_02abb_evBoxOk 4 ⟨1517, 1521, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_85 :
    b6rsm_02abb_evBoxOk 4 ⟨1521, 1525, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_86 :
    b6rsm_02abb_evBoxOk 4 ⟨1525, 1529, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_87 :
    b6rsm_02abb_evBoxOk 4 ⟨1529, 1533, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_88 :
    b6rsm_02abb_evBoxOk 4 ⟨1533, 1537, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_89 :
    b6rsm_02abb_evBoxOk 4 ⟨1537, 1541, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_90 :
    b6rsm_02abb_evBoxOk 4 ⟨1541, 1545, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_91 :
    b6rsm_02abb_evBoxOk 4 ⟨1545, 1549, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_92 :
    b6rsm_02abb_evBoxOk 4 ⟨1549, 1553, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_93 :
    b6rsm_02abb_evBoxOk 4 ⟨1553, 1557, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_94 :
    b6rsm_02abb_evBoxOk 4 ⟨1557, 1561, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_95 :
    b6rsm_02abb_evBoxOk 4 ⟨1561, 1565, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_96 :
    b6rsm_02abb_evBoxOk 4 ⟨1565, 1569, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_97 :
    b6rsm_02abb_evBoxOk 4 ⟨1569, 1573, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_98 :
    b6rsm_02abb_evBoxOk 4 ⟨1573, 1577, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_99 :
    b6rsm_02abb_evBoxOk 4 ⟨1577, 1581, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_100 :
    b6rsm_02abb_evBoxOk 4 ⟨1581, 1585, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_101 :
    b6rsm_02abb_evBoxOk 4 ⟨1585, 1589, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_102 :
    b6rsm_02abb_evBoxOk 4 ⟨1589, 1593, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_103 :
    b6rsm_02abb_evBoxOk 4 ⟨1593, 1597, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_104 :
    b6rsm_02abb_evBoxOk 4 ⟨1597, 1601, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_105 :
    b6rsm_02abb_evBoxOk 4 ⟨1601, 1605, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_106 :
    b6rsm_02abb_evBoxOk 4 ⟨1605, 1609, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_107 :
    b6rsm_02abb_evBoxOk 4 ⟨1609, 1613, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_108 :
    b6rsm_02abb_evBoxOk 4 ⟨1613, 1617, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_109 :
    b6rsm_02abb_evBoxOk 4 ⟨1617, 1625, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_110 :
    b6rsm_02abb_evBoxOk 4 ⟨1625, 1633, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_111 :
    b6rsm_02abb_evBoxOk 4 ⟨1633, 1641, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_112 :
    b6rsm_02abb_evBoxOk 4 ⟨1641, 1649, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_113 :
    b6rsm_02abb_evBoxOk 4 ⟨1649, 1657, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_114 :
    b6rsm_02abb_evBoxOk 4 ⟨1657, 1665, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_115 :
    b6rsm_02abb_evBoxOk 4 ⟨1665, 1673, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_116 :
    b6rsm_02abb_evBoxOk 4 ⟨1673, 1681, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_117 :
    b6rsm_02abb_evBoxOk 4 ⟨1681, 1689, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_118 :
    b6rsm_02abb_evBoxOk 4 ⟨1689, 1697, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_119 :
    b6rsm_02abb_evBoxOk 4 ⟨1697, 1705, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_120 :
    b6rsm_02abb_evBoxOk 4 ⟨1705, 1713, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_121 :
    b6rsm_02abb_evBoxOk 4 ⟨1713, 1721, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_122 :
    b6rsm_02abb_evBoxOk 4 ⟨1721, 1729, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_123 :
    b6rsm_02abb_evBoxOk 4 ⟨1729, 1737, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_124 :
    b6rsm_02abb_evBoxOk 4 ⟨1737, 1745, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_125 :
    b6rsm_02abb_evBoxOk 4 ⟨1745, 1753, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_126 :
    b6rsm_02abb_evBoxOk 4 ⟨1753, 1761, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_127 :
    b6rsm_02abb_evBoxOk 4 ⟨1761, 1769, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_128 :
    b6rsm_02abb_evBoxOk 4 ⟨1769, 1773, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_129 :
    b6rsm_02abb_evBoxOk 4 ⟨1773, 1777, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_130 :
    b6rsm_02abb_evBoxOk 4 ⟨1777, 1781, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_131 :
    b6rsm_02abb_evBoxOk 4 ⟨1781, 1785, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_132 :
    b6rsm_02abb_evBoxOk 4 ⟨1785, 1789, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_133 :
    b6rsm_02abb_evBoxOk 4 ⟨1789, 1793, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_134 :
    b6rsm_02abb_evBoxOk 4 ⟨1793, 1797, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_135 :
    b6rsm_02abb_evBoxOk 4 ⟨1797, 1801, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_136 :
    b6rsm_02abb_evBoxOk 4 ⟨1801, 1805, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_137 :
    b6rsm_02abb_evBoxOk 4 ⟨1805, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_138 :
    b6rsm_02abb_evBoxOk 4 ⟨1809, 1813, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_139 :
    b6rsm_02abb_evBoxOk 4 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_140 :
    b6rsm_02abb_evBoxOk 4 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_141 :
    b6rsm_02abb_evBoxOk 4 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_142 :
    b6rsm_02abb_evBoxOk 4 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_143 :
    b6rsm_02abb_evBoxOk 4 ⟨1829, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_144 :
    b6rsm_02abb_evBoxOk 4 ⟨1833, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_145 :
    b6rsm_02abb_evBoxOk 4 ⟨1837, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_146 :
    b6rsm_02abb_evBoxOk 4 ⟨1841, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_147 :
    b6rsm_02abb_evBoxOk 4 ⟨1845, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_148 :
    b6rsm_02abb_evBoxOk 4 ⟨1849, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_149 :
    b6rsm_02abb_evBoxOk 4 ⟨1853, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_150 :
    b6rsm_02abb_evBoxOk 4 ⟨1857, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_151 :
    b6rsm_02abb_evBoxOk 4 ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_152 :
    b6rsm_02abb_evBoxOk 4 ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_153 :
    b6rsm_02abb_evBoxOk 4 ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_154 :
    b6rsm_02abb_evBoxOk 4 ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_155 :
    b6rsm_02abb_evBoxOk 4 ⟨1877, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_156 :
    b6rsm_02abb_evBoxOk 4 ⟨1881, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_157 :
    b6rsm_02abb_evBoxOk 4 ⟨1885, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_158 :
    b6rsm_02abb_evBoxOk 4 ⟨1889, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_159 :
    b6rsm_02abb_evBoxOk 4 ⟨1893, 1897, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_160 :
    b6rsm_02abb_evBoxOk 4 ⟨1897, 1901, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_161 :
    b6rsm_02abb_evBoxOk 4 ⟨1901, 1905, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_162 :
    b6rsm_02abb_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_163 :
    b6rsm_02abb_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_164 :
    b6rsm_02abb_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_165 :
    b6rsm_02abb_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_166 :
    b6rsm_02abb_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_167 :
    b6rsm_02abb_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_168 :
    b6rsm_02abb_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_169 :
    b6rsm_02abb_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_170 :
    b6rsm_02abb_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_171 :
    b6rsm_02abb_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_172 :
    b6rsm_02abb_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_173 :
    b6rsm_02abb_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_174 :
    b6rsm_02abb_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_175 :
    b6rsm_02abb_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_176 :
    b6rsm_02abb_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_177 :
    b6rsm_02abb_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_178 :
    b6rsm_02abb_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_179 :
    b6rsm_02abb_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_180 :
    b6rsm_02abb_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_181 :
    b6rsm_02abb_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_182 :
    b6rsm_02abb_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_183 :
    b6rsm_02abb_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_184 :
    b6rsm_02abb_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_185 :
    b6rsm_02abb_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_186 :
    b6rsm_02abb_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_187 :
    b6rsm_02abb_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_188 :
    b6rsm_02abb_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_189 :
    b6rsm_02abb_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_190 :
    b6rsm_02abb_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_191 :
    b6rsm_02abb_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_192 :
    b6rsm_02abb_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_193 :
    b6rsm_02abb_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_194 :
    b6rsm_02abb_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_195 :
    b6rsm_02abb_evBoxOk 4 ⟨1971, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_196 :
    b6rsm_02abb_evBoxOk 4 ⟨1973, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_197 :
    b6rsm_02abb_evBoxOk 4 ⟨1975, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_198 :
    b6rsm_02abb_evBoxOk 4 ⟨1977, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_199 :
    b6rsm_02abb_evBoxOk 4 ⟨1979, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_200 :
    b6rsm_02abb_evBoxOk 4 ⟨1981, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_201 :
    b6rsm_02abb_evBoxOk 4 ⟨1983, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_202 :
    b6rsm_02abb_evBoxOk 4 ⟨1985, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_203 :
    b6rsm_02abb_evBoxOk 4 ⟨1987, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_204 :
    b6rsm_02abb_evBoxOk 4 ⟨1989, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_205 :
    b6rsm_02abb_evBoxOk 4 ⟨1991, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_206 :
    b6rsm_02abb_evBoxOk 4 ⟨1993, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_207 :
    b6rsm_02abb_evBoxOk 4 ⟨1995, 1997, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_208 :
    b6rsm_02abb_evBoxOk 4 ⟨1997, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_209 :
    b6rsm_02abb_evBoxOk 4 ⟨1999, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_210 :
    b6rsm_02abb_evBoxOk 4 ⟨2001, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_211 :
    b6rsm_02abb_evBoxOk 4 ⟨2003, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_212 :
    b6rsm_02abb_evBoxOk 4 ⟨2005, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_213 :
    b6rsm_02abb_evBoxOk 4 ⟨2007, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_214 :
    b6rsm_02abb_evBoxOk 4 ⟨2009, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_215 :
    b6rsm_02abb_evBoxOk 4 ⟨2011, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_216 :
    b6rsm_02abb_evBoxOk 4 ⟨2013, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_217 :
    b6rsm_02abb_evBoxOk 4 ⟨2015, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_218 :
    b6rsm_02abb_evBoxOk 4 ⟨2017, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_219 :
    b6rsm_02abb_evBoxOk 4 ⟨2019, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_220 :
    b6rsm_02abb_evBoxOk 4 ⟨2021, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_221 :
    b6rsm_02abb_evBoxOk 4 ⟨2023, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_222 :
    b6rsm_02abb_evBoxOk 4 ⟨2025, 2027, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_223 :
    b6rsm_02abb_evBoxOk 4 ⟨2027, 2029, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_224 :
    b6rsm_02abb_evBoxOk 4 ⟨2029, 2031, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_225 :
    b6rsm_02abb_evBoxOk 4 ⟨2031, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_226 :
    b6rsm_02abb_evBoxOk 4 ⟨2033, 2037, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_227 :
    b6rsm_02abb_evBoxOk 4 ⟨2037, 2041, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_228 :
    b6rsm_02abb_evBoxOk 4 ⟨2041, 2045, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_229 :
    b6rsm_02abb_evBoxOk 4 ⟨2045, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_230 :
    b6rsm_02abb_evBoxOk 4 ⟨2049, 2053, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_231 :
    b6rsm_02abb_evBoxOk 4 ⟨2053, 2057, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_232 :
    b6rsm_02abb_evBoxOk 4 ⟨2057, 2061, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_233 :
    b6rsm_02abb_evBoxOk 4 ⟨2061, 2065, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_234 :
    b6rsm_02abb_evBoxOk 4 ⟨2065, 2069, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_235 :
    b6rsm_02abb_evBoxOk 4 ⟨2069, 2073, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_236 :
    b6rsm_02abb_evBoxOk 4 ⟨2073, 2077, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_237 :
    b6rsm_02abb_evBoxOk 4 ⟨2077, 2081, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_238 :
    b6rsm_02abb_evBoxOk 4 ⟨2081, 2085, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_239 :
    b6rsm_02abb_evBoxOk 4 ⟨2085, 2089, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_240 :
    b6rsm_02abb_evBoxOk 4 ⟨2089, 2093, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_241 :
    b6rsm_02abb_evBoxOk 4 ⟨2093, 2097, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_242 :
    b6rsm_02abb_evBoxOk 4 ⟨2097, 2101, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_243 :
    b6rsm_02abb_evBoxOk 4 ⟨2101, 2105, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_244 :
    b6rsm_02abb_evBoxOk 4 ⟨2105, 2109, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_245 :
    b6rsm_02abb_evBoxOk 4 ⟨2109, 2113, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_246 :
    b6rsm_02abb_evBoxOk 4 ⟨2113, 2117, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_247 :
    b6rsm_02abb_evBoxOk 4 ⟨2117, 2121, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_248 :
    b6rsm_02abb_evBoxOk 4 ⟨2121, 2125, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_249 :
    b6rsm_02abb_evBoxOk 4 ⟨2125, 2129, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_250 :
    b6rsm_02abb_evBoxOk 4 ⟨2129, 2133, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_251 :
    b6rsm_02abb_evBoxOk 4 ⟨2133, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_252 :
    b6rsm_02abb_evBoxOk 4 ⟨2137, 2141, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_253 :
    b6rsm_02abb_evBoxOk 4 ⟨2141, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_254 :
    b6rsm_02abb_evBoxOk 4 ⟨2145, 2149, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_255 :
    b6rsm_02abb_evBoxOk 4 ⟨2149, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_256 :
    b6rsm_02abb_evBoxOk 4 ⟨2153, 2157, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_257 :
    b6rsm_02abb_evBoxOk 4 ⟨2157, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_258 :
    b6rsm_02abb_evBoxOk 4 ⟨2161, 2165, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_259 :
    b6rsm_02abb_evBoxOk 4 ⟨2165, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_260 :
    b6rsm_02abb_evBoxOk 4 ⟨2169, 2173, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_261 :
    b6rsm_02abb_evBoxOk 4 ⟨2173, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_262 :
    b6rsm_02abb_evBoxOk 4 ⟨2177, 2181, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_263 :
    b6rsm_02abb_evBoxOk 4 ⟨2181, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_264 :
    b6rsm_02abb_evBoxOk 4 ⟨2185, 2189, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_265 :
    b6rsm_02abb_evBoxOk 4 ⟨2189, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_266 :
    b6rsm_02abb_evBoxOk 4 ⟨2193, 2197, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_267 :
    b6rsm_02abb_evBoxOk 4 ⟨2197, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_268 :
    b6rsm_02abb_evBoxOk 4 ⟨2201, 2205, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_269 :
    b6rsm_02abb_evBoxOk 4 ⟨2205, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_270 :
    b6rsm_02abb_evBoxOk 4 ⟨2209, 2213, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_271 :
    b6rsm_02abb_evBoxOk 4 ⟨2213, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_272 :
    b6rsm_02abb_evBoxOk 4 ⟨2217, 2221, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_273 :
    b6rsm_02abb_evBoxOk 4 ⟨2221, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_274 :
    b6rsm_02abb_evBoxOk 4 ⟨2225, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_275 :
    b6rsm_02abb_evBoxOk 4 ⟨2229, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_276 :
    b6rsm_02abb_evBoxOk 4 ⟨2233, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_277 :
    b6rsm_02abb_evBoxOk 4 ⟨2237, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_278 :
    b6rsm_02abb_evBoxOk 4 ⟨2241, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_279 :
    b6rsm_02abb_evBoxOk 4 ⟨2245, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_280 :
    b6rsm_02abb_evBoxOk 4 ⟨2249, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_281 :
    b6rsm_02abb_evBoxOk 4 ⟨2253, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_282 :
    b6rsm_02abb_evBoxOk 4 ⟨2257, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_283 :
    b6rsm_02abb_evBoxOk 4 ⟨2261, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_284 :
    b6rsm_02abb_evBoxOk 4 ⟨2265, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_285 :
    b6rsm_02abb_evBoxOk 4 ⟨2269, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_286 :
    b6rsm_02abb_evBoxOk 4 ⟨2273, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_287 :
    b6rsm_02abb_evBoxOk 4 ⟨2277, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_288 :
    b6rsm_02abb_evBoxOk 4 ⟨2281, 2289, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_289 :
    b6rsm_02abb_evBoxOk 4 ⟨2289, 2297, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_290 :
    b6rsm_02abb_evBoxOk 4 ⟨2297, 2305, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_291 :
    b6rsm_02abb_evBoxOk 4 ⟨2305, 2313, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_292 :
    b6rsm_02abb_evBoxOk 4 ⟨2313, 2321, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_293 :
    b6rsm_02abb_evBoxOk 4 ⟨2321, 2329, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_294 :
    b6rsm_02abb_evBoxOk 4 ⟨2329, 2337, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_295 :
    b6rsm_02abb_evBoxOk 4 ⟨2337, 2345, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_296 :
    b6rsm_02abb_evBoxOk 4 ⟨2345, 2353, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_297 :
    b6rsm_02abb_evBoxOk 4 ⟨2353, 2361, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_298 :
    b6rsm_02abb_evBoxOk 4 ⟨2361, 2369, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_299 :
    b6rsm_02abb_evBoxOk 4 ⟨2369, 2377, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_300 :
    b6rsm_02abb_evBoxOk 4 ⟨2377, 2385, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_301 :
    b6rsm_02abb_evBoxOk 4 ⟨2385, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_302 :
    b6rsm_02abb_evBoxOk 4 ⟨2393, 2401, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_303 :
    b6rsm_02abb_evBoxOk 4 ⟨2401, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_304 :
    b6rsm_02abb_evBoxOk 4 ⟨2409, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_305 :
    b6rsm_02abb_evBoxOk 4 ⟨2417, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_306 :
    b6rsm_02abb_evBoxOk 4 ⟨2425, 2433, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_307 :
    b6rsm_02abb_evBoxOk 4 ⟨2433, 2441, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_308 :
    b6rsm_02abb_evBoxOk 4 ⟨2441, 2449, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_309 :
    b6rsm_02abb_evBoxOk 4 ⟨2449, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_310 :
    b6rsm_02abb_evBoxOk 4 ⟨2457, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_311 :
    b6rsm_02abb_evBoxOk 4 ⟨2465, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_312 :
    b6rsm_02abb_evBoxOk 4 ⟨2473, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_313 :
    b6rsm_02abb_evBoxOk 4 ⟨2481, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_314 :
    b6rsm_02abb_evBoxOk 4 ⟨2489, 2497, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_315 :
    b6rsm_02abb_evBoxOk 4 ⟨2497, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_316 :
    b6rsm_02abb_evBoxOk 4 ⟨2501, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_317 :
    b6rsm_02abb_evBoxOk 4 ⟨2505, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_318 :
    b6rsm_02abb_evBoxOk 4 ⟨2509, 2513, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_319 :
    b6rsm_02abb_evBoxOk 4 ⟨2513, 2517, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_320 :
    b6rsm_02abb_evBoxOk 4 ⟨2517, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_321 :
    b6rsm_02abb_evBoxOk 4 ⟨2521, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_322 :
    b6rsm_02abb_evBoxOk 4 ⟨2525, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_323 :
    b6rsm_02abb_evBoxOk 4 ⟨2529, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_324 :
    b6rsm_02abb_evBoxOk 4 ⟨2533, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_325 :
    b6rsm_02abb_evBoxOk 4 ⟨2537, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_326 :
    b6rsm_02abb_evBoxOk 4 ⟨2541, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_327 :
    b6rsm_02abb_evBoxOk 4 ⟨2545, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_328 :
    b6rsm_02abb_evBoxOk 4 ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_329 :
    b6rsm_02abb_evBoxOk 4 ⟨2553, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_330 :
    b6rsm_02abb_evBoxOk 4 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_331 :
    b6rsm_02abb_evBoxOk 4 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_332 :
    b6rsm_02abb_evBoxOk 4 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_333 :
    b6rsm_02abb_evBoxOk 4 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_334 :
    b6rsm_02abb_evBoxOk 4 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_335 :
    b6rsm_02abb_evBoxOk 4 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_336 :
    b6rsm_02abb_evBoxOk 4 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_337 :
    b6rsm_02abb_evBoxOk 4 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_338 :
    b6rsm_02abb_evBoxOk 4 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_339 :
    b6rsm_02abb_evBoxOk 4 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_340 :
    b6rsm_02abb_evBoxOk 4 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_341 :
    b6rsm_02abb_evBoxOk 4 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_342 :
    b6rsm_02abb_evBoxOk 4 ⟨2605, 2609, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_343 :
    b6rsm_02abb_evBoxOk 4 ⟨2609, 2613, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_344 :
    b6rsm_02abb_evBoxOk 4 ⟨2613, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_345 :
    b6rsm_02abb_evBoxOk 4 ⟨2617, 2621, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_346 :
    b6rsm_02abb_evBoxOk 4 ⟨2621, 2625, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_347 :
    b6rsm_02abb_evBoxOk 4 ⟨2625, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_348 :
    b6rsm_02abb_evBoxOk 4 ⟨2629, 2633, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_349 :
    b6rsm_02abb_evBoxOk 4 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_350 :
    b6rsm_02abb_evBoxOk 4 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_351 :
    b6rsm_02abb_evBoxOk 4 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_352 :
    b6rsm_02abb_evBoxOk 4 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_353 :
    b6rsm_02abb_evBoxOk 4 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_354 :
    b6rsm_02abb_evBoxOk 4 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_355 :
    b6rsm_02abb_evBoxOk 4 ⟨2657, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_356 :
    b6rsm_02abb_evBoxOk 4 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_357 :
    b6rsm_02abb_evBoxOk 4 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_358 :
    b6rsm_02abb_evBoxOk 4 ⟨2669, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_359 :
    b6rsm_02abb_evBoxOk 4 ⟨2673, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_360 :
    b6rsm_02abb_evBoxOk 4 ⟨2677, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_361 :
    b6rsm_02abb_evBoxOk 4 ⟨2681, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_362 :
    b6rsm_02abb_evBoxOk 4 ⟨2685, 2689, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_363 :
    b6rsm_02abb_evBoxOk 4 ⟨2689, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_364 :
    b6rsm_02abb_evBoxOk 4 ⟨2693, 2697, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_365 :
    b6rsm_02abb_evBoxOk 4 ⟨2697, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_366 :
    b6rsm_02abb_evBoxOk 4 ⟨2701, 2705, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_367 :
    b6rsm_02abb_evBoxOk 4 ⟨2705, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_368 :
    b6rsm_02abb_evBoxOk 4 ⟨2709, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_369 :
    b6rsm_02abb_evBoxOk 4 ⟨2713, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_370 :
    b6rsm_02abb_evBoxOk 4 ⟨2717, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_371 :
    b6rsm_02abb_evBoxOk 4 ⟨2721, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_372 :
    b6rsm_02abb_evBoxOk 4 ⟨2725, 2729, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_373 :
    b6rsm_02abb_evBoxOk 4 ⟨2729, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_374 :
    b6rsm_02abb_evBoxOk 4 ⟨2733, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_375 :
    b6rsm_02abb_evBoxOk 4 ⟨2737, 2745, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_376 :
    b6rsm_02abb_evBoxOk 4 ⟨2745, 2753, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_377 :
    b6rsm_02abb_evBoxOk 4 ⟨2753, 2761, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_378 :
    b6rsm_02abb_evBoxOk 4 ⟨2761, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_379 :
    b6rsm_02abb_evBoxOk 4 ⟨2769, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_380 :
    b6rsm_02abb_evBoxOk 4 ⟨2777, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_381 :
    b6rsm_02abb_evBoxOk 4 ⟨2785, 2793, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_382 :
    b6rsm_02abb_evBoxOk 4 ⟨2793, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_383 :
    b6rsm_02abb_evBoxOk 4 ⟨2801, 2809, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_384 :
    b6rsm_02abb_evBoxOk 4 ⟨2809, 2817, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_385 :
    b6rsm_02abb_evBoxOk 4 ⟨2817, 2825, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_386 :
    b6rsm_02abb_evBoxOk 4 ⟨2825, 2833, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_387 :
    b6rsm_02abb_evBoxOk 4 ⟨2833, 2841, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_388 :
    b6rsm_02abb_evBoxOk 4 ⟨2841, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_389 :
    b6rsm_02abb_evBoxOk 4 ⟨2849, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_390 :
    b6rsm_02abb_evBoxOk 4 ⟨2857, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_391 :
    b6rsm_02abb_evBoxOk 4 ⟨2865, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_392 :
    b6rsm_02abb_evBoxOk 4 ⟨2873, 2881, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_393 :
    b6rsm_02abb_evBoxOk 4 ⟨2881, 2889, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_394 :
    b6rsm_02abb_evBoxOk 4 ⟨2889, 2897, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_395 :
    b6rsm_02abb_evBoxOk 4 ⟨2897, 2905, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_396 :
    b6rsm_02abb_evBoxOk 4 ⟨2905, 2921, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_397 :
    b6rsm_02abb_evBoxOk 4 ⟨2921, 2937, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_398 :
    b6rsm_02abb_evBoxOk 4 ⟨2937, 2953, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_399 :
    b6rsm_02abb_evBoxOk 4 ⟨2953, 2969, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_400 :
    b6rsm_02abb_evBoxOk 4 ⟨2969, 2985, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_401 :
    b6rsm_02abb_evBoxOk 4 ⟨2985, 3001, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_402 :
    b6rsm_02abb_evBoxOk 4 ⟨3001, 3017, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_403 :
    b6rsm_02abb_evBoxOk 4 ⟨3017, 3033, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_404 :
    b6rsm_02abb_evBoxOk 4 ⟨3033, 3049, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_405 :
    b6rsm_02abb_evBoxOk 4 ⟨3049, 3065, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_406 :
    b6rsm_02abb_evBoxOk 4 ⟨3065, 3081, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_407 :
    b6rsm_02abb_evBoxOk 4 ⟨3081, 3097, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_408 :
    b6rsm_02abb_evBoxOk 4 ⟨3097, 3113, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_409 :
    b6rsm_02abb_evBoxOk 4 ⟨3113, 3129, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_410 :
    b6rsm_02abb_evBoxOk 4 ⟨3129, 3145, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_411 :
    b6rsm_02abb_evBoxOk 4 ⟨3145, 3161, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_412 :
    b6rsm_02abb_evBoxOk 4 ⟨3161, 3177, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_413 :
    b6rsm_02abb_evBoxOk 4 ⟨3177, 3193, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_414 :
    b6rsm_02abb_evBoxOk 4 ⟨3193, 3209, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_415 :
    b6rsm_02abb_evBoxOk 4 ⟨3209, 3241, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_416 :
    b6rsm_02abb_evBoxOk 4 ⟨3241, 3273, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_417 :
    b6rsm_02abb_evBoxOk 4 ⟨3273, 3305, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_418 :
    b6rsm_02abb_evBoxOk 4 ⟨3305, 3337, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_419 :
    b6rsm_02abb_evBoxOk 4 ⟨3337, 3369, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_420 :
    b6rsm_02abb_evBoxOk 4 ⟨3369, 3401, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_421 :
    b6rsm_02abb_evBoxOk 4 ⟨3401, 3433, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_422 :
    b6rsm_02abb_evBoxOk 4 ⟨3433, 3465, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_423 :
    b6rsm_02abb_evBoxOk 4 ⟨3465, 3497, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_424 :
    b6rsm_02abb_evBoxOk 4 ⟨3497, 3529, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_425 :
    b6rsm_02abb_evBoxOk 4 ⟨3529, 3561, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_426 :
    b6rsm_02abb_evBoxOk 4 ⟨3561, 3593, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_427 :
    b6rsm_02abb_evBoxOk 4 ⟨3593, 3625, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_428 :
    b6rsm_02abb_evBoxOk 4 ⟨3625, 3657, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_429 :
    b6rsm_02abb_evBoxOk 4 ⟨3657, 3689, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_430 :
    b6rsm_02abb_evBoxOk 4 ⟨3689, 3721, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_431 :
    b6rsm_02abb_evBoxOk 4 ⟨3721, 3753, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_432 :
    b6rsm_02abb_evBoxOk 4 ⟨3753, 3785, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_433 :
    b6rsm_02abb_evBoxOk 4 ⟨3785, 3817, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_434 :
    b6rsm_02abb_evBoxOk 4 ⟨3817, 3881, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_435 :
    b6rsm_02abb_evBoxOk 4 ⟨3881, 3945, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_436 :
    b6rsm_02abb_evBoxOk 4 ⟨3945, 4009, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_437 :
    b6rsm_02abb_evBoxOk 4 ⟨4009, 4073, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_438 :
    b6rsm_02abb_evBoxOk 4 ⟨4073, 4137, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_439 :
    b6rsm_02abb_evBoxOk 4 ⟨4137, 4201, 256, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_440 :
    b6rsm_02abb_evBoxOk 4 ⟨4201, 4265, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_441 :
    b6rsm_02abb_evBoxOk 4 ⟨4265, 4329, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_442 :
    b6rsm_02abb_evBoxOk 4 ⟨4329, 4393, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_443 :
    b6rsm_02abb_evBoxOk 4 ⟨4393, 4457, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_444 :
    b6rsm_02abb_evBoxOk 4 ⟨4457, 4521, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_445 :
    b6rsm_02abb_evBoxOk 4 ⟨4521, 4585, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_446 :
    b6rsm_02abb_evBoxOk 4 ⟨4585, 4649, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_447 :
    b6rsm_02abb_evBoxOk 4 ⟨4649, 4713, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_448 :
    b6rsm_02abb_evBoxOk 4 ⟨4713, 4777, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_449 :
    b6rsm_02abb_evBoxOk 4 ⟨4777, 4841, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_450 :
    b6rsm_02abb_evBoxOk 4 ⟨4841, 4905, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_451 :
    b6rsm_02abb_evBoxOk 4 ⟨4905, 4969, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_452 :
    b6rsm_02abb_evBoxOk 4 ⟨4969, 5033, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_453 :
    b6rsm_02abb_evBoxOk 4 ⟨5033, 5161, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_454 :
    b6rsm_02abb_evBoxOk 4 ⟨5161, 5289, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_455 :
    b6rsm_02abb_evBoxOk 4 ⟨5289, 5417, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_456 :
    b6rsm_02abb_evBoxOk 4 ⟨5417, 5545, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_457 :
    b6rsm_02abb_evBoxOk 4 ⟨5545, 5673, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_458 :
    b6rsm_02abb_evBoxOk 4 ⟨5673, 5801, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_459 :
    b6rsm_02abb_evBoxOk 4 ⟨5801, 5929, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_460 :
    b6rsm_02abb_evBoxOk 4 ⟨5929, 6057, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_461 :
    b6rsm_02abb_evBoxOk 4 ⟨6057, 6185, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_462 :
    b6rsm_02abb_evBoxOk 4 ⟨6185, 6313, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_463 :
    b6rsm_02abb_evBoxOk 4 ⟨6313, 6441, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_464 :
    b6rsm_02abb_evBoxOk 4 ⟨6441, 6569, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_465 :
    b6rsm_02abb_evBoxOk 4 ⟨6569, 6697, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_466 :
    b6rsm_02abb_evBoxOk 4 ⟨6697, 6825, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_467 :
    b6rsm_02abb_evBoxOk 4 ⟨6825, 6953, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_468 :
    b6rsm_02abb_evBoxOk 4 ⟨6953, 7081, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_469 :
    b6rsm_02abb_evBoxOk 4 ⟨7081, 7209, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_470 :
    b6rsm_02abb_evBoxOk 4 ⟨7209, 7337, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_471 :
    b6rsm_02abb_evBoxOk 4 ⟨7337, 7465, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_472 :
    b6rsm_02abb_evBoxOk 4 ⟨7465, 7721, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_473 :
    b6rsm_02abb_evBoxOk 4 ⟨7721, 7977, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_474 :
    b6rsm_02abb_evBoxOk 4 ⟨7977, 8233, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_475 :
    b6rsm_02abb_evBoxOk 4 ⟨8233, 8489, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_476 :
    b6rsm_02abb_evBoxOk 4 ⟨8489, 8745, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_477 :
    b6rsm_02abb_evBoxOk 4 ⟨8745, 9001, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_478 :
    b6rsm_02abb_evBoxOk 4 ⟨9001, 9257, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_479 :
    b6rsm_02abb_evBoxOk 4 ⟨9257, 9513, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_480 :
    b6rsm_02abb_evBoxOk 4 ⟨9513, 9769, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_481 :
    b6rsm_02abb_evBoxOk 4 ⟨9769, 10025, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_482 :
    b6rsm_02abb_evBoxOk 4 ⟨10025, 10281, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_483 :
    b6rsm_02abb_evBoxOk 4 ⟨10281, 10537, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_484 :
    b6rsm_02abb_evBoxOk 4 ⟨10537, 10793, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_485 :
    b6rsm_02abb_evBoxOk 4 ⟨10793, 11049, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_486 :
    b6rsm_02abb_evBoxOk 4 ⟨11049, 11305, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_487 :
    b6rsm_02abb_evBoxOk 4 ⟨11305, 11561, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_488 :
    b6rsm_02abb_evBoxOk 4 ⟨11561, 11817, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_489 :
    b6rsm_02abb_evBoxOk 4 ⟨23634, 24105, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_490 :
    b6rsm_02abb_evBoxOk 4 ⟨24105, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      1457 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      5 1 (b6rsm_02abb_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_59 <|
  hr
private theorem b6rsm_02abb_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      1705 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      1457 256 (b6rsm_02abb_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_119 <|
  hr
private theorem b6rsm_02abb_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      1941 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      1705 256 (b6rsm_02abb_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_179 <|
  hr
private theorem b6rsm_02abb_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      2089 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      1941 256 (b6rsm_02abb_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_239 <|
  hr
private theorem b6rsm_02abb_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      2377 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      2089 256 (b6rsm_02abb_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_299 <|
  hr
private theorem b6rsm_02abb_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      2677 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      2377 256 (b6rsm_02abb_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_359 <|
  hr
private theorem b6rsm_02abb_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      3369 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      2677 256 (b6rsm_02abb_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_419 <|
  hr
private theorem b6rsm_02abb_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      9513 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      3369 256 (b6rsm_02abb_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_479 <|
  hr
private theorem b6rsm_02abb_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      9513 256 b6rsm_02abb_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev4_490 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6rsm_02abb_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      4 48 1
      5 1 b6rsm_02abb_ev4_boxes = true :=
  b6rsm_02abb_ev4_ok_s0 <|
  b6rsm_02abb_ev4_ok_s1 <|
  b6rsm_02abb_ev4_ok_s2 <|
  b6rsm_02abb_ev4_ok_s3 <|
  b6rsm_02abb_ev4_ok_s4 <|
  b6rsm_02abb_ev4_ok_s5 <|
  b6rsm_02abb_ev4_ok_s6 <|
  b6rsm_02abb_ev4_ok_s7 <|
  b6rsm_02abb_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
