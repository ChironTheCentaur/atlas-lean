/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05U02Core

/-!
# Mixed Even Chunk 2 for `[0.5165,0.517]x[1.394,1.39425]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t05u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05u_02_ev4_0 :
    m9t05u_02_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_1 :
    m9t05u_02_evBoxOk 4 ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_2 :
    m9t05u_02_evBoxOk 4 ⟨1283, 1285, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_3 :
    m9t05u_02_evBoxOk 4 ⟨1285, 1287, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_4 :
    m9t05u_02_evBoxOk 4 ⟨1287, 1289, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_5 :
    m9t05u_02_evBoxOk 4 ⟨1289, 1291, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_6 :
    m9t05u_02_evBoxOk 4 ⟨1291, 1293, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_7 :
    m9t05u_02_evBoxOk 4 ⟨1293, 1295, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_8 :
    m9t05u_02_evBoxOk 4 ⟨1295, 1297, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_9 :
    m9t05u_02_evBoxOk 4 ⟨1297, 1299, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_10 :
    m9t05u_02_evBoxOk 4 ⟨1299, 1301, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_11 :
    m9t05u_02_evBoxOk 4 ⟨1301, 1303, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_12 :
    m9t05u_02_evBoxOk 4 ⟨1303, 1305, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_13 :
    m9t05u_02_evBoxOk 4 ⟨1305, 1307, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_14 :
    m9t05u_02_evBoxOk 4 ⟨1307, 1309, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_15 :
    m9t05u_02_evBoxOk 4 ⟨1309, 1311, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_16 :
    m9t05u_02_evBoxOk 4 ⟨1311, 1313, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_17 :
    m9t05u_02_evBoxOk 4 ⟨1313, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_18 :
    m9t05u_02_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_19 :
    m9t05u_02_evBoxOk 4 ⟨1317, 1319, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_20 :
    m9t05u_02_evBoxOk 4 ⟨1319, 1321, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_21 :
    m9t05u_02_evBoxOk 4 ⟨1321, 1323, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_22 :
    m9t05u_02_evBoxOk 4 ⟨1323, 1325, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_23 :
    m9t05u_02_evBoxOk 4 ⟨1325, 1327, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_24 :
    m9t05u_02_evBoxOk 4 ⟨1327, 1329, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_25 :
    m9t05u_02_evBoxOk 4 ⟨1329, 1331, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_26 :
    m9t05u_02_evBoxOk 4 ⟨1331, 1333, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_27 :
    m9t05u_02_evBoxOk 4 ⟨1333, 1335, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_28 :
    m9t05u_02_evBoxOk 4 ⟨1335, 1337, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_29 :
    m9t05u_02_evBoxOk 4 ⟨1337, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_30 :
    m9t05u_02_evBoxOk 4 ⟨1339, 1343, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_31 :
    m9t05u_02_evBoxOk 4 ⟨1343, 1347, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_32 :
    m9t05u_02_evBoxOk 4 ⟨1347, 1351, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_33 :
    m9t05u_02_evBoxOk 4 ⟨1351, 1355, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_34 :
    m9t05u_02_evBoxOk 4 ⟨1355, 1359, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_35 :
    m9t05u_02_evBoxOk 4 ⟨1359, 1363, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_36 :
    m9t05u_02_evBoxOk 4 ⟨1363, 1367, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_37 :
    m9t05u_02_evBoxOk 4 ⟨1367, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_38 :
    m9t05u_02_evBoxOk 4 ⟨1371, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_39 :
    m9t05u_02_evBoxOk 4 ⟨1375, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_40 :
    m9t05u_02_evBoxOk 4 ⟨1379, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_41 :
    m9t05u_02_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_42 :
    m9t05u_02_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_43 :
    m9t05u_02_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_44 :
    m9t05u_02_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_45 :
    m9t05u_02_evBoxOk 4 ⟨1391, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_46 :
    m9t05u_02_evBoxOk 4 ⟨1393, 1395, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_47 :
    m9t05u_02_evBoxOk 4 ⟨1395, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_48 :
    m9t05u_02_evBoxOk 4 ⟨1397, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_49 :
    m9t05u_02_evBoxOk 4 ⟨1399, 1401, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_50 :
    m9t05u_02_evBoxOk 4 ⟨1401, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_51 :
    m9t05u_02_evBoxOk 4 ⟨1403, 1405, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_52 :
    m9t05u_02_evBoxOk 4 ⟨1405, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_53 :
    m9t05u_02_evBoxOk 4 ⟨1407, 1409, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_54 :
    m9t05u_02_evBoxOk 4 ⟨1409, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_55 :
    m9t05u_02_evBoxOk 4 ⟨1411, 1413, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_56 :
    m9t05u_02_evBoxOk 4 ⟨1413, 1415, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_57 :
    m9t05u_02_evBoxOk 4 ⟨1415, 1417, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_58 :
    m9t05u_02_evBoxOk 4 ⟨1417, 1419, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_59 :
    m9t05u_02_evBoxOk 4 ⟨1419, 1420, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_60 :
    m9t05u_02_evBoxOk 4 ⟨1420, 1421, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_61 :
    m9t05u_02_evBoxOk 4 ⟨1421, 1422, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_62 :
    m9t05u_02_evBoxOk 4 ⟨1422, 1423, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_63 :
    m9t05u_02_evBoxOk 4 ⟨1423, 1424, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_64 :
    m9t05u_02_evBoxOk 4 ⟨1424, 1425, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_65 :
    m9t05u_02_evBoxOk 4 ⟨1425, 1426, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_66 :
    m9t05u_02_evBoxOk 4 ⟨1426, 1427, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_67 :
    m9t05u_02_evBoxOk 4 ⟨1427, 1428, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_68 :
    m9t05u_02_evBoxOk 4 ⟨1428, 1429, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_69 :
    m9t05u_02_evBoxOk 4 ⟨1429, 1430, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_70 :
    m9t05u_02_evBoxOk 4 ⟨1430, 1431, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_71 :
    m9t05u_02_evBoxOk 4 ⟨1431, 1432, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_72 :
    m9t05u_02_evBoxOk 4 ⟨1432, 1433, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_73 :
    m9t05u_02_evBoxOk 4 ⟨1433, 1434, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_74 :
    m9t05u_02_evBoxOk 4 ⟨1434, 1435, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_75 :
    m9t05u_02_evBoxOk 4 ⟨1435, 1437, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_76 :
    m9t05u_02_evBoxOk 4 ⟨1437, 1439, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_77 :
    m9t05u_02_evBoxOk 4 ⟨1439, 1441, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_78 :
    m9t05u_02_evBoxOk 4 ⟨1441, 1443, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_79 :
    m9t05u_02_evBoxOk 4 ⟨1443, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_80 :
    m9t05u_02_evBoxOk 4 ⟨1445, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_81 :
    m9t05u_02_evBoxOk 4 ⟨1447, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_82 :
    m9t05u_02_evBoxOk 4 ⟨1449, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_83 :
    m9t05u_02_evBoxOk 4 ⟨1451, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_84 :
    m9t05u_02_evBoxOk 4 ⟨1453, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_85 :
    m9t05u_02_evBoxOk 4 ⟨1455, 1457, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_86 :
    m9t05u_02_evBoxOk 4 ⟨1457, 1459, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_87 :
    m9t05u_02_evBoxOk 4 ⟨1459, 1461, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_88 :
    m9t05u_02_evBoxOk 4 ⟨1461, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_89 :
    m9t05u_02_evBoxOk 4 ⟨1463, 1465, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_90 :
    m9t05u_02_evBoxOk 4 ⟨1465, 1467, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_91 :
    m9t05u_02_evBoxOk 4 ⟨1467, 1469, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_92 :
    m9t05u_02_evBoxOk 4 ⟨1469, 1471, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_93 :
    m9t05u_02_evBoxOk 4 ⟨1471, 1473, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_94 :
    m9t05u_02_evBoxOk 4 ⟨1473, 1477, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_95 :
    m9t05u_02_evBoxOk 4 ⟨1477, 1481, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_96 :
    m9t05u_02_evBoxOk 4 ⟨1481, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_97 :
    m9t05u_02_evBoxOk 4 ⟨1485, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_98 :
    m9t05u_02_evBoxOk 4 ⟨1489, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_99 :
    m9t05u_02_evBoxOk 4 ⟨1493, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_100 :
    m9t05u_02_evBoxOk 4 ⟨1497, 1501, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_101 :
    m9t05u_02_evBoxOk 4 ⟨1501, 1505, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_102 :
    m9t05u_02_evBoxOk 4 ⟨1505, 1509, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_103 :
    m9t05u_02_evBoxOk 4 ⟨1509, 1513, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_104 :
    m9t05u_02_evBoxOk 4 ⟨1513, 1517, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_105 :
    m9t05u_02_evBoxOk 4 ⟨1517, 1521, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_106 :
    m9t05u_02_evBoxOk 4 ⟨1521, 1525, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_107 :
    m9t05u_02_evBoxOk 4 ⟨1525, 1529, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_108 :
    m9t05u_02_evBoxOk 4 ⟨1529, 1533, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_109 :
    m9t05u_02_evBoxOk 4 ⟨1533, 1537, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_110 :
    m9t05u_02_evBoxOk 4 ⟨1537, 1541, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_111 :
    m9t05u_02_evBoxOk 4 ⟨1541, 1545, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_112 :
    m9t05u_02_evBoxOk 4 ⟨1545, 1549, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_113 :
    m9t05u_02_evBoxOk 4 ⟨1549, 1553, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_114 :
    m9t05u_02_evBoxOk 4 ⟨1553, 1557, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_115 :
    m9t05u_02_evBoxOk 4 ⟨1557, 1561, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_116 :
    m9t05u_02_evBoxOk 4 ⟨1561, 1565, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_117 :
    m9t05u_02_evBoxOk 4 ⟨1565, 1569, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_118 :
    m9t05u_02_evBoxOk 4 ⟨1569, 1573, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_119 :
    m9t05u_02_evBoxOk 4 ⟨1573, 1577, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_120 :
    m9t05u_02_evBoxOk 4 ⟨1577, 1581, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_121 :
    m9t05u_02_evBoxOk 4 ⟨1581, 1585, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_122 :
    m9t05u_02_evBoxOk 4 ⟨1585, 1589, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_123 :
    m9t05u_02_evBoxOk 4 ⟨1589, 1593, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_124 :
    m9t05u_02_evBoxOk 4 ⟨1593, 1597, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_125 :
    m9t05u_02_evBoxOk 4 ⟨1597, 1601, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_126 :
    m9t05u_02_evBoxOk 4 ⟨1601, 1605, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_127 :
    m9t05u_02_evBoxOk 4 ⟨1605, 1609, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_128 :
    m9t05u_02_evBoxOk 4 ⟨1609, 1613, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_129 :
    m9t05u_02_evBoxOk 4 ⟨1613, 1617, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_130 :
    m9t05u_02_evBoxOk 4 ⟨1617, 1621, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_131 :
    m9t05u_02_evBoxOk 4 ⟨1621, 1625, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_132 :
    m9t05u_02_evBoxOk 4 ⟨1625, 1629, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_133 :
    m9t05u_02_evBoxOk 4 ⟨1629, 1633, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_134 :
    m9t05u_02_evBoxOk 4 ⟨1633, 1637, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_135 :
    m9t05u_02_evBoxOk 4 ⟨1637, 1641, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_136 :
    m9t05u_02_evBoxOk 4 ⟨1641, 1645, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_137 :
    m9t05u_02_evBoxOk 4 ⟨1645, 1649, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_138 :
    m9t05u_02_evBoxOk 4 ⟨1649, 1653, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_139 :
    m9t05u_02_evBoxOk 4 ⟨1653, 1657, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_140 :
    m9t05u_02_evBoxOk 4 ⟨1657, 1661, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_141 :
    m9t05u_02_evBoxOk 4 ⟨1661, 1665, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_142 :
    m9t05u_02_evBoxOk 4 ⟨1665, 1667, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_143 :
    m9t05u_02_evBoxOk 4 ⟨1667, 1669, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_144 :
    m9t05u_02_evBoxOk 4 ⟨1669, 1671, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_145 :
    m9t05u_02_evBoxOk 4 ⟨1671, 1673, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_146 :
    m9t05u_02_evBoxOk 4 ⟨1673, 1675, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_147 :
    m9t05u_02_evBoxOk 4 ⟨1675, 1677, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_148 :
    m9t05u_02_evBoxOk 4 ⟨1677, 1679, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_149 :
    m9t05u_02_evBoxOk 4 ⟨1679, 1681, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_150 :
    m9t05u_02_evBoxOk 4 ⟨1681, 1683, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_151 :
    m9t05u_02_evBoxOk 4 ⟨1683, 1685, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_152 :
    m9t05u_02_evBoxOk 4 ⟨1685, 1687, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_153 :
    m9t05u_02_evBoxOk 4 ⟨1687, 1689, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_154 :
    m9t05u_02_evBoxOk 4 ⟨1689, 1691, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_155 :
    m9t05u_02_evBoxOk 4 ⟨1691, 1693, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_156 :
    m9t05u_02_evBoxOk 4 ⟨1693, 1695, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_157 :
    m9t05u_02_evBoxOk 4 ⟨1695, 1697, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_158 :
    m9t05u_02_evBoxOk 4 ⟨1697, 1699, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_159 :
    m9t05u_02_evBoxOk 4 ⟨1699, 1701, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_160 :
    m9t05u_02_evBoxOk 4 ⟨1701, 1703, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_161 :
    m9t05u_02_evBoxOk 4 ⟨1703, 1705, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_162 :
    m9t05u_02_evBoxOk 4 ⟨1705, 1707, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_163 :
    m9t05u_02_evBoxOk 4 ⟨1707, 1709, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_164 :
    m9t05u_02_evBoxOk 4 ⟨1709, 1711, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_165 :
    m9t05u_02_evBoxOk 4 ⟨1711, 1713, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_166 :
    m9t05u_02_evBoxOk 4 ⟨1713, 1715, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_167 :
    m9t05u_02_evBoxOk 4 ⟨1715, 1717, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_168 :
    m9t05u_02_evBoxOk 4 ⟨1717, 1719, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_169 :
    m9t05u_02_evBoxOk 4 ⟨1719, 1721, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_170 :
    m9t05u_02_evBoxOk 4 ⟨1721, 1723, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_171 :
    m9t05u_02_evBoxOk 4 ⟨1723, 1725, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_172 :
    m9t05u_02_evBoxOk 4 ⟨1725, 1727, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_173 :
    m9t05u_02_evBoxOk 4 ⟨1727, 1729, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_174 :
    m9t05u_02_evBoxOk 4 ⟨1729, 1733, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_175 :
    m9t05u_02_evBoxOk 4 ⟨1733, 1737, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_176 :
    m9t05u_02_evBoxOk 4 ⟨1737, 1741, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_177 :
    m9t05u_02_evBoxOk 4 ⟨1741, 1745, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_178 :
    m9t05u_02_evBoxOk 4 ⟨1745, 1749, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_179 :
    m9t05u_02_evBoxOk 4 ⟨1749, 1753, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_180 :
    m9t05u_02_evBoxOk 4 ⟨1753, 1757, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_181 :
    m9t05u_02_evBoxOk 4 ⟨1757, 1761, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_182 :
    m9t05u_02_evBoxOk 4 ⟨1761, 1765, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_183 :
    m9t05u_02_evBoxOk 4 ⟨1765, 1769, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_184 :
    m9t05u_02_evBoxOk 4 ⟨1769, 1773, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_185 :
    m9t05u_02_evBoxOk 4 ⟨1773, 1777, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_186 :
    m9t05u_02_evBoxOk 4 ⟨1777, 1781, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_187 :
    m9t05u_02_evBoxOk 4 ⟨1781, 1785, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_188 :
    m9t05u_02_evBoxOk 4 ⟨1785, 1789, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_189 :
    m9t05u_02_evBoxOk 4 ⟨1789, 1793, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_190 :
    m9t05u_02_evBoxOk 4 ⟨1793, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_191 :
    m9t05u_02_evBoxOk 4 ⟨1797, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_192 :
    m9t05u_02_evBoxOk 4 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_193 :
    m9t05u_02_evBoxOk 4 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_194 :
    m9t05u_02_evBoxOk 4 ⟨1809, 1813, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_195 :
    m9t05u_02_evBoxOk 4 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_196 :
    m9t05u_02_evBoxOk 4 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_197 :
    m9t05u_02_evBoxOk 4 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_198 :
    m9t05u_02_evBoxOk 4 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_199 :
    m9t05u_02_evBoxOk 4 ⟨1829, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_200 :
    m9t05u_02_evBoxOk 4 ⟨1833, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_201 :
    m9t05u_02_evBoxOk 4 ⟨1837, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_202 :
    m9t05u_02_evBoxOk 4 ⟨1841, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_203 :
    m9t05u_02_evBoxOk 4 ⟨1845, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_204 :
    m9t05u_02_evBoxOk 4 ⟨1849, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_205 :
    m9t05u_02_evBoxOk 4 ⟨1853, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_206 :
    m9t05u_02_evBoxOk 4 ⟨1857, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_207 :
    m9t05u_02_evBoxOk 4 ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_208 :
    m9t05u_02_evBoxOk 4 ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_209 :
    m9t05u_02_evBoxOk 4 ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_210 :
    m9t05u_02_evBoxOk 4 ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_211 :
    m9t05u_02_evBoxOk 4 ⟨1877, 1881, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_212 :
    m9t05u_02_evBoxOk 4 ⟨1881, 1885, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_213 :
    m9t05u_02_evBoxOk 4 ⟨1885, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_214 :
    m9t05u_02_evBoxOk 4 ⟨1887, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_215 :
    m9t05u_02_evBoxOk 4 ⟨1889, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_216 :
    m9t05u_02_evBoxOk 4 ⟨1891, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_217 :
    m9t05u_02_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_218 :
    m9t05u_02_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_219 :
    m9t05u_02_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_220 :
    m9t05u_02_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_221 :
    m9t05u_02_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_222 :
    m9t05u_02_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_223 :
    m9t05u_02_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_224 :
    m9t05u_02_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_225 :
    m9t05u_02_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_226 :
    m9t05u_02_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_227 :
    m9t05u_02_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_228 :
    m9t05u_02_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_229 :
    m9t05u_02_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_230 :
    m9t05u_02_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_231 :
    m9t05u_02_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_232 :
    m9t05u_02_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_233 :
    m9t05u_02_evBoxOk 4 ⟨1925, 1927, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_234 :
    m9t05u_02_evBoxOk 4 ⟨1927, 1929, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_235 :
    m9t05u_02_evBoxOk 4 ⟨1929, 1931, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_236 :
    m9t05u_02_evBoxOk 4 ⟨1931, 1933, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_237 :
    m9t05u_02_evBoxOk 4 ⟨1933, 1935, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_238 :
    m9t05u_02_evBoxOk 4 ⟨1935, 1937, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_239 :
    m9t05u_02_evBoxOk 4 ⟨1937, 1939, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_240 :
    m9t05u_02_evBoxOk 4 ⟨1939, 1940, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_241 :
    m9t05u_02_evBoxOk 4 ⟨1940, 1941, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_242 :
    m9t05u_02_evBoxOk 4 ⟨1941, 1942, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_243 :
    m9t05u_02_evBoxOk 4 ⟨1942, 1943, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_244 :
    m9t05u_02_evBoxOk 4 ⟨1943, 1944, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_245 :
    m9t05u_02_evBoxOk 4 ⟨1944, 1945, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_246 :
    m9t05u_02_evBoxOk 4 ⟨1945, 1946, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_247 :
    m9t05u_02_evBoxOk 4 ⟨1946, 1947, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_248 :
    m9t05u_02_evBoxOk 4 ⟨1947, 1948, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_249 :
    m9t05u_02_evBoxOk 4 ⟨1948, 1949, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_250 :
    m9t05u_02_evBoxOk 4 ⟨1949, 1950, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_251 :
    m9t05u_02_evBoxOk 4 ⟨1950, 1951, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_252 :
    m9t05u_02_evBoxOk 4 ⟨1951, 1952, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_253 :
    m9t05u_02_evBoxOk 4 ⟨1952, 1953, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_254 :
    m9t05u_02_evBoxOk 4 ⟨1953, 1954, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_255 :
    m9t05u_02_evBoxOk 4 ⟨1954, 1955, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_256 :
    m9t05u_02_evBoxOk 4 ⟨1955, 1956, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_257 :
    m9t05u_02_evBoxOk 4 ⟨1956, 1957, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_258 :
    m9t05u_02_evBoxOk 4 ⟨1957, 1958, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_259 :
    m9t05u_02_evBoxOk 4 ⟨979, 980, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_260 :
    m9t05u_02_evBoxOk 4 ⟨980, 981, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_261 :
    m9t05u_02_evBoxOk 4 ⟨981, 982, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_262 :
    m9t05u_02_evBoxOk 4 ⟨982, 983, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_263 :
    m9t05u_02_evBoxOk 4 ⟨983, 984, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_264 :
    m9t05u_02_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_265 :
    m9t05u_02_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_266 :
    m9t05u_02_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_267 :
    m9t05u_02_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_268 :
    m9t05u_02_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_269 :
    m9t05u_02_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_270 :
    m9t05u_02_evBoxOk 4 ⟨990, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_271 :
    m9t05u_02_evBoxOk 4 ⟨991, 992, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_272 :
    m9t05u_02_evBoxOk 4 ⟨992, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_273 :
    m9t05u_02_evBoxOk 4 ⟨993, 994, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_274 :
    m9t05u_02_evBoxOk 4 ⟨994, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_275 :
    m9t05u_02_evBoxOk 4 ⟨995, 996, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_276 :
    m9t05u_02_evBoxOk 4 ⟨996, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_277 :
    m9t05u_02_evBoxOk 4 ⟨997, 998, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_278 :
    m9t05u_02_evBoxOk 4 ⟨998, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_279 :
    m9t05u_02_evBoxOk 4 ⟨999, 1000, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_280 :
    m9t05u_02_evBoxOk 4 ⟨1000, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_281 :
    m9t05u_02_evBoxOk 4 ⟨1001, 1002, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_282 :
    m9t05u_02_evBoxOk 4 ⟨501, 502, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_283 :
    m9t05u_02_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_284 :
    m9t05u_02_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_285 :
    m9t05u_02_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_286 :
    m9t05u_02_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_287 :
    m9t05u_02_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_288 :
    m9t05u_02_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_289 :
    m9t05u_02_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_290 :
    m9t05u_02_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_291 :
    m9t05u_02_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_292 :
    m9t05u_02_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_293 :
    m9t05u_02_evBoxOk 4 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_294 :
    m9t05u_02_evBoxOk 4 ⟨513, 514, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_295 :
    m9t05u_02_evBoxOk 4 ⟨514, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_296 :
    m9t05u_02_evBoxOk 4 ⟨515, 516, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_297 :
    m9t05u_02_evBoxOk 4 ⟨516, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_298 :
    m9t05u_02_evBoxOk 4 ⟨517, 518, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_299 :
    m9t05u_02_evBoxOk 4 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_300 :
    m9t05u_02_evBoxOk 4 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_301 :
    m9t05u_02_evBoxOk 4 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_302 :
    m9t05u_02_evBoxOk 4 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_303 :
    m9t05u_02_evBoxOk 4 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_304 :
    m9t05u_02_evBoxOk 4 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_305 :
    m9t05u_02_evBoxOk 4 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_306 :
    m9t05u_02_evBoxOk 4 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_307 :
    m9t05u_02_evBoxOk 4 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_308 :
    m9t05u_02_evBoxOk 4 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_309 :
    m9t05u_02_evBoxOk 4 ⟨264, 265, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_310 :
    m9t05u_02_evBoxOk 4 ⟨265, 266, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_311 :
    m9t05u_02_evBoxOk 4 ⟨266, 267, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_312 :
    m9t05u_02_evBoxOk 4 ⟨267, 268, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_313 :
    m9t05u_02_evBoxOk 4 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_314 :
    m9t05u_02_evBoxOk 4 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_315 :
    m9t05u_02_evBoxOk 4 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_316 :
    m9t05u_02_evBoxOk 4 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_317 :
    m9t05u_02_evBoxOk 4 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_318 :
    m9t05u_02_evBoxOk 4 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_319 :
    m9t05u_02_evBoxOk 4 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_320 :
    m9t05u_02_evBoxOk 4 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_321 :
    m9t05u_02_evBoxOk 4 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_322 :
    m9t05u_02_evBoxOk 4 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_323 :
    m9t05u_02_evBoxOk 4 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_324 :
    m9t05u_02_evBoxOk 4 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_325 :
    m9t05u_02_evBoxOk 4 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_326 :
    m9t05u_02_evBoxOk 4 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_327 :
    m9t05u_02_evBoxOk 4 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_328 :
    m9t05u_02_evBoxOk 4 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_329 :
    m9t05u_02_evBoxOk 4 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_330 :
    m9t05u_02_evBoxOk 4 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_331 :
    m9t05u_02_evBoxOk 4 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_332 :
    m9t05u_02_evBoxOk 4 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_333 :
    m9t05u_02_evBoxOk 4 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_334 :
    m9t05u_02_evBoxOk 4 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_335 :
    m9t05u_02_evBoxOk 4 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_336 :
    m9t05u_02_evBoxOk 4 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_337 :
    m9t05u_02_evBoxOk 4 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_338 :
    m9t05u_02_evBoxOk 4 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_339 :
    m9t05u_02_evBoxOk 4 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_340 :
    m9t05u_02_evBoxOk 4 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_341 :
    m9t05u_02_evBoxOk 4 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_342 :
    m9t05u_02_evBoxOk 4 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_343 :
    m9t05u_02_evBoxOk 4 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_344 :
    m9t05u_02_evBoxOk 4 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_345 :
    m9t05u_02_evBoxOk 4 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_346 :
    m9t05u_02_evBoxOk 4 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_347 :
    m9t05u_02_evBoxOk 4 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_348 :
    m9t05u_02_evBoxOk 4 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_349 :
    m9t05u_02_evBoxOk 4 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_350 :
    m9t05u_02_evBoxOk 4 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_351 :
    m9t05u_02_evBoxOk 4 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_352 :
    m9t05u_02_evBoxOk 4 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_353 :
    m9t05u_02_evBoxOk 4 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_354 :
    m9t05u_02_evBoxOk 4 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_355 :
    m9t05u_02_evBoxOk 4 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_356 :
    m9t05u_02_evBoxOk 4 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_357 :
    m9t05u_02_evBoxOk 4 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_358 :
    m9t05u_02_evBoxOk 4 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_359 :
    m9t05u_02_evBoxOk 4 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_360 :
    m9t05u_02_evBoxOk 4 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_361 :
    m9t05u_02_evBoxOk 4 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_362 :
    m9t05u_02_evBoxOk 4 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_363 :
    m9t05u_02_evBoxOk 4 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_364 :
    m9t05u_02_evBoxOk 4 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_365 :
    m9t05u_02_evBoxOk 4 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_366 :
    m9t05u_02_evBoxOk 4 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_367 :
    m9t05u_02_evBoxOk 4 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_368 :
    m9t05u_02_evBoxOk 4 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_369 :
    m9t05u_02_evBoxOk 4 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_370 :
    m9t05u_02_evBoxOk 4 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_371 :
    m9t05u_02_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_372 :
    m9t05u_02_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_373 :
    m9t05u_02_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_374 :
    m9t05u_02_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_375 :
    m9t05u_02_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_376 :
    m9t05u_02_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_377 :
    m9t05u_02_evBoxOk 4 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_378 :
    m9t05u_02_evBoxOk 4 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_379 :
    m9t05u_02_evBoxOk 4 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_380 :
    m9t05u_02_evBoxOk 4 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_381 :
    m9t05u_02_evBoxOk 4 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_382 :
    m9t05u_02_evBoxOk 4 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_383 :
    m9t05u_02_evBoxOk 4 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_384 :
    m9t05u_02_evBoxOk 4 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_385 :
    m9t05u_02_evBoxOk 4 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_386 :
    m9t05u_02_evBoxOk 4 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_387 :
    m9t05u_02_evBoxOk 4 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_388 :
    m9t05u_02_evBoxOk 4 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_389 :
    m9t05u_02_evBoxOk 4 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_390 :
    m9t05u_02_evBoxOk 4 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_391 :
    m9t05u_02_evBoxOk 4 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_392 :
    m9t05u_02_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_393 :
    m9t05u_02_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_394 :
    m9t05u_02_evBoxOk 4 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_395 :
    m9t05u_02_evBoxOk 4 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_396 :
    m9t05u_02_evBoxOk 4 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_397 :
    m9t05u_02_evBoxOk 4 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_398 :
    m9t05u_02_evBoxOk 4 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_399 :
    m9t05u_02_evBoxOk 4 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_400 :
    m9t05u_02_evBoxOk 4 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_401 :
    m9t05u_02_evBoxOk 4 ⟨356, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_402 :
    m9t05u_02_evBoxOk 4 ⟨357, 358, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_403 :
    m9t05u_02_evBoxOk 4 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_404 :
    m9t05u_02_evBoxOk 4 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_405 :
    m9t05u_02_evBoxOk 4 ⟨360, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_406 :
    m9t05u_02_evBoxOk 4 ⟨361, 362, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_407 :
    m9t05u_02_evBoxOk 4 ⟨181, 182, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_408 :
    m9t05u_02_evBoxOk 4 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_409 :
    m9t05u_02_evBoxOk 4 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_410 :
    m9t05u_02_evBoxOk 4 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_411 :
    m9t05u_02_evBoxOk 4 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_412 :
    m9t05u_02_evBoxOk 4 ⟨186, 187, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_413 :
    m9t05u_02_evBoxOk 4 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_414 :
    m9t05u_02_evBoxOk 4 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_415 :
    m9t05u_02_evBoxOk 4 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_416 :
    m9t05u_02_evBoxOk 4 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_417 :
    m9t05u_02_evBoxOk 4 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_418 :
    m9t05u_02_evBoxOk 4 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_419 :
    m9t05u_02_evBoxOk 4 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_420 :
    m9t05u_02_evBoxOk 4 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_421 :
    m9t05u_02_evBoxOk 4 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_422 :
    m9t05u_02_evBoxOk 4 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_423 :
    m9t05u_02_evBoxOk 4 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_424 :
    m9t05u_02_evBoxOk 4 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_425 :
    m9t05u_02_evBoxOk 4 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_426 :
    m9t05u_02_evBoxOk 4 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_427 :
    m9t05u_02_evBoxOk 4 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_428 :
    m9t05u_02_evBoxOk 4 ⟨101, 102, 8, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_429 :
    m9t05u_02_evBoxOk 4 ⟨102, 103, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_430 :
    m9t05u_02_evBoxOk 4 ⟨103, 104, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_431 :
    m9t05u_02_evBoxOk 4 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_432 :
    m9t05u_02_evBoxOk 4 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_433 :
    m9t05u_02_evBoxOk 4 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_434 :
    m9t05u_02_evBoxOk 4 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_435 :
    m9t05u_02_evBoxOk 4 ⟨108, 109, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_436 :
    m9t05u_02_evBoxOk 4 ⟨109, 110, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_437 :
    m9t05u_02_evBoxOk 4 ⟨110, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_438 :
    m9t05u_02_evBoxOk 4 ⟨111, 112, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_439 :
    m9t05u_02_evBoxOk 4 ⟨112, 113, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_440 :
    m9t05u_02_evBoxOk 4 ⟨113, 114, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_441 :
    m9t05u_02_evBoxOk 4 ⟨114, 115, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_442 :
    m9t05u_02_evBoxOk 4 ⟨115, 116, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_443 :
    m9t05u_02_evBoxOk 4 ⟨116, 117, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_444 :
    m9t05u_02_evBoxOk 4 ⟨117, 118, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_445 :
    m9t05u_02_evBoxOk 4 ⟨118, 119, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_446 :
    m9t05u_02_evBoxOk 4 ⟨119, 121, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_447 :
    m9t05u_02_evBoxOk 4 ⟨121, 123, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_448 :
    m9t05u_02_evBoxOk 4 ⟨123, 125, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_449 :
    m9t05u_02_evBoxOk 4 ⟨125, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_450 :
    m9t05u_02_evBoxOk 4 ⟨127, 129, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_451 :
    m9t05u_02_evBoxOk 4 ⟨129, 131, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_452 :
    m9t05u_02_evBoxOk 4 ⟨131, 133, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_453 :
    m9t05u_02_evBoxOk 4 ⟨133, 135, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_454 :
    m9t05u_02_evBoxOk 4 ⟨135, 137, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_455 :
    m9t05u_02_evBoxOk 4 ⟨137, 139, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_456 :
    m9t05u_02_evBoxOk 4 ⟨139, 141, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_457 :
    m9t05u_02_evBoxOk 4 ⟨141, 143, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_458 :
    m9t05u_02_evBoxOk 4 ⟨143, 145, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_459 :
    m9t05u_02_evBoxOk 4 ⟨145, 147, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_460 :
    m9t05u_02_evBoxOk 4 ⟨147, 149, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_461 :
    m9t05u_02_evBoxOk 4 ⟨149, 153, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_462 :
    m9t05u_02_evBoxOk 4 ⟨153, 157, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_463 :
    m9t05u_02_evBoxOk 4 ⟨157, 161, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_464 :
    m9t05u_02_evBoxOk 4 ⟨161, 165, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_465 :
    m9t05u_02_evBoxOk 4 ⟨165, 169, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_466 :
    m9t05u_02_evBoxOk 4 ⟨169, 173, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_467 :
    m9t05u_02_evBoxOk 4 ⟨173, 177, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_468 :
    m9t05u_02_evBoxOk 4 ⟨177, 181, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_469 :
    m9t05u_02_evBoxOk 4 ⟨181, 185, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_470 :
    m9t05u_02_evBoxOk 4 ⟨185, 189, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_471 :
    m9t05u_02_evBoxOk 4 ⟨189, 193, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_472 :
    m9t05u_02_evBoxOk 4 ⟨193, 197, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_473 :
    m9t05u_02_evBoxOk 4 ⟨197, 201, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_474 :
    m9t05u_02_evBoxOk 4 ⟨201, 205, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_475 :
    m9t05u_02_evBoxOk 4 ⟨205, 213, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_476 :
    m9t05u_02_evBoxOk 4 ⟨213, 221, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_477 :
    m9t05u_02_evBoxOk 4 ⟨221, 229, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_478 :
    m9t05u_02_evBoxOk 4 ⟨229, 237, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_479 :
    m9t05u_02_evBoxOk 4 ⟨237, 245, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_480 :
    m9t05u_02_evBoxOk 4 ⟨245, 253, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_481 :
    m9t05u_02_evBoxOk 4 ⟨253, 261, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_482 :
    m9t05u_02_evBoxOk 4 ⟨261, 269, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_483 :
    m9t05u_02_evBoxOk 4 ⟨269, 277, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_484 :
    m9t05u_02_evBoxOk 4 ⟨277, 285, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_485 :
    m9t05u_02_evBoxOk 4 ⟨285, 293, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_486 :
    m9t05u_02_evBoxOk 4 ⟨293, 301, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_487 :
    m9t05u_02_evBoxOk 4 ⟨301, 309, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_488 :
    m9t05u_02_evBoxOk 4 ⟨309, 317, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_489 :
    m9t05u_02_evBoxOk 4 ⟨317, 325, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_490 :
    m9t05u_02_evBoxOk 4 ⟨325, 333, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_491 :
    m9t05u_02_evBoxOk 4 ⟨333, 341, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_492 :
    m9t05u_02_evBoxOk 4 ⟨341, 357, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_493 :
    m9t05u_02_evBoxOk 4 ⟨714, 741, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_494 :
    m9t05u_02_evBoxOk 4 ⟨741, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1420 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      5 1 (m9t05u_02_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_59 <|
  hr
private theorem m9t05u_02_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1577 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1420 256 (m9t05u_02_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_119 <|
  hr
private theorem m9t05u_02_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1753 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1577 256 (m9t05u_02_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_179 <|
  hr
private theorem m9t05u_02_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1939 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1753 256 (m9t05u_02_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_239 <|
  hr
private theorem m9t05u_02_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      519 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      1939 256 (m9t05u_02_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_299 <|
  hr
private theorem m9t05u_02_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      315 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      519 64 (m9t05u_02_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_359 <|
  hr
private theorem m9t05u_02_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      194 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      315 32 (m9t05u_02_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_419 <|
  hr
private theorem m9t05u_02_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      245 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      194 16 (m9t05u_02_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_479 <|
  hr
private theorem m9t05u_02_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      245 8 m9t05u_02_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev4_494 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05u_02_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      4 48 1
      5 1 m9t05u_02_ev4_boxes = true :=
  m9t05u_02_ev4_ok_s0 <|
  m9t05u_02_ev4_ok_s1 <|
  m9t05u_02_ev4_ok_s2 <|
  m9t05u_02_ev4_ok_s3 <|
  m9t05u_02_ev4_ok_s4 <|
  m9t05u_02_ev4_ok_s5 <|
  m9t05u_02_ev4_ok_s6 <|
  m9t05u_02_ev4_ok_s7 <|
  m9t05u_02_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
