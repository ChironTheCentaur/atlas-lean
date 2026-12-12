/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03aCore

/-!
# Mixed Even Chunk 2 for `[0.516,0.5165]x[1.397,1.3975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t07p_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03a_ev4_0 :
    m9t07p_03a_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_1 :
    m9t07p_03a_evBoxOk 4 ⟨1281, 1283, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_2 :
    m9t07p_03a_evBoxOk 4 ⟨1283, 1285, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_3 :
    m9t07p_03a_evBoxOk 4 ⟨1285, 1287, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_4 :
    m9t07p_03a_evBoxOk 4 ⟨1287, 1289, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_5 :
    m9t07p_03a_evBoxOk 4 ⟨1289, 1291, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_6 :
    m9t07p_03a_evBoxOk 4 ⟨1291, 1293, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_7 :
    m9t07p_03a_evBoxOk 4 ⟨1293, 1295, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_8 :
    m9t07p_03a_evBoxOk 4 ⟨1295, 1297, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_9 :
    m9t07p_03a_evBoxOk 4 ⟨1297, 1299, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_10 :
    m9t07p_03a_evBoxOk 4 ⟨1299, 1301, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_11 :
    m9t07p_03a_evBoxOk 4 ⟨1301, 1303, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_12 :
    m9t07p_03a_evBoxOk 4 ⟨1303, 1305, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_13 :
    m9t07p_03a_evBoxOk 4 ⟨1305, 1307, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_14 :
    m9t07p_03a_evBoxOk 4 ⟨1307, 1309, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_15 :
    m9t07p_03a_evBoxOk 4 ⟨1309, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_16 :
    m9t07p_03a_evBoxOk 4 ⟨1311, 1313, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_17 :
    m9t07p_03a_evBoxOk 4 ⟨1313, 1315, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_18 :
    m9t07p_03a_evBoxOk 4 ⟨1315, 1317, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_19 :
    m9t07p_03a_evBoxOk 4 ⟨1317, 1319, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_20 :
    m9t07p_03a_evBoxOk 4 ⟨1319, 1321, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_21 :
    m9t07p_03a_evBoxOk 4 ⟨1321, 1323, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_22 :
    m9t07p_03a_evBoxOk 4 ⟨1323, 1325, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_23 :
    m9t07p_03a_evBoxOk 4 ⟨1325, 1327, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_24 :
    m9t07p_03a_evBoxOk 4 ⟨1327, 1329, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_25 :
    m9t07p_03a_evBoxOk 4 ⟨1329, 1331, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_26 :
    m9t07p_03a_evBoxOk 4 ⟨1331, 1333, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_27 :
    m9t07p_03a_evBoxOk 4 ⟨1333, 1335, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_28 :
    m9t07p_03a_evBoxOk 4 ⟨1335, 1337, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_29 :
    m9t07p_03a_evBoxOk 4 ⟨1337, 1339, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_30 :
    m9t07p_03a_evBoxOk 4 ⟨1339, 1340, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_31 :
    m9t07p_03a_evBoxOk 4 ⟨1340, 1341, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_32 :
    m9t07p_03a_evBoxOk 4 ⟨1341, 1342, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_33 :
    m9t07p_03a_evBoxOk 4 ⟨1342, 1343, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_34 :
    m9t07p_03a_evBoxOk 4 ⟨1343, 1344, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_35 :
    m9t07p_03a_evBoxOk 4 ⟨1344, 1345, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_36 :
    m9t07p_03a_evBoxOk 4 ⟨1345, 1346, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_37 :
    m9t07p_03a_evBoxOk 4 ⟨1346, 1347, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_38 :
    m9t07p_03a_evBoxOk 4 ⟨1347, 1348, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_39 :
    m9t07p_03a_evBoxOk 4 ⟨1348, 1349, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_40 :
    m9t07p_03a_evBoxOk 4 ⟨1349, 1350, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_41 :
    m9t07p_03a_evBoxOk 4 ⟨1350, 1351, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_42 :
    m9t07p_03a_evBoxOk 4 ⟨1351, 1352, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_43 :
    m9t07p_03a_evBoxOk 4 ⟨1352, 1353, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_44 :
    m9t07p_03a_evBoxOk 4 ⟨1353, 1354, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_45 :
    m9t07p_03a_evBoxOk 4 ⟨1354, 1355, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_46 :
    m9t07p_03a_evBoxOk 4 ⟨1355, 1356, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_47 :
    m9t07p_03a_evBoxOk 4 ⟨1356, 1357, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_48 :
    m9t07p_03a_evBoxOk 4 ⟨1357, 1359, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_49 :
    m9t07p_03a_evBoxOk 4 ⟨1359, 1361, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_50 :
    m9t07p_03a_evBoxOk 4 ⟨1361, 1363, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_51 :
    m9t07p_03a_evBoxOk 4 ⟨1363, 1365, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_52 :
    m9t07p_03a_evBoxOk 4 ⟨1365, 1367, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_53 :
    m9t07p_03a_evBoxOk 4 ⟨1367, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_54 :
    m9t07p_03a_evBoxOk 4 ⟨1369, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_55 :
    m9t07p_03a_evBoxOk 4 ⟨1371, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_56 :
    m9t07p_03a_evBoxOk 4 ⟨1373, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_57 :
    m9t07p_03a_evBoxOk 4 ⟨1375, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_58 :
    m9t07p_03a_evBoxOk 4 ⟨1377, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_59 :
    m9t07p_03a_evBoxOk 4 ⟨1379, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_60 :
    m9t07p_03a_evBoxOk 4 ⟨1381, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_61 :
    m9t07p_03a_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_62 :
    m9t07p_03a_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_63 :
    m9t07p_03a_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_64 :
    m9t07p_03a_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_65 :
    m9t07p_03a_evBoxOk 4 ⟨1391, 1395, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_66 :
    m9t07p_03a_evBoxOk 4 ⟨1395, 1399, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_67 :
    m9t07p_03a_evBoxOk 4 ⟨1399, 1403, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_68 :
    m9t07p_03a_evBoxOk 4 ⟨1403, 1407, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_69 :
    m9t07p_03a_evBoxOk 4 ⟨1407, 1411, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_70 :
    m9t07p_03a_evBoxOk 4 ⟨1411, 1415, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_71 :
    m9t07p_03a_evBoxOk 4 ⟨1415, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_72 :
    m9t07p_03a_evBoxOk 4 ⟨1419, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_73 :
    m9t07p_03a_evBoxOk 4 ⟨1423, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_74 :
    m9t07p_03a_evBoxOk 4 ⟨1427, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_75 :
    m9t07p_03a_evBoxOk 4 ⟨1431, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_76 :
    m9t07p_03a_evBoxOk 4 ⟨1435, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_77 :
    m9t07p_03a_evBoxOk 4 ⟨1439, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_78 :
    m9t07p_03a_evBoxOk 4 ⟨1443, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_79 :
    m9t07p_03a_evBoxOk 4 ⟨1447, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_80 :
    m9t07p_03a_evBoxOk 4 ⟨1451, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_81 :
    m9t07p_03a_evBoxOk 4 ⟨1455, 1459, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_82 :
    m9t07p_03a_evBoxOk 4 ⟨1459, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_83 :
    m9t07p_03a_evBoxOk 4 ⟨1463, 1467, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_84 :
    m9t07p_03a_evBoxOk 4 ⟨1467, 1471, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_85 :
    m9t07p_03a_evBoxOk 4 ⟨1471, 1475, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_86 :
    m9t07p_03a_evBoxOk 4 ⟨1475, 1479, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_87 :
    m9t07p_03a_evBoxOk 4 ⟨1479, 1483, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_88 :
    m9t07p_03a_evBoxOk 4 ⟨1483, 1487, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_89 :
    m9t07p_03a_evBoxOk 4 ⟨1487, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_90 :
    m9t07p_03a_evBoxOk 4 ⟨1491, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_91 :
    m9t07p_03a_evBoxOk 4 ⟨1495, 1499, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_92 :
    m9t07p_03a_evBoxOk 4 ⟨1499, 1503, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_93 :
    m9t07p_03a_evBoxOk 4 ⟨1503, 1507, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_94 :
    m9t07p_03a_evBoxOk 4 ⟨1507, 1511, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_95 :
    m9t07p_03a_evBoxOk 4 ⟨1511, 1515, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_96 :
    m9t07p_03a_evBoxOk 4 ⟨1515, 1519, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_97 :
    m9t07p_03a_evBoxOk 4 ⟨1519, 1523, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_98 :
    m9t07p_03a_evBoxOk 4 ⟨1523, 1527, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_99 :
    m9t07p_03a_evBoxOk 4 ⟨1527, 1531, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_100 :
    m9t07p_03a_evBoxOk 4 ⟨1531, 1535, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_101 :
    m9t07p_03a_evBoxOk 4 ⟨1535, 1539, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_102 :
    m9t07p_03a_evBoxOk 4 ⟨1539, 1543, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_103 :
    m9t07p_03a_evBoxOk 4 ⟨1543, 1547, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_104 :
    m9t07p_03a_evBoxOk 4 ⟨1547, 1551, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_105 :
    m9t07p_03a_evBoxOk 4 ⟨1551, 1555, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_106 :
    m9t07p_03a_evBoxOk 4 ⟨1555, 1559, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_107 :
    m9t07p_03a_evBoxOk 4 ⟨1559, 1563, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_108 :
    m9t07p_03a_evBoxOk 4 ⟨1563, 1567, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_109 :
    m9t07p_03a_evBoxOk 4 ⟨1567, 1571, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_110 :
    m9t07p_03a_evBoxOk 4 ⟨1571, 1575, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_111 :
    m9t07p_03a_evBoxOk 4 ⟨1575, 1579, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_112 :
    m9t07p_03a_evBoxOk 4 ⟨1579, 1583, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_113 :
    m9t07p_03a_evBoxOk 4 ⟨1583, 1587, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_114 :
    m9t07p_03a_evBoxOk 4 ⟨1587, 1591, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_115 :
    m9t07p_03a_evBoxOk 4 ⟨1591, 1595, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_116 :
    m9t07p_03a_evBoxOk 4 ⟨1595, 1599, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_117 :
    m9t07p_03a_evBoxOk 4 ⟨1599, 1603, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_118 :
    m9t07p_03a_evBoxOk 4 ⟨1603, 1607, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_119 :
    m9t07p_03a_evBoxOk 4 ⟨1607, 1611, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_120 :
    m9t07p_03a_evBoxOk 4 ⟨1611, 1615, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_121 :
    m9t07p_03a_evBoxOk 4 ⟨1615, 1619, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_122 :
    m9t07p_03a_evBoxOk 4 ⟨1619, 1623, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_123 :
    m9t07p_03a_evBoxOk 4 ⟨1623, 1627, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_124 :
    m9t07p_03a_evBoxOk 4 ⟨1627, 1631, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_125 :
    m9t07p_03a_evBoxOk 4 ⟨1631, 1635, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_126 :
    m9t07p_03a_evBoxOk 4 ⟨1635, 1639, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_127 :
    m9t07p_03a_evBoxOk 4 ⟨1639, 1643, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_128 :
    m9t07p_03a_evBoxOk 4 ⟨1643, 1647, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_129 :
    m9t07p_03a_evBoxOk 4 ⟨1647, 1651, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_130 :
    m9t07p_03a_evBoxOk 4 ⟨1651, 1655, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_131 :
    m9t07p_03a_evBoxOk 4 ⟨1655, 1659, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_132 :
    m9t07p_03a_evBoxOk 4 ⟨1659, 1663, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_133 :
    m9t07p_03a_evBoxOk 4 ⟨1663, 1667, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_134 :
    m9t07p_03a_evBoxOk 4 ⟨1667, 1671, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_135 :
    m9t07p_03a_evBoxOk 4 ⟨1671, 1675, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_136 :
    m9t07p_03a_evBoxOk 4 ⟨1675, 1679, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_137 :
    m9t07p_03a_evBoxOk 4 ⟨1679, 1683, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_138 :
    m9t07p_03a_evBoxOk 4 ⟨1683, 1687, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_139 :
    m9t07p_03a_evBoxOk 4 ⟨1687, 1691, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_140 :
    m9t07p_03a_evBoxOk 4 ⟨1691, 1695, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_141 :
    m9t07p_03a_evBoxOk 4 ⟨1695, 1699, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_142 :
    m9t07p_03a_evBoxOk 4 ⟨1699, 1703, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_143 :
    m9t07p_03a_evBoxOk 4 ⟨1703, 1707, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_144 :
    m9t07p_03a_evBoxOk 4 ⟨1707, 1711, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_145 :
    m9t07p_03a_evBoxOk 4 ⟨1711, 1715, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_146 :
    m9t07p_03a_evBoxOk 4 ⟨1715, 1719, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_147 :
    m9t07p_03a_evBoxOk 4 ⟨1719, 1723, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_148 :
    m9t07p_03a_evBoxOk 4 ⟨1723, 1727, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_149 :
    m9t07p_03a_evBoxOk 4 ⟨1727, 1731, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_150 :
    m9t07p_03a_evBoxOk 4 ⟨1731, 1735, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_151 :
    m9t07p_03a_evBoxOk 4 ⟨1735, 1739, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_152 :
    m9t07p_03a_evBoxOk 4 ⟨1739, 1743, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_153 :
    m9t07p_03a_evBoxOk 4 ⟨1743, 1747, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_154 :
    m9t07p_03a_evBoxOk 4 ⟨1747, 1751, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_155 :
    m9t07p_03a_evBoxOk 4 ⟨1751, 1755, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_156 :
    m9t07p_03a_evBoxOk 4 ⟨1755, 1759, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_157 :
    m9t07p_03a_evBoxOk 4 ⟨1759, 1763, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_158 :
    m9t07p_03a_evBoxOk 4 ⟨1763, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_159 :
    m9t07p_03a_evBoxOk 4 ⟨1767, 1771, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_160 :
    m9t07p_03a_evBoxOk 4 ⟨1771, 1775, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_161 :
    m9t07p_03a_evBoxOk 4 ⟨1775, 1779, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_162 :
    m9t07p_03a_evBoxOk 4 ⟨1779, 1783, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_163 :
    m9t07p_03a_evBoxOk 4 ⟨1783, 1787, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_164 :
    m9t07p_03a_evBoxOk 4 ⟨1787, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_165 :
    m9t07p_03a_evBoxOk 4 ⟨1791, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_166 :
    m9t07p_03a_evBoxOk 4 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_167 :
    m9t07p_03a_evBoxOk 4 ⟨1799, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_168 :
    m9t07p_03a_evBoxOk 4 ⟨1803, 1807, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_169 :
    m9t07p_03a_evBoxOk 4 ⟨1807, 1811, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_170 :
    m9t07p_03a_evBoxOk 4 ⟨1811, 1815, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_171 :
    m9t07p_03a_evBoxOk 4 ⟨1815, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_172 :
    m9t07p_03a_evBoxOk 4 ⟨1817, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_173 :
    m9t07p_03a_evBoxOk 4 ⟨1819, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_174 :
    m9t07p_03a_evBoxOk 4 ⟨1821, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_175 :
    m9t07p_03a_evBoxOk 4 ⟨1823, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_176 :
    m9t07p_03a_evBoxOk 4 ⟨1825, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_177 :
    m9t07p_03a_evBoxOk 4 ⟨1827, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_178 :
    m9t07p_03a_evBoxOk 4 ⟨1829, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_179 :
    m9t07p_03a_evBoxOk 4 ⟨1831, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_180 :
    m9t07p_03a_evBoxOk 4 ⟨1833, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_181 :
    m9t07p_03a_evBoxOk 4 ⟨1835, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_182 :
    m9t07p_03a_evBoxOk 4 ⟨1837, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_183 :
    m9t07p_03a_evBoxOk 4 ⟨1839, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_184 :
    m9t07p_03a_evBoxOk 4 ⟨1841, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_185 :
    m9t07p_03a_evBoxOk 4 ⟨1843, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_186 :
    m9t07p_03a_evBoxOk 4 ⟨1845, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_187 :
    m9t07p_03a_evBoxOk 4 ⟨1847, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_188 :
    m9t07p_03a_evBoxOk 4 ⟨1849, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_189 :
    m9t07p_03a_evBoxOk 4 ⟨1851, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_190 :
    m9t07p_03a_evBoxOk 4 ⟨1853, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_191 :
    m9t07p_03a_evBoxOk 4 ⟨1855, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_192 :
    m9t07p_03a_evBoxOk 4 ⟨1857, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_193 :
    m9t07p_03a_evBoxOk 4 ⟨1859, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_194 :
    m9t07p_03a_evBoxOk 4 ⟨1861, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_195 :
    m9t07p_03a_evBoxOk 4 ⟨1863, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_196 :
    m9t07p_03a_evBoxOk 4 ⟨1865, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_197 :
    m9t07p_03a_evBoxOk 4 ⟨1867, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_198 :
    m9t07p_03a_evBoxOk 4 ⟨1869, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_199 :
    m9t07p_03a_evBoxOk 4 ⟨1871, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_200 :
    m9t07p_03a_evBoxOk 4 ⟨1873, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_201 :
    m9t07p_03a_evBoxOk 4 ⟨1875, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_202 :
    m9t07p_03a_evBoxOk 4 ⟨1877, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_203 :
    m9t07p_03a_evBoxOk 4 ⟨1879, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_204 :
    m9t07p_03a_evBoxOk 4 ⟨1881, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_205 :
    m9t07p_03a_evBoxOk 4 ⟨1883, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_206 :
    m9t07p_03a_evBoxOk 4 ⟨1885, 1887, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_207 :
    m9t07p_03a_evBoxOk 4 ⟨1887, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_208 :
    m9t07p_03a_evBoxOk 4 ⟨1889, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_209 :
    m9t07p_03a_evBoxOk 4 ⟨1891, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_210 :
    m9t07p_03a_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_211 :
    m9t07p_03a_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_212 :
    m9t07p_03a_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_213 :
    m9t07p_03a_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_214 :
    m9t07p_03a_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_215 :
    m9t07p_03a_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_216 :
    m9t07p_03a_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_217 :
    m9t07p_03a_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_218 :
    m9t07p_03a_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_219 :
    m9t07p_03a_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_220 :
    m9t07p_03a_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_221 :
    m9t07p_03a_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_222 :
    m9t07p_03a_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_223 :
    m9t07p_03a_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_224 :
    m9t07p_03a_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_225 :
    m9t07p_03a_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_226 :
    m9t07p_03a_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_227 :
    m9t07p_03a_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_228 :
    m9t07p_03a_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_229 :
    m9t07p_03a_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_230 :
    m9t07p_03a_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_231 :
    m9t07p_03a_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_232 :
    m9t07p_03a_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_233 :
    m9t07p_03a_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_234 :
    m9t07p_03a_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_235 :
    m9t07p_03a_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_236 :
    m9t07p_03a_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_237 :
    m9t07p_03a_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_238 :
    m9t07p_03a_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_239 :
    m9t07p_03a_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_240 :
    m9t07p_03a_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_241 :
    m9t07p_03a_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_242 :
    m9t07p_03a_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_243 :
    m9t07p_03a_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_244 :
    m9t07p_03a_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_245 :
    m9t07p_03a_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_246 :
    m9t07p_03a_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_247 :
    m9t07p_03a_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_248 :
    m9t07p_03a_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_249 :
    m9t07p_03a_evBoxOk 4 ⟨1971, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_250 :
    m9t07p_03a_evBoxOk 4 ⟨1973, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_251 :
    m9t07p_03a_evBoxOk 4 ⟨1975, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_252 :
    m9t07p_03a_evBoxOk 4 ⟨1977, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_253 :
    m9t07p_03a_evBoxOk 4 ⟨1979, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_254 :
    m9t07p_03a_evBoxOk 4 ⟨1981, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_255 :
    m9t07p_03a_evBoxOk 4 ⟨1983, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_256 :
    m9t07p_03a_evBoxOk 4 ⟨1985, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_257 :
    m9t07p_03a_evBoxOk 4 ⟨1987, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_258 :
    m9t07p_03a_evBoxOk 4 ⟨1989, 1993, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_259 :
    m9t07p_03a_evBoxOk 4 ⟨1993, 1997, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_260 :
    m9t07p_03a_evBoxOk 4 ⟨1997, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_261 :
    m9t07p_03a_evBoxOk 4 ⟨2001, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_262 :
    m9t07p_03a_evBoxOk 4 ⟨2005, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_263 :
    m9t07p_03a_evBoxOk 4 ⟨2009, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_264 :
    m9t07p_03a_evBoxOk 4 ⟨2013, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_265 :
    m9t07p_03a_evBoxOk 4 ⟨2017, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_266 :
    m9t07p_03a_evBoxOk 4 ⟨2021, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_267 :
    m9t07p_03a_evBoxOk 4 ⟨2025, 2029, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_268 :
    m9t07p_03a_evBoxOk 4 ⟨2029, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_269 :
    m9t07p_03a_evBoxOk 4 ⟨2033, 2037, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_270 :
    m9t07p_03a_evBoxOk 4 ⟨2037, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_271 :
    m9t07p_03a_evBoxOk 4 ⟨2041, 2045, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_272 :
    m9t07p_03a_evBoxOk 4 ⟨2045, 2049, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_273 :
    m9t07p_03a_evBoxOk 4 ⟨2049, 2053, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_274 :
    m9t07p_03a_evBoxOk 4 ⟨2053, 2057, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_275 :
    m9t07p_03a_evBoxOk 4 ⟨2057, 2061, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_276 :
    m9t07p_03a_evBoxOk 4 ⟨2061, 2065, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_277 :
    m9t07p_03a_evBoxOk 4 ⟨2065, 2069, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_278 :
    m9t07p_03a_evBoxOk 4 ⟨2069, 2073, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_279 :
    m9t07p_03a_evBoxOk 4 ⟨2073, 2077, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_280 :
    m9t07p_03a_evBoxOk 4 ⟨2077, 2081, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_281 :
    m9t07p_03a_evBoxOk 4 ⟨2081, 2085, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_282 :
    m9t07p_03a_evBoxOk 4 ⟨2085, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_283 :
    m9t07p_03a_evBoxOk 4 ⟨2089, 2093, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_284 :
    m9t07p_03a_evBoxOk 4 ⟨2093, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_285 :
    m9t07p_03a_evBoxOk 4 ⟨2097, 2101, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_286 :
    m9t07p_03a_evBoxOk 4 ⟨2101, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_287 :
    m9t07p_03a_evBoxOk 4 ⟨2105, 2109, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_288 :
    m9t07p_03a_evBoxOk 4 ⟨2109, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_289 :
    m9t07p_03a_evBoxOk 4 ⟨2113, 2117, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_290 :
    m9t07p_03a_evBoxOk 4 ⟨2117, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_291 :
    m9t07p_03a_evBoxOk 4 ⟨2121, 2125, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_292 :
    m9t07p_03a_evBoxOk 4 ⟨2125, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_293 :
    m9t07p_03a_evBoxOk 4 ⟨2129, 2133, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_294 :
    m9t07p_03a_evBoxOk 4 ⟨2133, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_295 :
    m9t07p_03a_evBoxOk 4 ⟨2137, 2141, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_296 :
    m9t07p_03a_evBoxOk 4 ⟨2141, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_297 :
    m9t07p_03a_evBoxOk 4 ⟨2145, 2149, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_298 :
    m9t07p_03a_evBoxOk 4 ⟨2149, 2157, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_299 :
    m9t07p_03a_evBoxOk 4 ⟨2157, 2165, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_300 :
    m9t07p_03a_evBoxOk 4 ⟨2165, 2173, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_301 :
    m9t07p_03a_evBoxOk 4 ⟨2173, 2181, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_302 :
    m9t07p_03a_evBoxOk 4 ⟨2181, 2189, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_303 :
    m9t07p_03a_evBoxOk 4 ⟨2189, 2197, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_304 :
    m9t07p_03a_evBoxOk 4 ⟨2197, 2205, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_305 :
    m9t07p_03a_evBoxOk 4 ⟨2205, 2213, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_306 :
    m9t07p_03a_evBoxOk 4 ⟨2213, 2221, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_307 :
    m9t07p_03a_evBoxOk 4 ⟨2221, 2229, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_308 :
    m9t07p_03a_evBoxOk 4 ⟨2229, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_309 :
    m9t07p_03a_evBoxOk 4 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_310 :
    m9t07p_03a_evBoxOk 4 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_311 :
    m9t07p_03a_evBoxOk 4 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_312 :
    m9t07p_03a_evBoxOk 4 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_313 :
    m9t07p_03a_evBoxOk 4 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_314 :
    m9t07p_03a_evBoxOk 4 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_315 :
    m9t07p_03a_evBoxOk 4 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_316 :
    m9t07p_03a_evBoxOk 4 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_317 :
    m9t07p_03a_evBoxOk 4 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_318 :
    m9t07p_03a_evBoxOk 4 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_319 :
    m9t07p_03a_evBoxOk 4 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_320 :
    m9t07p_03a_evBoxOk 4 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_321 :
    m9t07p_03a_evBoxOk 4 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_322 :
    m9t07p_03a_evBoxOk 4 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_323 :
    m9t07p_03a_evBoxOk 4 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_324 :
    m9t07p_03a_evBoxOk 4 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_325 :
    m9t07p_03a_evBoxOk 4 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_326 :
    m9t07p_03a_evBoxOk 4 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_327 :
    m9t07p_03a_evBoxOk 4 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_328 :
    m9t07p_03a_evBoxOk 4 ⟨2389, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_329 :
    m9t07p_03a_evBoxOk 4 ⟨2397, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_330 :
    m9t07p_03a_evBoxOk 4 ⟨2405, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_331 :
    m9t07p_03a_evBoxOk 4 ⟨2413, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_332 :
    m9t07p_03a_evBoxOk 4 ⟨2421, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_333 :
    m9t07p_03a_evBoxOk 4 ⟨2429, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_334 :
    m9t07p_03a_evBoxOk 4 ⟨2437, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_335 :
    m9t07p_03a_evBoxOk 4 ⟨2445, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_336 :
    m9t07p_03a_evBoxOk 4 ⟨2453, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_337 :
    m9t07p_03a_evBoxOk 4 ⟨2461, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_338 :
    m9t07p_03a_evBoxOk 4 ⟨2469, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_339 :
    m9t07p_03a_evBoxOk 4 ⟨2477, 2485, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_340 :
    m9t07p_03a_evBoxOk 4 ⟨2485, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_341 :
    m9t07p_03a_evBoxOk 4 ⟨2493, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_342 :
    m9t07p_03a_evBoxOk 4 ⟨2501, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_343 :
    m9t07p_03a_evBoxOk 4 ⟨2509, 2517, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_344 :
    m9t07p_03a_evBoxOk 4 ⟨2517, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_345 :
    m9t07p_03a_evBoxOk 4 ⟨2525, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_346 :
    m9t07p_03a_evBoxOk 4 ⟨2533, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_347 :
    m9t07p_03a_evBoxOk 4 ⟨2541, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_348 :
    m9t07p_03a_evBoxOk 4 ⟨2549, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_349 :
    m9t07p_03a_evBoxOk 4 ⟨2557, 2565, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_350 :
    m9t07p_03a_evBoxOk 4 ⟨2565, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_351 :
    m9t07p_03a_evBoxOk 4 ⟨2573, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_352 :
    m9t07p_03a_evBoxOk 4 ⟨2581, 2589, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_353 :
    m9t07p_03a_evBoxOk 4 ⟨2589, 2597, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_354 :
    m9t07p_03a_evBoxOk 4 ⟨2597, 2605, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_355 :
    m9t07p_03a_evBoxOk 4 ⟨2605, 2613, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_356 :
    m9t07p_03a_evBoxOk 4 ⟨2613, 2621, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_357 :
    m9t07p_03a_evBoxOk 4 ⟨2621, 2629, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_358 :
    m9t07p_03a_evBoxOk 4 ⟨2629, 2645, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_359 :
    m9t07p_03a_evBoxOk 4 ⟨2645, 2661, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_360 :
    m9t07p_03a_evBoxOk 4 ⟨2661, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_361 :
    m9t07p_03a_evBoxOk 4 ⟨2677, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_362 :
    m9t07p_03a_evBoxOk 4 ⟨2693, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_363 :
    m9t07p_03a_evBoxOk 4 ⟨2709, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_364 :
    m9t07p_03a_evBoxOk 4 ⟨2725, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_365 :
    m9t07p_03a_evBoxOk 4 ⟨2741, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_366 :
    m9t07p_03a_evBoxOk 4 ⟨2757, 2773, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_367 :
    m9t07p_03a_evBoxOk 4 ⟨2773, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_368 :
    m9t07p_03a_evBoxOk 4 ⟨2789, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_369 :
    m9t07p_03a_evBoxOk 4 ⟨2805, 2821, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_370 :
    m9t07p_03a_evBoxOk 4 ⟨2821, 2837, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_371 :
    m9t07p_03a_evBoxOk 4 ⟨2837, 2853, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_372 :
    m9t07p_03a_evBoxOk 4 ⟨2853, 2869, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_373 :
    m9t07p_03a_evBoxOk 4 ⟨2869, 2885, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_374 :
    m9t07p_03a_evBoxOk 4 ⟨2885, 2901, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_375 :
    m9t07p_03a_evBoxOk 4 ⟨2901, 2917, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_376 :
    m9t07p_03a_evBoxOk 4 ⟨2917, 2933, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_377 :
    m9t07p_03a_evBoxOk 4 ⟨2933, 2949, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_378 :
    m9t07p_03a_evBoxOk 4 ⟨2949, 2965, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_379 :
    m9t07p_03a_evBoxOk 4 ⟨2965, 2981, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_380 :
    m9t07p_03a_evBoxOk 4 ⟨2981, 2997, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_381 :
    m9t07p_03a_evBoxOk 4 ⟨2997, 3013, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_382 :
    m9t07p_03a_evBoxOk 4 ⟨3013, 3029, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_383 :
    m9t07p_03a_evBoxOk 4 ⟨3029, 3045, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_384 :
    m9t07p_03a_evBoxOk 4 ⟨3045, 3061, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_385 :
    m9t07p_03a_evBoxOk 4 ⟨3061, 3077, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_386 :
    m9t07p_03a_evBoxOk 4 ⟨3077, 3093, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_387 :
    m9t07p_03a_evBoxOk 4 ⟨3093, 3109, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_388 :
    m9t07p_03a_evBoxOk 4 ⟨3109, 3125, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_389 :
    m9t07p_03a_evBoxOk 4 ⟨3125, 3141, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_390 :
    m9t07p_03a_evBoxOk 4 ⟨3141, 3173, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_391 :
    m9t07p_03a_evBoxOk 4 ⟨3173, 3205, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_392 :
    m9t07p_03a_evBoxOk 4 ⟨3205, 3237, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_393 :
    m9t07p_03a_evBoxOk 4 ⟨3237, 3269, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_394 :
    m9t07p_03a_evBoxOk 4 ⟨3269, 3301, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_395 :
    m9t07p_03a_evBoxOk 4 ⟨3301, 3333, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_396 :
    m9t07p_03a_evBoxOk 4 ⟨3333, 3365, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_397 :
    m9t07p_03a_evBoxOk 4 ⟨3365, 3397, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_398 :
    m9t07p_03a_evBoxOk 4 ⟨3397, 3429, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_399 :
    m9t07p_03a_evBoxOk 4 ⟨3429, 3461, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_400 :
    m9t07p_03a_evBoxOk 4 ⟨3461, 3493, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_401 :
    m9t07p_03a_evBoxOk 4 ⟨3493, 3525, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_402 :
    m9t07p_03a_evBoxOk 4 ⟨3525, 3557, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_403 :
    m9t07p_03a_evBoxOk 4 ⟨3557, 3589, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_404 :
    m9t07p_03a_evBoxOk 4 ⟨3589, 3621, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_405 :
    m9t07p_03a_evBoxOk 4 ⟨3621, 3653, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_406 :
    m9t07p_03a_evBoxOk 4 ⟨3653, 3685, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_407 :
    m9t07p_03a_evBoxOk 4 ⟨3685, 3749, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_408 :
    m9t07p_03a_evBoxOk 4 ⟨3749, 3813, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_409 :
    m9t07p_03a_evBoxOk 4 ⟨3813, 3877, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_410 :
    m9t07p_03a_evBoxOk 4 ⟨3877, 3941, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_411 :
    m9t07p_03a_evBoxOk 4 ⟨3941, 4005, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_412 :
    m9t07p_03a_evBoxOk 4 ⟨4005, 4069, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_413 :
    m9t07p_03a_evBoxOk 4 ⟨4069, 4133, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_414 :
    m9t07p_03a_evBoxOk 4 ⟨4133, 4197, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_415 :
    m9t07p_03a_evBoxOk 4 ⟨4197, 4261, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_416 :
    m9t07p_03a_evBoxOk 4 ⟨4261, 4325, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_417 :
    m9t07p_03a_evBoxOk 4 ⟨4325, 4389, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_418 :
    m9t07p_03a_evBoxOk 4 ⟨4389, 4453, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_419 :
    m9t07p_03a_evBoxOk 4 ⟨4453, 4517, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_420 :
    m9t07p_03a_evBoxOk 4 ⟨4517, 4581, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_421 :
    m9t07p_03a_evBoxOk 4 ⟨4581, 4709, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_422 :
    m9t07p_03a_evBoxOk 4 ⟨4709, 4837, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_423 :
    m9t07p_03a_evBoxOk 4 ⟨4837, 4965, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_424 :
    m9t07p_03a_evBoxOk 4 ⟨4965, 5093, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_425 :
    m9t07p_03a_evBoxOk 4 ⟨5093, 5221, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_426 :
    m9t07p_03a_evBoxOk 4 ⟨5221, 5349, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_427 :
    m9t07p_03a_evBoxOk 4 ⟨5349, 5477, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_428 :
    m9t07p_03a_evBoxOk 4 ⟨5477, 5605, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_429 :
    m9t07p_03a_evBoxOk 4 ⟨5605, 5733, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_430 :
    m9t07p_03a_evBoxOk 4 ⟨5733, 5861, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_431 :
    m9t07p_03a_evBoxOk 4 ⟨5861, 5989, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_432 :
    m9t07p_03a_evBoxOk 4 ⟨5989, 6245, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_433 :
    m9t07p_03a_evBoxOk 4 ⟨6245, 6501, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_434 :
    m9t07p_03a_evBoxOk 4 ⟨6501, 6757, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_435 :
    m9t07p_03a_evBoxOk 4 ⟨6757, 7013, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_436 :
    m9t07p_03a_evBoxOk 4 ⟨7013, 7269, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_437 :
    m9t07p_03a_evBoxOk 4 ⟨7269, 7525, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_438 :
    m9t07p_03a_evBoxOk 4 ⟨7525, 7781, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_439 :
    m9t07p_03a_evBoxOk 4 ⟨7781, 8037, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_440 :
    m9t07p_03a_evBoxOk 4 ⟨8037, 8293, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_441 :
    m9t07p_03a_evBoxOk 4 ⟨8293, 8549, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_442 :
    m9t07p_03a_evBoxOk 4 ⟨8549, 8805, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_443 :
    m9t07p_03a_evBoxOk 4 ⟨8805, 9061, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_444 :
    m9t07p_03a_evBoxOk 4 ⟨9061, 9317, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_445 :
    m9t07p_03a_evBoxOk 4 ⟨9317, 9573, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_446 :
    m9t07p_03a_evBoxOk 4 ⟨9573, 9829, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_447 :
    m9t07p_03a_evBoxOk 4 ⟨9829, 10341, 256, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_448 :
    m9t07p_03a_evBoxOk 4 ⟨10341, 10853, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_449 :
    m9t07p_03a_evBoxOk 4 ⟨10853, 11365, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_450 :
    m9t07p_03a_evBoxOk 4 ⟨22730, 23653, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_451 :
    m9t07p_03a_evBoxOk 4 ⟨23653, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1381 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      5 1 (m9t07p_03a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_59 <|
  hr
private theorem m9t07p_03a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1611 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1381 256 (m9t07p_03a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_119 <|
  hr
private theorem m9t07p_03a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1833 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1611 256 (m9t07p_03a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_179 <|
  hr
private theorem m9t07p_03a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1953 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1833 256 (m9t07p_03a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_239 <|
  hr
private theorem m9t07p_03a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      2165 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      1953 256 (m9t07p_03a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_299 <|
  hr
private theorem m9t07p_03a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      2661 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      2165 256 (m9t07p_03a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_359 <|
  hr
private theorem m9t07p_03a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      4517 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      2661 256 (m9t07p_03a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_419 <|
  hr
private theorem m9t07p_03a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      4517 256 m9t07p_03a_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03a_ev4_451 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07p_03a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03a_m11 m9t07p_03a_m12 m9t07p_03a_m22
      m9t07p_03a_m11Col m9t07p_03a_m12Col m9t07p_03a_m22Col
      m9t07p_03a_hsI m9t07p_03a_hσI m9t07p_03a_heI
      4 48 1
      5 1 m9t07p_03a_ev4_boxes = true :=
  m9t07p_03a_ev4_ok_s0 <|
  m9t07p_03a_ev4_ok_s1 <|
  m9t07p_03a_ev4_ok_s2 <|
  m9t07p_03a_ev4_ok_s3 <|
  m9t07p_03a_ev4_ok_s4 <|
  m9t07p_03a_ev4_ok_s5 <|
  m9t07p_03a_ev4_ok_s6 <|
  m9t07p_03a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
