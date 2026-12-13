/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbaCore

/-!
# Mixed Even Chunk 2 for `[0.518312,0.5184]x[1.39725,1.397375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r1_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbbba_ev4_0 :
    b6r1_03bbbba_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_1 :
    b6r1_03bbbba_evBoxOk 4 ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_2 :
    b6r1_03bbbba_evBoxOk 4 ⟨641, 642, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_3 :
    b6r1_03bbbba_evBoxOk 4 ⟨642, 643, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_4 :
    b6r1_03bbbba_evBoxOk 4 ⟨643, 644, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_5 :
    b6r1_03bbbba_evBoxOk 4 ⟨644, 645, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_6 :
    b6r1_03bbbba_evBoxOk 4 ⟨645, 646, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_7 :
    b6r1_03bbbba_evBoxOk 4 ⟨646, 647, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_8 :
    b6r1_03bbbba_evBoxOk 4 ⟨647, 648, 128, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_9 :
    b6r1_03bbbba_evBoxOk 4 ⟨1296, 1297, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_10 :
    b6r1_03bbbba_evBoxOk 4 ⟨1297, 1298, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_11 :
    b6r1_03bbbba_evBoxOk 4 ⟨1298, 1299, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_12 :
    b6r1_03bbbba_evBoxOk 4 ⟨1299, 1300, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_13 :
    b6r1_03bbbba_evBoxOk 4 ⟨1300, 1301, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_14 :
    b6r1_03bbbba_evBoxOk 4 ⟨1301, 1302, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_15 :
    b6r1_03bbbba_evBoxOk 4 ⟨1302, 1303, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_16 :
    b6r1_03bbbba_evBoxOk 4 ⟨1303, 1305, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_17 :
    b6r1_03bbbba_evBoxOk 4 ⟨1305, 1307, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_18 :
    b6r1_03bbbba_evBoxOk 4 ⟨1307, 1309, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_19 :
    b6r1_03bbbba_evBoxOk 4 ⟨1309, 1311, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_20 :
    b6r1_03bbbba_evBoxOk 4 ⟨1311, 1313, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_21 :
    b6r1_03bbbba_evBoxOk 4 ⟨1313, 1315, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_22 :
    b6r1_03bbbba_evBoxOk 4 ⟨1315, 1317, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_23 :
    b6r1_03bbbba_evBoxOk 4 ⟨1317, 1321, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_24 :
    b6r1_03bbbba_evBoxOk 4 ⟨1321, 1325, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_25 :
    b6r1_03bbbba_evBoxOk 4 ⟨1325, 1329, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_26 :
    b6r1_03bbbba_evBoxOk 4 ⟨1329, 1333, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_27 :
    b6r1_03bbbba_evBoxOk 4 ⟨1333, 1337, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_28 :
    b6r1_03bbbba_evBoxOk 4 ⟨1337, 1341, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_29 :
    b6r1_03bbbba_evBoxOk 4 ⟨1341, 1345, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_30 :
    b6r1_03bbbba_evBoxOk 4 ⟨1345, 1349, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_31 :
    b6r1_03bbbba_evBoxOk 4 ⟨1349, 1353, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_32 :
    b6r1_03bbbba_evBoxOk 4 ⟨1353, 1357, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_33 :
    b6r1_03bbbba_evBoxOk 4 ⟨1357, 1361, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_34 :
    b6r1_03bbbba_evBoxOk 4 ⟨1361, 1365, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_35 :
    b6r1_03bbbba_evBoxOk 4 ⟨1365, 1369, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_36 :
    b6r1_03bbbba_evBoxOk 4 ⟨1369, 1371, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_37 :
    b6r1_03bbbba_evBoxOk 4 ⟨1371, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_38 :
    b6r1_03bbbba_evBoxOk 4 ⟨1373, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_39 :
    b6r1_03bbbba_evBoxOk 4 ⟨1375, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_40 :
    b6r1_03bbbba_evBoxOk 4 ⟨1377, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_41 :
    b6r1_03bbbba_evBoxOk 4 ⟨1379, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_42 :
    b6r1_03bbbba_evBoxOk 4 ⟨1381, 1383, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_43 :
    b6r1_03bbbba_evBoxOk 4 ⟨1383, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_44 :
    b6r1_03bbbba_evBoxOk 4 ⟨1385, 1387, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_45 :
    b6r1_03bbbba_evBoxOk 4 ⟨1387, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_46 :
    b6r1_03bbbba_evBoxOk 4 ⟨1389, 1391, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_47 :
    b6r1_03bbbba_evBoxOk 4 ⟨1391, 1393, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_48 :
    b6r1_03bbbba_evBoxOk 4 ⟨1393, 1395, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_49 :
    b6r1_03bbbba_evBoxOk 4 ⟨1395, 1397, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_50 :
    b6r1_03bbbba_evBoxOk 4 ⟨1397, 1399, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_51 :
    b6r1_03bbbba_evBoxOk 4 ⟨1399, 1401, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_52 :
    b6r1_03bbbba_evBoxOk 4 ⟨1401, 1402, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_53 :
    b6r1_03bbbba_evBoxOk 4 ⟨1402, 1403, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_54 :
    b6r1_03bbbba_evBoxOk 4 ⟨1403, 1404, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_55 :
    b6r1_03bbbba_evBoxOk 4 ⟨1404, 1405, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_56 :
    b6r1_03bbbba_evBoxOk 4 ⟨1405, 1406, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_57 :
    b6r1_03bbbba_evBoxOk 4 ⟨1406, 1407, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_58 :
    b6r1_03bbbba_evBoxOk 4 ⟨1407, 1408, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_59 :
    b6r1_03bbbba_evBoxOk 4 ⟨1408, 1409, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_60 :
    b6r1_03bbbba_evBoxOk 4 ⟨1409, 1410, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_61 :
    b6r1_03bbbba_evBoxOk 4 ⟨1410, 1411, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_62 :
    b6r1_03bbbba_evBoxOk 4 ⟨1411, 1412, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_63 :
    b6r1_03bbbba_evBoxOk 4 ⟨1412, 1413, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_64 :
    b6r1_03bbbba_evBoxOk 4 ⟨1413, 1414, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_65 :
    b6r1_03bbbba_evBoxOk 4 ⟨1414, 1415, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_66 :
    b6r1_03bbbba_evBoxOk 4 ⟨1415, 1416, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_67 :
    b6r1_03bbbba_evBoxOk 4 ⟨1416, 1417, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_68 :
    b6r1_03bbbba_evBoxOk 4 ⟨1417, 1418, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_69 :
    b6r1_03bbbba_evBoxOk 4 ⟨1418, 1419, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_70 :
    b6r1_03bbbba_evBoxOk 4 ⟨1419, 1420, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_71 :
    b6r1_03bbbba_evBoxOk 4 ⟨1420, 1421, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_72 :
    b6r1_03bbbba_evBoxOk 4 ⟨1421, 1422, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_73 :
    b6r1_03bbbba_evBoxOk 4 ⟨1422, 1423, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_74 :
    b6r1_03bbbba_evBoxOk 4 ⟨1423, 1425, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_75 :
    b6r1_03bbbba_evBoxOk 4 ⟨1425, 1427, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_76 :
    b6r1_03bbbba_evBoxOk 4 ⟨1427, 1429, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_77 :
    b6r1_03bbbba_evBoxOk 4 ⟨1429, 1431, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_78 :
    b6r1_03bbbba_evBoxOk 4 ⟨1431, 1433, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_79 :
    b6r1_03bbbba_evBoxOk 4 ⟨1433, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_80 :
    b6r1_03bbbba_evBoxOk 4 ⟨1435, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_81 :
    b6r1_03bbbba_evBoxOk 4 ⟨1437, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_82 :
    b6r1_03bbbba_evBoxOk 4 ⟨1439, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_83 :
    b6r1_03bbbba_evBoxOk 4 ⟨1441, 1443, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_84 :
    b6r1_03bbbba_evBoxOk 4 ⟨1443, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_85 :
    b6r1_03bbbba_evBoxOk 4 ⟨1445, 1447, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_86 :
    b6r1_03bbbba_evBoxOk 4 ⟨1447, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_87 :
    b6r1_03bbbba_evBoxOk 4 ⟨1449, 1451, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_88 :
    b6r1_03bbbba_evBoxOk 4 ⟨1451, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_89 :
    b6r1_03bbbba_evBoxOk 4 ⟨1453, 1455, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_90 :
    b6r1_03bbbba_evBoxOk 4 ⟨1455, 1459, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_91 :
    b6r1_03bbbba_evBoxOk 4 ⟨1459, 1463, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_92 :
    b6r1_03bbbba_evBoxOk 4 ⟨1463, 1467, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_93 :
    b6r1_03bbbba_evBoxOk 4 ⟨1467, 1471, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_94 :
    b6r1_03bbbba_evBoxOk 4 ⟨1471, 1475, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_95 :
    b6r1_03bbbba_evBoxOk 4 ⟨1475, 1479, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_96 :
    b6r1_03bbbba_evBoxOk 4 ⟨1479, 1483, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_97 :
    b6r1_03bbbba_evBoxOk 4 ⟨1483, 1487, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_98 :
    b6r1_03bbbba_evBoxOk 4 ⟨1487, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_99 :
    b6r1_03bbbba_evBoxOk 4 ⟨1491, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_100 :
    b6r1_03bbbba_evBoxOk 4 ⟨1495, 1499, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_101 :
    b6r1_03bbbba_evBoxOk 4 ⟨1499, 1503, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_102 :
    b6r1_03bbbba_evBoxOk 4 ⟨1503, 1507, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_103 :
    b6r1_03bbbba_evBoxOk 4 ⟨1507, 1511, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_104 :
    b6r1_03bbbba_evBoxOk 4 ⟨1511, 1515, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_105 :
    b6r1_03bbbba_evBoxOk 4 ⟨1515, 1519, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_106 :
    b6r1_03bbbba_evBoxOk 4 ⟨1519, 1523, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_107 :
    b6r1_03bbbba_evBoxOk 4 ⟨1523, 1527, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_108 :
    b6r1_03bbbba_evBoxOk 4 ⟨1527, 1531, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_109 :
    b6r1_03bbbba_evBoxOk 4 ⟨1531, 1535, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_110 :
    b6r1_03bbbba_evBoxOk 4 ⟨1535, 1539, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_111 :
    b6r1_03bbbba_evBoxOk 4 ⟨1539, 1543, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_112 :
    b6r1_03bbbba_evBoxOk 4 ⟨1543, 1547, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_113 :
    b6r1_03bbbba_evBoxOk 4 ⟨1547, 1551, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_114 :
    b6r1_03bbbba_evBoxOk 4 ⟨1551, 1555, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_115 :
    b6r1_03bbbba_evBoxOk 4 ⟨1555, 1559, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_116 :
    b6r1_03bbbba_evBoxOk 4 ⟨1559, 1567, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_117 :
    b6r1_03bbbba_evBoxOk 4 ⟨1567, 1575, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_118 :
    b6r1_03bbbba_evBoxOk 4 ⟨1575, 1583, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_119 :
    b6r1_03bbbba_evBoxOk 4 ⟨1583, 1591, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_120 :
    b6r1_03bbbba_evBoxOk 4 ⟨1591, 1599, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_121 :
    b6r1_03bbbba_evBoxOk 4 ⟨1599, 1607, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_122 :
    b6r1_03bbbba_evBoxOk 4 ⟨1607, 1615, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_123 :
    b6r1_03bbbba_evBoxOk 4 ⟨1615, 1623, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_124 :
    b6r1_03bbbba_evBoxOk 4 ⟨1623, 1631, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_125 :
    b6r1_03bbbba_evBoxOk 4 ⟨1631, 1639, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_126 :
    b6r1_03bbbba_evBoxOk 4 ⟨1639, 1647, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_127 :
    b6r1_03bbbba_evBoxOk 4 ⟨1647, 1655, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_128 :
    b6r1_03bbbba_evBoxOk 4 ⟨1655, 1663, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_129 :
    b6r1_03bbbba_evBoxOk 4 ⟨1663, 1671, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_130 :
    b6r1_03bbbba_evBoxOk 4 ⟨1671, 1679, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_131 :
    b6r1_03bbbba_evBoxOk 4 ⟨1679, 1687, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_132 :
    b6r1_03bbbba_evBoxOk 4 ⟨1687, 1695, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_133 :
    b6r1_03bbbba_evBoxOk 4 ⟨1695, 1703, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_134 :
    b6r1_03bbbba_evBoxOk 4 ⟨1703, 1711, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_135 :
    b6r1_03bbbba_evBoxOk 4 ⟨1711, 1719, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_136 :
    b6r1_03bbbba_evBoxOk 4 ⟨1719, 1727, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_137 :
    b6r1_03bbbba_evBoxOk 4 ⟨1727, 1735, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_138 :
    b6r1_03bbbba_evBoxOk 4 ⟨1735, 1743, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_139 :
    b6r1_03bbbba_evBoxOk 4 ⟨1743, 1751, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_140 :
    b6r1_03bbbba_evBoxOk 4 ⟨1751, 1759, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_141 :
    b6r1_03bbbba_evBoxOk 4 ⟨1759, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_142 :
    b6r1_03bbbba_evBoxOk 4 ⟨1767, 1775, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_143 :
    b6r1_03bbbba_evBoxOk 4 ⟨1775, 1779, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_144 :
    b6r1_03bbbba_evBoxOk 4 ⟨1779, 1783, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_145 :
    b6r1_03bbbba_evBoxOk 4 ⟨1783, 1787, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_146 :
    b6r1_03bbbba_evBoxOk 4 ⟨1787, 1791, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_147 :
    b6r1_03bbbba_evBoxOk 4 ⟨1791, 1795, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_148 :
    b6r1_03bbbba_evBoxOk 4 ⟨1795, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_149 :
    b6r1_03bbbba_evBoxOk 4 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_150 :
    b6r1_03bbbba_evBoxOk 4 ⟨1803, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_151 :
    b6r1_03bbbba_evBoxOk 4 ⟨1807, 1811, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_152 :
    b6r1_03bbbba_evBoxOk 4 ⟨1811, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_153 :
    b6r1_03bbbba_evBoxOk 4 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_154 :
    b6r1_03bbbba_evBoxOk 4 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_155 :
    b6r1_03bbbba_evBoxOk 4 ⟨1823, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_156 :
    b6r1_03bbbba_evBoxOk 4 ⟨1827, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_157 :
    b6r1_03bbbba_evBoxOk 4 ⟨1831, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_158 :
    b6r1_03bbbba_evBoxOk 4 ⟨1835, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_159 :
    b6r1_03bbbba_evBoxOk 4 ⟨1839, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_160 :
    b6r1_03bbbba_evBoxOk 4 ⟨1843, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_161 :
    b6r1_03bbbba_evBoxOk 4 ⟨1847, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_162 :
    b6r1_03bbbba_evBoxOk 4 ⟨1851, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_163 :
    b6r1_03bbbba_evBoxOk 4 ⟨1855, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_164 :
    b6r1_03bbbba_evBoxOk 4 ⟨1859, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_165 :
    b6r1_03bbbba_evBoxOk 4 ⟨1863, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_166 :
    b6r1_03bbbba_evBoxOk 4 ⟨1867, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_167 :
    b6r1_03bbbba_evBoxOk 4 ⟨1871, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_168 :
    b6r1_03bbbba_evBoxOk 4 ⟨1875, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_169 :
    b6r1_03bbbba_evBoxOk 4 ⟨1879, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_170 :
    b6r1_03bbbba_evBoxOk 4 ⟨1883, 1887, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_171 :
    b6r1_03bbbba_evBoxOk 4 ⟨1887, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_172 :
    b6r1_03bbbba_evBoxOk 4 ⟨1889, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_173 :
    b6r1_03bbbba_evBoxOk 4 ⟨1891, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_174 :
    b6r1_03bbbba_evBoxOk 4 ⟨1893, 1895, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_175 :
    b6r1_03bbbba_evBoxOk 4 ⟨1895, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_176 :
    b6r1_03bbbba_evBoxOk 4 ⟨1897, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_177 :
    b6r1_03bbbba_evBoxOk 4 ⟨1899, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_178 :
    b6r1_03bbbba_evBoxOk 4 ⟨1901, 1903, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_179 :
    b6r1_03bbbba_evBoxOk 4 ⟨1903, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_180 :
    b6r1_03bbbba_evBoxOk 4 ⟨1905, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_181 :
    b6r1_03bbbba_evBoxOk 4 ⟨1907, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_182 :
    b6r1_03bbbba_evBoxOk 4 ⟨1909, 1911, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_183 :
    b6r1_03bbbba_evBoxOk 4 ⟨1911, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_184 :
    b6r1_03bbbba_evBoxOk 4 ⟨1913, 1915, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_185 :
    b6r1_03bbbba_evBoxOk 4 ⟨1915, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_186 :
    b6r1_03bbbba_evBoxOk 4 ⟨1917, 1919, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_187 :
    b6r1_03bbbba_evBoxOk 4 ⟨1919, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_188 :
    b6r1_03bbbba_evBoxOk 4 ⟨1921, 1923, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_189 :
    b6r1_03bbbba_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_190 :
    b6r1_03bbbba_evBoxOk 4 ⟨1925, 1927, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_191 :
    b6r1_03bbbba_evBoxOk 4 ⟨1927, 1929, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_192 :
    b6r1_03bbbba_evBoxOk 4 ⟨1929, 1931, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_193 :
    b6r1_03bbbba_evBoxOk 4 ⟨1931, 1933, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_194 :
    b6r1_03bbbba_evBoxOk 4 ⟨1933, 1935, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_195 :
    b6r1_03bbbba_evBoxOk 4 ⟨1935, 1937, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_196 :
    b6r1_03bbbba_evBoxOk 4 ⟨1937, 1939, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_197 :
    b6r1_03bbbba_evBoxOk 4 ⟨1939, 1941, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_198 :
    b6r1_03bbbba_evBoxOk 4 ⟨1941, 1943, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_199 :
    b6r1_03bbbba_evBoxOk 4 ⟨1943, 1945, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_200 :
    b6r1_03bbbba_evBoxOk 4 ⟨1945, 1947, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_201 :
    b6r1_03bbbba_evBoxOk 4 ⟨1947, 1949, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_202 :
    b6r1_03bbbba_evBoxOk 4 ⟨1949, 1951, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_203 :
    b6r1_03bbbba_evBoxOk 4 ⟨1951, 1953, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_204 :
    b6r1_03bbbba_evBoxOk 4 ⟨1953, 1955, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_205 :
    b6r1_03bbbba_evBoxOk 4 ⟨1955, 1957, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_206 :
    b6r1_03bbbba_evBoxOk 4 ⟨1957, 1959, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_207 :
    b6r1_03bbbba_evBoxOk 4 ⟨1959, 1961, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_208 :
    b6r1_03bbbba_evBoxOk 4 ⟨1961, 1963, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_209 :
    b6r1_03bbbba_evBoxOk 4 ⟨1963, 1965, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_210 :
    b6r1_03bbbba_evBoxOk 4 ⟨1965, 1967, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_211 :
    b6r1_03bbbba_evBoxOk 4 ⟨1967, 1969, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_212 :
    b6r1_03bbbba_evBoxOk 4 ⟨1969, 1971, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_213 :
    b6r1_03bbbba_evBoxOk 4 ⟨1971, 1973, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_214 :
    b6r1_03bbbba_evBoxOk 4 ⟨1973, 1975, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_215 :
    b6r1_03bbbba_evBoxOk 4 ⟨1975, 1977, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_216 :
    b6r1_03bbbba_evBoxOk 4 ⟨1977, 1979, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_217 :
    b6r1_03bbbba_evBoxOk 4 ⟨1979, 1981, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_218 :
    b6r1_03bbbba_evBoxOk 4 ⟨1981, 1983, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_219 :
    b6r1_03bbbba_evBoxOk 4 ⟨1983, 1984, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_220 :
    b6r1_03bbbba_evBoxOk 4 ⟨1984, 1985, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_221 :
    b6r1_03bbbba_evBoxOk 4 ⟨1985, 1986, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_222 :
    b6r1_03bbbba_evBoxOk 4 ⟨1986, 1987, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_223 :
    b6r1_03bbbba_evBoxOk 4 ⟨1987, 1988, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_224 :
    b6r1_03bbbba_evBoxOk 4 ⟨1988, 1989, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_225 :
    b6r1_03bbbba_evBoxOk 4 ⟨1989, 1990, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_226 :
    b6r1_03bbbba_evBoxOk 4 ⟨1990, 1991, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_227 :
    b6r1_03bbbba_evBoxOk 4 ⟨1991, 1992, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_228 :
    b6r1_03bbbba_evBoxOk 4 ⟨1992, 1993, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_229 :
    b6r1_03bbbba_evBoxOk 4 ⟨1993, 1994, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_230 :
    b6r1_03bbbba_evBoxOk 4 ⟨1994, 1995, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_231 :
    b6r1_03bbbba_evBoxOk 4 ⟨1995, 1996, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_232 :
    b6r1_03bbbba_evBoxOk 4 ⟨1996, 1997, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_233 :
    b6r1_03bbbba_evBoxOk 4 ⟨1997, 1998, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_234 :
    b6r1_03bbbba_evBoxOk 4 ⟨1998, 1999, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_235 :
    b6r1_03bbbba_evBoxOk 4 ⟨1999, 2000, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_236 :
    b6r1_03bbbba_evBoxOk 4 ⟨2000, 2001, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_237 :
    b6r1_03bbbba_evBoxOk 4 ⟨2001, 2002, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_238 :
    b6r1_03bbbba_evBoxOk 4 ⟨2002, 2003, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_239 :
    b6r1_03bbbba_evBoxOk 4 ⟨2003, 2004, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_240 :
    b6r1_03bbbba_evBoxOk 4 ⟨2004, 2005, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_241 :
    b6r1_03bbbba_evBoxOk 4 ⟨2005, 2006, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_242 :
    b6r1_03bbbba_evBoxOk 4 ⟨2006, 2007, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_243 :
    b6r1_03bbbba_evBoxOk 4 ⟨2007, 2008, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_244 :
    b6r1_03bbbba_evBoxOk 4 ⟨2008, 2009, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_245 :
    b6r1_03bbbba_evBoxOk 4 ⟨2009, 2010, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_246 :
    b6r1_03bbbba_evBoxOk 4 ⟨2010, 2011, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_247 :
    b6r1_03bbbba_evBoxOk 4 ⟨2011, 2012, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_248 :
    b6r1_03bbbba_evBoxOk 4 ⟨2012, 2013, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_249 :
    b6r1_03bbbba_evBoxOk 4 ⟨2013, 2014, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_250 :
    b6r1_03bbbba_evBoxOk 4 ⟨1007, 1008, 128, 21, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_251 :
    b6r1_03bbbba_evBoxOk 4 ⟨1008, 1009, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_252 :
    b6r1_03bbbba_evBoxOk 4 ⟨1009, 1010, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_253 :
    b6r1_03bbbba_evBoxOk 4 ⟨1010, 1011, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_254 :
    b6r1_03bbbba_evBoxOk 4 ⟨1011, 1012, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_255 :
    b6r1_03bbbba_evBoxOk 4 ⟨1012, 1013, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_256 :
    b6r1_03bbbba_evBoxOk 4 ⟨1013, 1014, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_257 :
    b6r1_03bbbba_evBoxOk 4 ⟨1014, 1015, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_258 :
    b6r1_03bbbba_evBoxOk 4 ⟨1015, 1016, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_259 :
    b6r1_03bbbba_evBoxOk 4 ⟨1016, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_260 :
    b6r1_03bbbba_evBoxOk 4 ⟨1017, 1018, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_261 :
    b6r1_03bbbba_evBoxOk 4 ⟨1018, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_262 :
    b6r1_03bbbba_evBoxOk 4 ⟨1019, 1020, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_263 :
    b6r1_03bbbba_evBoxOk 4 ⟨1020, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_264 :
    b6r1_03bbbba_evBoxOk 4 ⟨1021, 1022, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_265 :
    b6r1_03bbbba_evBoxOk 4 ⟨1022, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_266 :
    b6r1_03bbbba_evBoxOk 4 ⟨1023, 1024, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_267 :
    b6r1_03bbbba_evBoxOk 4 ⟨1024, 1025, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_268 :
    b6r1_03bbbba_evBoxOk 4 ⟨1025, 1026, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_269 :
    b6r1_03bbbba_evBoxOk 4 ⟨1026, 1027, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_270 :
    b6r1_03bbbba_evBoxOk 4 ⟨1027, 1028, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_271 :
    b6r1_03bbbba_evBoxOk 4 ⟨1028, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_272 :
    b6r1_03bbbba_evBoxOk 4 ⟨1029, 1030, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_273 :
    b6r1_03bbbba_evBoxOk 4 ⟨515, 516, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_274 :
    b6r1_03bbbba_evBoxOk 4 ⟨516, 517, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_275 :
    b6r1_03bbbba_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_276 :
    b6r1_03bbbba_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_277 :
    b6r1_03bbbba_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_278 :
    b6r1_03bbbba_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_279 :
    b6r1_03bbbba_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_280 :
    b6r1_03bbbba_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_281 :
    b6r1_03bbbba_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_282 :
    b6r1_03bbbba_evBoxOk 4 ⟨524, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_283 :
    b6r1_03bbbba_evBoxOk 4 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_284 :
    b6r1_03bbbba_evBoxOk 4 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_285 :
    b6r1_03bbbba_evBoxOk 4 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_286 :
    b6r1_03bbbba_evBoxOk 4 ⟨528, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_287 :
    b6r1_03bbbba_evBoxOk 4 ⟨529, 530, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_288 :
    b6r1_03bbbba_evBoxOk 4 ⟨530, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_289 :
    b6r1_03bbbba_evBoxOk 4 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_290 :
    b6r1_03bbbba_evBoxOk 4 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_291 :
    b6r1_03bbbba_evBoxOk 4 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_292 :
    b6r1_03bbbba_evBoxOk 4 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_293 :
    b6r1_03bbbba_evBoxOk 4 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_294 :
    b6r1_03bbbba_evBoxOk 4 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_295 :
    b6r1_03bbbba_evBoxOk 4 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_296 :
    b6r1_03bbbba_evBoxOk 4 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_297 :
    b6r1_03bbbba_evBoxOk 4 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_298 :
    b6r1_03bbbba_evBoxOk 4 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_299 :
    b6r1_03bbbba_evBoxOk 4 ⟨541, 543, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_300 :
    b6r1_03bbbba_evBoxOk 4 ⟨543, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_301 :
    b6r1_03bbbba_evBoxOk 4 ⟨545, 547, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_302 :
    b6r1_03bbbba_evBoxOk 4 ⟨547, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_303 :
    b6r1_03bbbba_evBoxOk 4 ⟨549, 551, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_304 :
    b6r1_03bbbba_evBoxOk 4 ⟨551, 553, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_305 :
    b6r1_03bbbba_evBoxOk 4 ⟨553, 555, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_306 :
    b6r1_03bbbba_evBoxOk 4 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_307 :
    b6r1_03bbbba_evBoxOk 4 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_308 :
    b6r1_03bbbba_evBoxOk 4 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_309 :
    b6r1_03bbbba_evBoxOk 4 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_310 :
    b6r1_03bbbba_evBoxOk 4 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_311 :
    b6r1_03bbbba_evBoxOk 4 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_312 :
    b6r1_03bbbba_evBoxOk 4 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_313 :
    b6r1_03bbbba_evBoxOk 4 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_314 :
    b6r1_03bbbba_evBoxOk 4 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_315 :
    b6r1_03bbbba_evBoxOk 4 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_316 :
    b6r1_03bbbba_evBoxOk 4 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_317 :
    b6r1_03bbbba_evBoxOk 4 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_318 :
    b6r1_03bbbba_evBoxOk 4 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_319 :
    b6r1_03bbbba_evBoxOk 4 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_320 :
    b6r1_03bbbba_evBoxOk 4 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_321 :
    b6r1_03bbbba_evBoxOk 4 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_322 :
    b6r1_03bbbba_evBoxOk 4 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_323 :
    b6r1_03bbbba_evBoxOk 4 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_324 :
    b6r1_03bbbba_evBoxOk 4 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_325 :
    b6r1_03bbbba_evBoxOk 4 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_326 :
    b6r1_03bbbba_evBoxOk 4 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_327 :
    b6r1_03bbbba_evBoxOk 4 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_328 :
    b6r1_03bbbba_evBoxOk 4 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_329 :
    b6r1_03bbbba_evBoxOk 4 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_330 :
    b6r1_03bbbba_evBoxOk 4 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_331 :
    b6r1_03bbbba_evBoxOk 4 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_332 :
    b6r1_03bbbba_evBoxOk 4 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_333 :
    b6r1_03bbbba_evBoxOk 4 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_334 :
    b6r1_03bbbba_evBoxOk 4 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_335 :
    b6r1_03bbbba_evBoxOk 4 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_336 :
    b6r1_03bbbba_evBoxOk 4 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_337 :
    b6r1_03bbbba_evBoxOk 4 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_338 :
    b6r1_03bbbba_evBoxOk 4 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_339 :
    b6r1_03bbbba_evBoxOk 4 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_340 :
    b6r1_03bbbba_evBoxOk 4 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_341 :
    b6r1_03bbbba_evBoxOk 4 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_342 :
    b6r1_03bbbba_evBoxOk 4 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_343 :
    b6r1_03bbbba_evBoxOk 4 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_344 :
    b6r1_03bbbba_evBoxOk 4 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_345 :
    b6r1_03bbbba_evBoxOk 4 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_346 :
    b6r1_03bbbba_evBoxOk 4 ⟨635, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_347 :
    b6r1_03bbbba_evBoxOk 4 ⟨637, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_348 :
    b6r1_03bbbba_evBoxOk 4 ⟨639, 641, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_349 :
    b6r1_03bbbba_evBoxOk 4 ⟨641, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_350 :
    b6r1_03bbbba_evBoxOk 4 ⟨643, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_351 :
    b6r1_03bbbba_evBoxOk 4 ⟨645, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_352 :
    b6r1_03bbbba_evBoxOk 4 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_353 :
    b6r1_03bbbba_evBoxOk 4 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_354 :
    b6r1_03bbbba_evBoxOk 4 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_355 :
    b6r1_03bbbba_evBoxOk 4 ⟨650, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_356 :
    b6r1_03bbbba_evBoxOk 4 ⟨651, 652, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_357 :
    b6r1_03bbbba_evBoxOk 4 ⟨652, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_358 :
    b6r1_03bbbba_evBoxOk 4 ⟨653, 654, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_359 :
    b6r1_03bbbba_evBoxOk 4 ⟨654, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_360 :
    b6r1_03bbbba_evBoxOk 4 ⟨655, 656, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_361 :
    b6r1_03bbbba_evBoxOk 4 ⟨656, 657, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_362 :
    b6r1_03bbbba_evBoxOk 4 ⟨657, 658, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_363 :
    b6r1_03bbbba_evBoxOk 4 ⟨658, 659, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_364 :
    b6r1_03bbbba_evBoxOk 4 ⟨659, 660, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_365 :
    b6r1_03bbbba_evBoxOk 4 ⟨660, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_366 :
    b6r1_03bbbba_evBoxOk 4 ⟨661, 662, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_367 :
    b6r1_03bbbba_evBoxOk 4 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_368 :
    b6r1_03bbbba_evBoxOk 4 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_369 :
    b6r1_03bbbba_evBoxOk 4 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_370 :
    b6r1_03bbbba_evBoxOk 4 ⟨665, 666, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_371 :
    b6r1_03bbbba_evBoxOk 4 ⟨666, 667, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_372 :
    b6r1_03bbbba_evBoxOk 4 ⟨667, 668, 64, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_373 :
    b6r1_03bbbba_evBoxOk 4 ⟨1336, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_374 :
    b6r1_03bbbba_evBoxOk 4 ⟨1337, 1338, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_375 :
    b6r1_03bbbba_evBoxOk 4 ⟨1338, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_376 :
    b6r1_03bbbba_evBoxOk 4 ⟨1339, 1340, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_377 :
    b6r1_03bbbba_evBoxOk 4 ⟨1340, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_378 :
    b6r1_03bbbba_evBoxOk 4 ⟨1341, 1342, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_379 :
    b6r1_03bbbba_evBoxOk 4 ⟨1342, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_380 :
    b6r1_03bbbba_evBoxOk 4 ⟨1343, 1344, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_381 :
    b6r1_03bbbba_evBoxOk 4 ⟨1344, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_382 :
    b6r1_03bbbba_evBoxOk 4 ⟨1345, 1346, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_383 :
    b6r1_03bbbba_evBoxOk 4 ⟨1346, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_384 :
    b6r1_03bbbba_evBoxOk 4 ⟨1347, 1348, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_385 :
    b6r1_03bbbba_evBoxOk 4 ⟨1348, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_386 :
    b6r1_03bbbba_evBoxOk 4 ⟨1349, 1350, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_387 :
    b6r1_03bbbba_evBoxOk 4 ⟨675, 676, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_388 :
    b6r1_03bbbba_evBoxOk 4 ⟨676, 677, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_389 :
    b6r1_03bbbba_evBoxOk 4 ⟨677, 678, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_390 :
    b6r1_03bbbba_evBoxOk 4 ⟨678, 679, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_391 :
    b6r1_03bbbba_evBoxOk 4 ⟨679, 680, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_392 :
    b6r1_03bbbba_evBoxOk 4 ⟨680, 681, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_393 :
    b6r1_03bbbba_evBoxOk 4 ⟨681, 682, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_394 :
    b6r1_03bbbba_evBoxOk 4 ⟨682, 683, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_395 :
    b6r1_03bbbba_evBoxOk 4 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_396 :
    b6r1_03bbbba_evBoxOk 4 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_397 :
    b6r1_03bbbba_evBoxOk 4 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_398 :
    b6r1_03bbbba_evBoxOk 4 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_399 :
    b6r1_03bbbba_evBoxOk 4 ⟨687, 688, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_400 :
    b6r1_03bbbba_evBoxOk 4 ⟨688, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_401 :
    b6r1_03bbbba_evBoxOk 4 ⟨689, 690, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_402 :
    b6r1_03bbbba_evBoxOk 4 ⟨345, 346, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_403 :
    b6r1_03bbbba_evBoxOk 4 ⟨346, 347, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_404 :
    b6r1_03bbbba_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_405 :
    b6r1_03bbbba_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_406 :
    b6r1_03bbbba_evBoxOk 4 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_407 :
    b6r1_03bbbba_evBoxOk 4 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_408 :
    b6r1_03bbbba_evBoxOk 4 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_409 :
    b6r1_03bbbba_evBoxOk 4 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_410 :
    b6r1_03bbbba_evBoxOk 4 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_411 :
    b6r1_03bbbba_evBoxOk 4 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_412 :
    b6r1_03bbbba_evBoxOk 4 ⟨355, 356, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_413 :
    b6r1_03bbbba_evBoxOk 4 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_414 :
    b6r1_03bbbba_evBoxOk 4 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_415 :
    b6r1_03bbbba_evBoxOk 4 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_416 :
    b6r1_03bbbba_evBoxOk 4 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_417 :
    b6r1_03bbbba_evBoxOk 4 ⟨180, 181, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_418 :
    b6r1_03bbbba_evBoxOk 4 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_419 :
    b6r1_03bbbba_evBoxOk 4 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_420 :
    b6r1_03bbbba_evBoxOk 4 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_421 :
    b6r1_03bbbba_evBoxOk 4 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_422 :
    b6r1_03bbbba_evBoxOk 4 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_423 :
    b6r1_03bbbba_evBoxOk 4 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_424 :
    b6r1_03bbbba_evBoxOk 4 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_425 :
    b6r1_03bbbba_evBoxOk 4 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_426 :
    b6r1_03bbbba_evBoxOk 4 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_427 :
    b6r1_03bbbba_evBoxOk 4 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_428 :
    b6r1_03bbbba_evBoxOk 4 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_429 :
    b6r1_03bbbba_evBoxOk 4 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_430 :
    b6r1_03bbbba_evBoxOk 4 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_431 :
    b6r1_03bbbba_evBoxOk 4 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_432 :
    b6r1_03bbbba_evBoxOk 4 ⟨195, 197, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_433 :
    b6r1_03bbbba_evBoxOk 4 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_434 :
    b6r1_03bbbba_evBoxOk 4 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_435 :
    b6r1_03bbbba_evBoxOk 4 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_436 :
    b6r1_03bbbba_evBoxOk 4 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_437 :
    b6r1_03bbbba_evBoxOk 4 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_438 :
    b6r1_03bbbba_evBoxOk 4 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_439 :
    b6r1_03bbbba_evBoxOk 4 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_440 :
    b6r1_03bbbba_evBoxOk 4 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_441 :
    b6r1_03bbbba_evBoxOk 4 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_442 :
    b6r1_03bbbba_evBoxOk 4 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_443 :
    b6r1_03bbbba_evBoxOk 4 ⟨217, 219, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_444 :
    b6r1_03bbbba_evBoxOk 4 ⟨219, 221, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_445 :
    b6r1_03bbbba_evBoxOk 4 ⟨221, 223, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_446 :
    b6r1_03bbbba_evBoxOk 4 ⟨223, 225, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_447 :
    b6r1_03bbbba_evBoxOk 4 ⟨225, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_448 :
    b6r1_03bbbba_evBoxOk 4 ⟨229, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_449 :
    b6r1_03bbbba_evBoxOk 4 ⟨233, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_450 :
    b6r1_03bbbba_evBoxOk 4 ⟨237, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_451 :
    b6r1_03bbbba_evBoxOk 4 ⟨241, 245, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_452 :
    b6r1_03bbbba_evBoxOk 4 ⟨245, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_453 :
    b6r1_03bbbba_evBoxOk 4 ⟨249, 253, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_454 :
    b6r1_03bbbba_evBoxOk 4 ⟨253, 257, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_455 :
    b6r1_03bbbba_evBoxOk 4 ⟨257, 261, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_456 :
    b6r1_03bbbba_evBoxOk 4 ⟨261, 265, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_457 :
    b6r1_03bbbba_evBoxOk 4 ⟨265, 269, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_458 :
    b6r1_03bbbba_evBoxOk 4 ⟨269, 273, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_459 :
    b6r1_03bbbba_evBoxOk 4 ⟨273, 277, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_460 :
    b6r1_03bbbba_evBoxOk 4 ⟨277, 281, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_461 :
    b6r1_03bbbba_evBoxOk 4 ⟨281, 285, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_462 :
    b6r1_03bbbba_evBoxOk 4 ⟨285, 293, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_463 :
    b6r1_03bbbba_evBoxOk 4 ⟨293, 301, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_464 :
    b6r1_03bbbba_evBoxOk 4 ⟨301, 309, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_465 :
    b6r1_03bbbba_evBoxOk 4 ⟨309, 317, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_466 :
    b6r1_03bbbba_evBoxOk 4 ⟨317, 325, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_467 :
    b6r1_03bbbba_evBoxOk 4 ⟨325, 333, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_468 :
    b6r1_03bbbba_evBoxOk 4 ⟨333, 341, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_469 :
    b6r1_03bbbba_evBoxOk 4 ⟨341, 349, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_470 :
    b6r1_03bbbba_evBoxOk 4 ⟨349, 357, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_471 :
    b6r1_03bbbba_evBoxOk 4 ⟨357, 365, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_472 :
    b6r1_03bbbba_evBoxOk 4 ⟨365, 373, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_473 :
    b6r1_03bbbba_evBoxOk 4 ⟨373, 381, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_474 :
    b6r1_03bbbba_evBoxOk 4 ⟨381, 389, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_475 :
    b6r1_03bbbba_evBoxOk 4 ⟨389, 397, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_476 :
    b6r1_03bbbba_evBoxOk 4 ⟨397, 405, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_477 :
    b6r1_03bbbba_evBoxOk 4 ⟨405, 413, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_478 :
    b6r1_03bbbba_evBoxOk 4 ⟨413, 429, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_479 :
    b6r1_03bbbba_evBoxOk 4 ⟨429, 445, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_480 :
    b6r1_03bbbba_evBoxOk 4 ⟨445, 461, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_481 :
    b6r1_03bbbba_evBoxOk 4 ⟨461, 477, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_482 :
    b6r1_03bbbba_evBoxOk 4 ⟨477, 493, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_483 :
    b6r1_03bbbba_evBoxOk 4 ⟨493, 509, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_484 :
    b6r1_03bbbba_evBoxOk 4 ⟨509, 525, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_485 :
    b6r1_03bbbba_evBoxOk 4 ⟨525, 541, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_486 :
    b6r1_03bbbba_evBoxOk 4 ⟨541, 557, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_487 :
    b6r1_03bbbba_evBoxOk 4 ⟨557, 573, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_488 :
    b6r1_03bbbba_evBoxOk 4 ⟨573, 589, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_489 :
    b6r1_03bbbba_evBoxOk 4 ⟨589, 605, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_490 :
    b6r1_03bbbba_evBoxOk 4 ⟨605, 621, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_491 :
    b6r1_03bbbba_evBoxOk 4 ⟨621, 637, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_492 :
    b6r1_03bbbba_evBoxOk 4 ⟨637, 653, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_493 :
    b6r1_03bbbba_evBoxOk 4 ⟨653, 669, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_494 :
    b6r1_03bbbba_evBoxOk 4 ⟨669, 685, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_495 :
    b6r1_03bbbba_evBoxOk 4 ⟨685, 717, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_496 :
    b6r1_03bbbba_evBoxOk 4 ⟨1434, 1485, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_497 :
    b6r1_03bbbba_evBoxOk 4 ⟨1485, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      1409 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      5 1 (b6r1_03bbbba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_59 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      1591 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      1409 256 (b6r1_03bbbba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_119 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      1905 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      1591 256 (b6r1_03bbbba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_179 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      2004 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      1905 256 (b6r1_03bbbba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_239 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      543 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      2004 256 (b6r1_03bbbba_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_299 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      655 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      543 64 (b6r1_03bbbba_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_359 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      183 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      655 64 (b6r1_03bbbba_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_419 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      445 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      183 16 (b6r1_03bbbba_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_479 <|
  hr
private theorem b6r1_03bbbba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      445 16 b6r1_03bbbba_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbba_ev4_497 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_03bbbba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbba_m11 b6r1_03bbbba_m12 b6r1_03bbbba_m22
      b6r1_03bbbba_m11Col b6r1_03bbbba_m12Col b6r1_03bbbba_m22Col
      b6r1_03bbbba_hsI b6r1_03bbbba_hσI b6r1_03bbbba_heI
      4 48 1
      5 1 b6r1_03bbbba_ev4_boxes = true :=
  b6r1_03bbbba_ev4_ok_s0 <|
  b6r1_03bbbba_ev4_ok_s1 <|
  b6r1_03bbbba_ev4_ok_s2 <|
  b6r1_03bbbba_ev4_ok_s3 <|
  b6r1_03bbbba_ev4_ok_s4 <|
  b6r1_03bbbba_ev4_ok_s5 <|
  b6r1_03bbbba_ev4_ok_s6 <|
  b6r1_03bbbba_ev4_ok_s7 <|
  b6r1_03bbbba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
