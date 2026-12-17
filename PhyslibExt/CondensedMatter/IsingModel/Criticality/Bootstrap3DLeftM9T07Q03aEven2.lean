/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03aCore

/-!
# Mixed Even Chunk 2 for `[0.516,0.5165]x[1.398,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t07q_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03a_ev4_0 :
    m9t07q_03a_evBoxOk 4 ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_1 :
    m9t07q_03a_evBoxOk 4 ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_2 :
    m9t07q_03a_evBoxOk 4 ⟨1282, 1283, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_3 :
    m9t07q_03a_evBoxOk 4 ⟨1283, 1284, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_4 :
    m9t07q_03a_evBoxOk 4 ⟨642, 643, 128, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_5 :
    m9t07q_03a_evBoxOk 4 ⟨643, 644, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_6 :
    m9t07q_03a_evBoxOk 4 ⟨644, 645, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_7 :
    m9t07q_03a_evBoxOk 4 ⟨645, 646, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_8 :
    m9t07q_03a_evBoxOk 4 ⟨646, 647, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_9 :
    m9t07q_03a_evBoxOk 4 ⟨647, 648, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_10 :
    m9t07q_03a_evBoxOk 4 ⟨648, 649, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_11 :
    m9t07q_03a_evBoxOk 4 ⟨649, 650, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_12 :
    m9t07q_03a_evBoxOk 4 ⟨650, 651, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_13 :
    m9t07q_03a_evBoxOk 4 ⟨651, 652, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_14 :
    m9t07q_03a_evBoxOk 4 ⟨652, 653, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_15 :
    m9t07q_03a_evBoxOk 4 ⟨653, 654, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_16 :
    m9t07q_03a_evBoxOk 4 ⟨654, 655, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_17 :
    m9t07q_03a_evBoxOk 4 ⟨655, 656, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_18 :
    m9t07q_03a_evBoxOk 4 ⟨656, 657, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_19 :
    m9t07q_03a_evBoxOk 4 ⟨657, 658, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_20 :
    m9t07q_03a_evBoxOk 4 ⟨658, 659, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_21 :
    m9t07q_03a_evBoxOk 4 ⟨659, 660, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_22 :
    m9t07q_03a_evBoxOk 4 ⟨660, 661, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_23 :
    m9t07q_03a_evBoxOk 4 ⟨661, 662, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_24 :
    m9t07q_03a_evBoxOk 4 ⟨662, 663, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_25 :
    m9t07q_03a_evBoxOk 4 ⟨663, 664, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_26 :
    m9t07q_03a_evBoxOk 4 ⟨664, 665, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_27 :
    m9t07q_03a_evBoxOk 4 ⟨1330, 1331, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_28 :
    m9t07q_03a_evBoxOk 4 ⟨1331, 1332, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_29 :
    m9t07q_03a_evBoxOk 4 ⟨1332, 1333, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_30 :
    m9t07q_03a_evBoxOk 4 ⟨1333, 1334, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_31 :
    m9t07q_03a_evBoxOk 4 ⟨1334, 1335, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_32 :
    m9t07q_03a_evBoxOk 4 ⟨1335, 1336, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_33 :
    m9t07q_03a_evBoxOk 4 ⟨1336, 1337, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_34 :
    m9t07q_03a_evBoxOk 4 ⟨1337, 1338, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_35 :
    m9t07q_03a_evBoxOk 4 ⟨1338, 1339, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_36 :
    m9t07q_03a_evBoxOk 4 ⟨1339, 1340, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_37 :
    m9t07q_03a_evBoxOk 4 ⟨1340, 1341, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_38 :
    m9t07q_03a_evBoxOk 4 ⟨1341, 1342, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_39 :
    m9t07q_03a_evBoxOk 4 ⟨1342, 1343, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_40 :
    m9t07q_03a_evBoxOk 4 ⟨1343, 1344, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_41 :
    m9t07q_03a_evBoxOk 4 ⟨1344, 1345, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_42 :
    m9t07q_03a_evBoxOk 4 ⟨1345, 1346, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_43 :
    m9t07q_03a_evBoxOk 4 ⟨1346, 1347, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_44 :
    m9t07q_03a_evBoxOk 4 ⟨1347, 1348, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_45 :
    m9t07q_03a_evBoxOk 4 ⟨1348, 1349, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_46 :
    m9t07q_03a_evBoxOk 4 ⟨1349, 1350, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_47 :
    m9t07q_03a_evBoxOk 4 ⟨1350, 1351, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_48 :
    m9t07q_03a_evBoxOk 4 ⟨1351, 1353, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_49 :
    m9t07q_03a_evBoxOk 4 ⟨1353, 1355, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_50 :
    m9t07q_03a_evBoxOk 4 ⟨1355, 1357, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_51 :
    m9t07q_03a_evBoxOk 4 ⟨1357, 1359, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_52 :
    m9t07q_03a_evBoxOk 4 ⟨1359, 1361, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_53 :
    m9t07q_03a_evBoxOk 4 ⟨1361, 1363, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_54 :
    m9t07q_03a_evBoxOk 4 ⟨1363, 1365, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_55 :
    m9t07q_03a_evBoxOk 4 ⟨1365, 1367, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_56 :
    m9t07q_03a_evBoxOk 4 ⟨1367, 1369, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_57 :
    m9t07q_03a_evBoxOk 4 ⟨1369, 1371, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_58 :
    m9t07q_03a_evBoxOk 4 ⟨1371, 1373, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_59 :
    m9t07q_03a_evBoxOk 4 ⟨1373, 1375, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_60 :
    m9t07q_03a_evBoxOk 4 ⟨1375, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_61 :
    m9t07q_03a_evBoxOk 4 ⟨1377, 1379, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_62 :
    m9t07q_03a_evBoxOk 4 ⟨1379, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_63 :
    m9t07q_03a_evBoxOk 4 ⟨1381, 1385, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_64 :
    m9t07q_03a_evBoxOk 4 ⟨1385, 1389, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_65 :
    m9t07q_03a_evBoxOk 4 ⟨1389, 1393, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_66 :
    m9t07q_03a_evBoxOk 4 ⟨1393, 1397, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_67 :
    m9t07q_03a_evBoxOk 4 ⟨1397, 1401, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_68 :
    m9t07q_03a_evBoxOk 4 ⟨1401, 1405, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_69 :
    m9t07q_03a_evBoxOk 4 ⟨1405, 1409, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_70 :
    m9t07q_03a_evBoxOk 4 ⟨1409, 1413, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_71 :
    m9t07q_03a_evBoxOk 4 ⟨1413, 1417, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_72 :
    m9t07q_03a_evBoxOk 4 ⟨1417, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_73 :
    m9t07q_03a_evBoxOk 4 ⟨1421, 1425, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_74 :
    m9t07q_03a_evBoxOk 4 ⟨1425, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_75 :
    m9t07q_03a_evBoxOk 4 ⟨1429, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_76 :
    m9t07q_03a_evBoxOk 4 ⟨1433, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_77 :
    m9t07q_03a_evBoxOk 4 ⟨1437, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_78 :
    m9t07q_03a_evBoxOk 4 ⟨1441, 1445, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_79 :
    m9t07q_03a_evBoxOk 4 ⟨1445, 1449, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_80 :
    m9t07q_03a_evBoxOk 4 ⟨1449, 1453, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_81 :
    m9t07q_03a_evBoxOk 4 ⟨1453, 1457, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_82 :
    m9t07q_03a_evBoxOk 4 ⟨1457, 1461, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_83 :
    m9t07q_03a_evBoxOk 4 ⟨1461, 1465, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_84 :
    m9t07q_03a_evBoxOk 4 ⟨1465, 1469, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_85 :
    m9t07q_03a_evBoxOk 4 ⟨1469, 1473, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_86 :
    m9t07q_03a_evBoxOk 4 ⟨1473, 1477, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_87 :
    m9t07q_03a_evBoxOk 4 ⟨1477, 1481, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_88 :
    m9t07q_03a_evBoxOk 4 ⟨1481, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_89 :
    m9t07q_03a_evBoxOk 4 ⟨1485, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_90 :
    m9t07q_03a_evBoxOk 4 ⟨1489, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_91 :
    m9t07q_03a_evBoxOk 4 ⟨1493, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_92 :
    m9t07q_03a_evBoxOk 4 ⟨1497, 1501, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_93 :
    m9t07q_03a_evBoxOk 4 ⟨1501, 1505, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_94 :
    m9t07q_03a_evBoxOk 4 ⟨1505, 1509, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_95 :
    m9t07q_03a_evBoxOk 4 ⟨1509, 1513, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_96 :
    m9t07q_03a_evBoxOk 4 ⟨1513, 1517, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_97 :
    m9t07q_03a_evBoxOk 4 ⟨1517, 1521, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_98 :
    m9t07q_03a_evBoxOk 4 ⟨1521, 1525, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_99 :
    m9t07q_03a_evBoxOk 4 ⟨1525, 1529, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_100 :
    m9t07q_03a_evBoxOk 4 ⟨1529, 1533, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_101 :
    m9t07q_03a_evBoxOk 4 ⟨1533, 1537, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_102 :
    m9t07q_03a_evBoxOk 4 ⟨1537, 1541, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_103 :
    m9t07q_03a_evBoxOk 4 ⟨1541, 1545, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_104 :
    m9t07q_03a_evBoxOk 4 ⟨1545, 1549, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_105 :
    m9t07q_03a_evBoxOk 4 ⟨1549, 1553, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_106 :
    m9t07q_03a_evBoxOk 4 ⟨1553, 1557, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_107 :
    m9t07q_03a_evBoxOk 4 ⟨1557, 1561, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_108 :
    m9t07q_03a_evBoxOk 4 ⟨1561, 1565, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_109 :
    m9t07q_03a_evBoxOk 4 ⟨1565, 1569, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_110 :
    m9t07q_03a_evBoxOk 4 ⟨1569, 1573, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_111 :
    m9t07q_03a_evBoxOk 4 ⟨1573, 1577, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_112 :
    m9t07q_03a_evBoxOk 4 ⟨1577, 1581, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_113 :
    m9t07q_03a_evBoxOk 4 ⟨1581, 1585, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_114 :
    m9t07q_03a_evBoxOk 4 ⟨1585, 1589, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_115 :
    m9t07q_03a_evBoxOk 4 ⟨1589, 1593, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_116 :
    m9t07q_03a_evBoxOk 4 ⟨1593, 1597, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_117 :
    m9t07q_03a_evBoxOk 4 ⟨1597, 1601, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_118 :
    m9t07q_03a_evBoxOk 4 ⟨1601, 1605, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_119 :
    m9t07q_03a_evBoxOk 4 ⟨1605, 1609, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_120 :
    m9t07q_03a_evBoxOk 4 ⟨1609, 1613, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_121 :
    m9t07q_03a_evBoxOk 4 ⟨1613, 1617, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_122 :
    m9t07q_03a_evBoxOk 4 ⟨1617, 1621, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_123 :
    m9t07q_03a_evBoxOk 4 ⟨1621, 1625, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_124 :
    m9t07q_03a_evBoxOk 4 ⟨1625, 1629, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_125 :
    m9t07q_03a_evBoxOk 4 ⟨1629, 1633, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_126 :
    m9t07q_03a_evBoxOk 4 ⟨1633, 1637, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_127 :
    m9t07q_03a_evBoxOk 4 ⟨1637, 1641, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_128 :
    m9t07q_03a_evBoxOk 4 ⟨1641, 1645, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_129 :
    m9t07q_03a_evBoxOk 4 ⟨1645, 1649, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_130 :
    m9t07q_03a_evBoxOk 4 ⟨1649, 1653, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_131 :
    m9t07q_03a_evBoxOk 4 ⟨1653, 1657, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_132 :
    m9t07q_03a_evBoxOk 4 ⟨1657, 1661, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_133 :
    m9t07q_03a_evBoxOk 4 ⟨1661, 1665, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_134 :
    m9t07q_03a_evBoxOk 4 ⟨1665, 1669, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_135 :
    m9t07q_03a_evBoxOk 4 ⟨1669, 1673, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_136 :
    m9t07q_03a_evBoxOk 4 ⟨1673, 1677, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_137 :
    m9t07q_03a_evBoxOk 4 ⟨1677, 1681, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_138 :
    m9t07q_03a_evBoxOk 4 ⟨1681, 1685, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_139 :
    m9t07q_03a_evBoxOk 4 ⟨1685, 1689, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_140 :
    m9t07q_03a_evBoxOk 4 ⟨1689, 1693, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_141 :
    m9t07q_03a_evBoxOk 4 ⟨1693, 1697, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_142 :
    m9t07q_03a_evBoxOk 4 ⟨1697, 1701, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_143 :
    m9t07q_03a_evBoxOk 4 ⟨1701, 1705, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_144 :
    m9t07q_03a_evBoxOk 4 ⟨1705, 1709, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_145 :
    m9t07q_03a_evBoxOk 4 ⟨1709, 1713, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_146 :
    m9t07q_03a_evBoxOk 4 ⟨1713, 1717, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_147 :
    m9t07q_03a_evBoxOk 4 ⟨1717, 1721, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_148 :
    m9t07q_03a_evBoxOk 4 ⟨1721, 1725, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_149 :
    m9t07q_03a_evBoxOk 4 ⟨1725, 1729, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_150 :
    m9t07q_03a_evBoxOk 4 ⟨1729, 1733, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_151 :
    m9t07q_03a_evBoxOk 4 ⟨1733, 1737, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_152 :
    m9t07q_03a_evBoxOk 4 ⟨1737, 1739, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_153 :
    m9t07q_03a_evBoxOk 4 ⟨1739, 1741, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_154 :
    m9t07q_03a_evBoxOk 4 ⟨1741, 1743, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_155 :
    m9t07q_03a_evBoxOk 4 ⟨1743, 1745, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_156 :
    m9t07q_03a_evBoxOk 4 ⟨1745, 1747, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_157 :
    m9t07q_03a_evBoxOk 4 ⟨1747, 1749, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_158 :
    m9t07q_03a_evBoxOk 4 ⟨1749, 1751, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_159 :
    m9t07q_03a_evBoxOk 4 ⟨1751, 1753, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_160 :
    m9t07q_03a_evBoxOk 4 ⟨1753, 1755, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_161 :
    m9t07q_03a_evBoxOk 4 ⟨1755, 1757, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_162 :
    m9t07q_03a_evBoxOk 4 ⟨1757, 1759, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_163 :
    m9t07q_03a_evBoxOk 4 ⟨1759, 1761, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_164 :
    m9t07q_03a_evBoxOk 4 ⟨1761, 1763, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_165 :
    m9t07q_03a_evBoxOk 4 ⟨1763, 1765, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_166 :
    m9t07q_03a_evBoxOk 4 ⟨1765, 1767, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_167 :
    m9t07q_03a_evBoxOk 4 ⟨1767, 1769, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_168 :
    m9t07q_03a_evBoxOk 4 ⟨1769, 1771, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_169 :
    m9t07q_03a_evBoxOk 4 ⟨1771, 1773, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_170 :
    m9t07q_03a_evBoxOk 4 ⟨1773, 1775, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_171 :
    m9t07q_03a_evBoxOk 4 ⟨1775, 1777, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_172 :
    m9t07q_03a_evBoxOk 4 ⟨1777, 1779, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_173 :
    m9t07q_03a_evBoxOk 4 ⟨1779, 1781, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_174 :
    m9t07q_03a_evBoxOk 4 ⟨1781, 1783, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_175 :
    m9t07q_03a_evBoxOk 4 ⟨1783, 1785, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_176 :
    m9t07q_03a_evBoxOk 4 ⟨1785, 1787, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_177 :
    m9t07q_03a_evBoxOk 4 ⟨1787, 1789, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_178 :
    m9t07q_03a_evBoxOk 4 ⟨1789, 1791, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_179 :
    m9t07q_03a_evBoxOk 4 ⟨1791, 1793, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_180 :
    m9t07q_03a_evBoxOk 4 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_181 :
    m9t07q_03a_evBoxOk 4 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_182 :
    m9t07q_03a_evBoxOk 4 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_183 :
    m9t07q_03a_evBoxOk 4 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_184 :
    m9t07q_03a_evBoxOk 4 ⟨1801, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_185 :
    m9t07q_03a_evBoxOk 4 ⟨1803, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_186 :
    m9t07q_03a_evBoxOk 4 ⟨1805, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_187 :
    m9t07q_03a_evBoxOk 4 ⟨1807, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_188 :
    m9t07q_03a_evBoxOk 4 ⟨1809, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_189 :
    m9t07q_03a_evBoxOk 4 ⟨1811, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_190 :
    m9t07q_03a_evBoxOk 4 ⟨1813, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_191 :
    m9t07q_03a_evBoxOk 4 ⟨1815, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_192 :
    m9t07q_03a_evBoxOk 4 ⟨1817, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_193 :
    m9t07q_03a_evBoxOk 4 ⟨1819, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_194 :
    m9t07q_03a_evBoxOk 4 ⟨1821, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_195 :
    m9t07q_03a_evBoxOk 4 ⟨1823, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_196 :
    m9t07q_03a_evBoxOk 4 ⟨1825, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_197 :
    m9t07q_03a_evBoxOk 4 ⟨1827, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_198 :
    m9t07q_03a_evBoxOk 4 ⟨1829, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_199 :
    m9t07q_03a_evBoxOk 4 ⟨1831, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_200 :
    m9t07q_03a_evBoxOk 4 ⟨1833, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_201 :
    m9t07q_03a_evBoxOk 4 ⟨1835, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_202 :
    m9t07q_03a_evBoxOk 4 ⟨1837, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_203 :
    m9t07q_03a_evBoxOk 4 ⟨1839, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_204 :
    m9t07q_03a_evBoxOk 4 ⟨1841, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_205 :
    m9t07q_03a_evBoxOk 4 ⟨1843, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_206 :
    m9t07q_03a_evBoxOk 4 ⟨1845, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_207 :
    m9t07q_03a_evBoxOk 4 ⟨1847, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_208 :
    m9t07q_03a_evBoxOk 4 ⟨1849, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_209 :
    m9t07q_03a_evBoxOk 4 ⟨1851, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_210 :
    m9t07q_03a_evBoxOk 4 ⟨1853, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_211 :
    m9t07q_03a_evBoxOk 4 ⟨1855, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_212 :
    m9t07q_03a_evBoxOk 4 ⟨1857, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_213 :
    m9t07q_03a_evBoxOk 4 ⟨1859, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_214 :
    m9t07q_03a_evBoxOk 4 ⟨1861, 1863, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_215 :
    m9t07q_03a_evBoxOk 4 ⟨1863, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_216 :
    m9t07q_03a_evBoxOk 4 ⟨1865, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_217 :
    m9t07q_03a_evBoxOk 4 ⟨1867, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_218 :
    m9t07q_03a_evBoxOk 4 ⟨1869, 1871, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_219 :
    m9t07q_03a_evBoxOk 4 ⟨1871, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_220 :
    m9t07q_03a_evBoxOk 4 ⟨1873, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_221 :
    m9t07q_03a_evBoxOk 4 ⟨1875, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_222 :
    m9t07q_03a_evBoxOk 4 ⟨1877, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_223 :
    m9t07q_03a_evBoxOk 4 ⟨1879, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_224 :
    m9t07q_03a_evBoxOk 4 ⟨1881, 1883, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_225 :
    m9t07q_03a_evBoxOk 4 ⟨1883, 1885, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_226 :
    m9t07q_03a_evBoxOk 4 ⟨1885, 1887, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_227 :
    m9t07q_03a_evBoxOk 4 ⟨1887, 1889, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_228 :
    m9t07q_03a_evBoxOk 4 ⟨1889, 1891, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_229 :
    m9t07q_03a_evBoxOk 4 ⟨1891, 1893, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_230 :
    m9t07q_03a_evBoxOk 4 ⟨1893, 1895, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_231 :
    m9t07q_03a_evBoxOk 4 ⟨1895, 1897, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_232 :
    m9t07q_03a_evBoxOk 4 ⟨1897, 1899, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_233 :
    m9t07q_03a_evBoxOk 4 ⟨1899, 1901, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_234 :
    m9t07q_03a_evBoxOk 4 ⟨1901, 1903, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_235 :
    m9t07q_03a_evBoxOk 4 ⟨1903, 1905, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_236 :
    m9t07q_03a_evBoxOk 4 ⟨1905, 1907, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_237 :
    m9t07q_03a_evBoxOk 4 ⟨1907, 1909, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_238 :
    m9t07q_03a_evBoxOk 4 ⟨1909, 1911, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_239 :
    m9t07q_03a_evBoxOk 4 ⟨1911, 1913, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_240 :
    m9t07q_03a_evBoxOk 4 ⟨1913, 1915, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_241 :
    m9t07q_03a_evBoxOk 4 ⟨1915, 1917, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_242 :
    m9t07q_03a_evBoxOk 4 ⟨1917, 1919, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_243 :
    m9t07q_03a_evBoxOk 4 ⟨1919, 1921, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_244 :
    m9t07q_03a_evBoxOk 4 ⟨1921, 1923, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_245 :
    m9t07q_03a_evBoxOk 4 ⟨1923, 1925, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_246 :
    m9t07q_03a_evBoxOk 4 ⟨1925, 1927, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_247 :
    m9t07q_03a_evBoxOk 4 ⟨1927, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_248 :
    m9t07q_03a_evBoxOk 4 ⟨1929, 1931, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_249 :
    m9t07q_03a_evBoxOk 4 ⟨1931, 1933, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_250 :
    m9t07q_03a_evBoxOk 4 ⟨1933, 1935, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_251 :
    m9t07q_03a_evBoxOk 4 ⟨1935, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_252 :
    m9t07q_03a_evBoxOk 4 ⟨1937, 1939, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_253 :
    m9t07q_03a_evBoxOk 4 ⟨1939, 1941, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_254 :
    m9t07q_03a_evBoxOk 4 ⟨1941, 1943, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_255 :
    m9t07q_03a_evBoxOk 4 ⟨1943, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_256 :
    m9t07q_03a_evBoxOk 4 ⟨1945, 1947, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_257 :
    m9t07q_03a_evBoxOk 4 ⟨1947, 1949, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_258 :
    m9t07q_03a_evBoxOk 4 ⟨1949, 1951, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_259 :
    m9t07q_03a_evBoxOk 4 ⟨1951, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_260 :
    m9t07q_03a_evBoxOk 4 ⟨1953, 1955, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_261 :
    m9t07q_03a_evBoxOk 4 ⟨1955, 1957, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_262 :
    m9t07q_03a_evBoxOk 4 ⟨1957, 1959, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_263 :
    m9t07q_03a_evBoxOk 4 ⟨1959, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_264 :
    m9t07q_03a_evBoxOk 4 ⟨1961, 1963, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_265 :
    m9t07q_03a_evBoxOk 4 ⟨1963, 1965, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_266 :
    m9t07q_03a_evBoxOk 4 ⟨1965, 1967, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_267 :
    m9t07q_03a_evBoxOk 4 ⟨1967, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_268 :
    m9t07q_03a_evBoxOk 4 ⟨1969, 1971, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_269 :
    m9t07q_03a_evBoxOk 4 ⟨1971, 1973, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_270 :
    m9t07q_03a_evBoxOk 4 ⟨1973, 1975, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_271 :
    m9t07q_03a_evBoxOk 4 ⟨1975, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_272 :
    m9t07q_03a_evBoxOk 4 ⟨1977, 1979, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_273 :
    m9t07q_03a_evBoxOk 4 ⟨1979, 1981, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_274 :
    m9t07q_03a_evBoxOk 4 ⟨1981, 1983, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_275 :
    m9t07q_03a_evBoxOk 4 ⟨1983, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_276 :
    m9t07q_03a_evBoxOk 4 ⟨1985, 1987, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_277 :
    m9t07q_03a_evBoxOk 4 ⟨1987, 1989, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_278 :
    m9t07q_03a_evBoxOk 4 ⟨1989, 1991, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_279 :
    m9t07q_03a_evBoxOk 4 ⟨1991, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_280 :
    m9t07q_03a_evBoxOk 4 ⟨1993, 1995, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_281 :
    m9t07q_03a_evBoxOk 4 ⟨1995, 1997, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_282 :
    m9t07q_03a_evBoxOk 4 ⟨1997, 1999, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_283 :
    m9t07q_03a_evBoxOk 4 ⟨1999, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_284 :
    m9t07q_03a_evBoxOk 4 ⟨2001, 2003, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_285 :
    m9t07q_03a_evBoxOk 4 ⟨2003, 2005, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_286 :
    m9t07q_03a_evBoxOk 4 ⟨2005, 2007, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_287 :
    m9t07q_03a_evBoxOk 4 ⟨2007, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_288 :
    m9t07q_03a_evBoxOk 4 ⟨2009, 2011, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_289 :
    m9t07q_03a_evBoxOk 4 ⟨2011, 2013, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_290 :
    m9t07q_03a_evBoxOk 4 ⟨2013, 2015, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_291 :
    m9t07q_03a_evBoxOk 4 ⟨2015, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_292 :
    m9t07q_03a_evBoxOk 4 ⟨2017, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_293 :
    m9t07q_03a_evBoxOk 4 ⟨2019, 2021, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_294 :
    m9t07q_03a_evBoxOk 4 ⟨2021, 2023, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_295 :
    m9t07q_03a_evBoxOk 4 ⟨2023, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_296 :
    m9t07q_03a_evBoxOk 4 ⟨2025, 2027, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_297 :
    m9t07q_03a_evBoxOk 4 ⟨2027, 2029, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_298 :
    m9t07q_03a_evBoxOk 4 ⟨2029, 2031, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_299 :
    m9t07q_03a_evBoxOk 4 ⟨2031, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_300 :
    m9t07q_03a_evBoxOk 4 ⟨2033, 2035, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_301 :
    m9t07q_03a_evBoxOk 4 ⟨2035, 2039, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_302 :
    m9t07q_03a_evBoxOk 4 ⟨2039, 2043, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_303 :
    m9t07q_03a_evBoxOk 4 ⟨2043, 2047, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_304 :
    m9t07q_03a_evBoxOk 4 ⟨2047, 2051, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_305 :
    m9t07q_03a_evBoxOk 4 ⟨2051, 2055, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_306 :
    m9t07q_03a_evBoxOk 4 ⟨2055, 2059, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_307 :
    m9t07q_03a_evBoxOk 4 ⟨2059, 2063, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_308 :
    m9t07q_03a_evBoxOk 4 ⟨2063, 2067, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_309 :
    m9t07q_03a_evBoxOk 4 ⟨2067, 2071, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_310 :
    m9t07q_03a_evBoxOk 4 ⟨2071, 2075, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_311 :
    m9t07q_03a_evBoxOk 4 ⟨2075, 2079, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_312 :
    m9t07q_03a_evBoxOk 4 ⟨2079, 2083, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_313 :
    m9t07q_03a_evBoxOk 4 ⟨2083, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_314 :
    m9t07q_03a_evBoxOk 4 ⟨2087, 2091, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_315 :
    m9t07q_03a_evBoxOk 4 ⟨2091, 2095, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_316 :
    m9t07q_03a_evBoxOk 4 ⟨2095, 2099, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_317 :
    m9t07q_03a_evBoxOk 4 ⟨2099, 2103, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_318 :
    m9t07q_03a_evBoxOk 4 ⟨2103, 2107, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_319 :
    m9t07q_03a_evBoxOk 4 ⟨2107, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_320 :
    m9t07q_03a_evBoxOk 4 ⟨2111, 2115, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_321 :
    m9t07q_03a_evBoxOk 4 ⟨2115, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_322 :
    m9t07q_03a_evBoxOk 4 ⟨2119, 2123, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_323 :
    m9t07q_03a_evBoxOk 4 ⟨2123, 2127, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_324 :
    m9t07q_03a_evBoxOk 4 ⟨2127, 2131, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_325 :
    m9t07q_03a_evBoxOk 4 ⟨2131, 2135, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_326 :
    m9t07q_03a_evBoxOk 4 ⟨2135, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_327 :
    m9t07q_03a_evBoxOk 4 ⟨2139, 2143, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_328 :
    m9t07q_03a_evBoxOk 4 ⟨2143, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_329 :
    m9t07q_03a_evBoxOk 4 ⟨2147, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_330 :
    m9t07q_03a_evBoxOk 4 ⟨2151, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_331 :
    m9t07q_03a_evBoxOk 4 ⟨2155, 2159, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_332 :
    m9t07q_03a_evBoxOk 4 ⟨2159, 2163, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_333 :
    m9t07q_03a_evBoxOk 4 ⟨2163, 2167, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_334 :
    m9t07q_03a_evBoxOk 4 ⟨2167, 2171, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_335 :
    m9t07q_03a_evBoxOk 4 ⟨2171, 2175, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_336 :
    m9t07q_03a_evBoxOk 4 ⟨2175, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_337 :
    m9t07q_03a_evBoxOk 4 ⟨2179, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_338 :
    m9t07q_03a_evBoxOk 4 ⟨2183, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_339 :
    m9t07q_03a_evBoxOk 4 ⟨2187, 2191, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_340 :
    m9t07q_03a_evBoxOk 4 ⟨2191, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_341 :
    m9t07q_03a_evBoxOk 4 ⟨2195, 2199, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_342 :
    m9t07q_03a_evBoxOk 4 ⟨2199, 2203, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_343 :
    m9t07q_03a_evBoxOk 4 ⟨2203, 2207, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_344 :
    m9t07q_03a_evBoxOk 4 ⟨2207, 2211, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_345 :
    m9t07q_03a_evBoxOk 4 ⟨2211, 2215, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_346 :
    m9t07q_03a_evBoxOk 4 ⟨2215, 2219, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_347 :
    m9t07q_03a_evBoxOk 4 ⟨2219, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_348 :
    m9t07q_03a_evBoxOk 4 ⟨2223, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_349 :
    m9t07q_03a_evBoxOk 4 ⟨2227, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_350 :
    m9t07q_03a_evBoxOk 4 ⟨2231, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_351 :
    m9t07q_03a_evBoxOk 4 ⟨2235, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_352 :
    m9t07q_03a_evBoxOk 4 ⟨2239, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_353 :
    m9t07q_03a_evBoxOk 4 ⟨2243, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_354 :
    m9t07q_03a_evBoxOk 4 ⟨2247, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_355 :
    m9t07q_03a_evBoxOk 4 ⟨2251, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_356 :
    m9t07q_03a_evBoxOk 4 ⟨2255, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_357 :
    m9t07q_03a_evBoxOk 4 ⟨2259, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_358 :
    m9t07q_03a_evBoxOk 4 ⟨2263, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_359 :
    m9t07q_03a_evBoxOk 4 ⟨2267, 2275, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_360 :
    m9t07q_03a_evBoxOk 4 ⟨2275, 2283, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_361 :
    m9t07q_03a_evBoxOk 4 ⟨2283, 2291, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_362 :
    m9t07q_03a_evBoxOk 4 ⟨2291, 2299, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_363 :
    m9t07q_03a_evBoxOk 4 ⟨2299, 2307, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_364 :
    m9t07q_03a_evBoxOk 4 ⟨2307, 2315, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_365 :
    m9t07q_03a_evBoxOk 4 ⟨2315, 2323, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_366 :
    m9t07q_03a_evBoxOk 4 ⟨2323, 2331, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_367 :
    m9t07q_03a_evBoxOk 4 ⟨2331, 2339, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_368 :
    m9t07q_03a_evBoxOk 4 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_369 :
    m9t07q_03a_evBoxOk 4 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_370 :
    m9t07q_03a_evBoxOk 4 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_371 :
    m9t07q_03a_evBoxOk 4 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_372 :
    m9t07q_03a_evBoxOk 4 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_373 :
    m9t07q_03a_evBoxOk 4 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_374 :
    m9t07q_03a_evBoxOk 4 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_375 :
    m9t07q_03a_evBoxOk 4 ⟨2395, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_376 :
    m9t07q_03a_evBoxOk 4 ⟨2403, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_377 :
    m9t07q_03a_evBoxOk 4 ⟨2411, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_378 :
    m9t07q_03a_evBoxOk 4 ⟨2419, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_379 :
    m9t07q_03a_evBoxOk 4 ⟨2427, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_380 :
    m9t07q_03a_evBoxOk 4 ⟨2435, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_381 :
    m9t07q_03a_evBoxOk 4 ⟨2443, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_382 :
    m9t07q_03a_evBoxOk 4 ⟨2451, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_383 :
    m9t07q_03a_evBoxOk 4 ⟨2459, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_384 :
    m9t07q_03a_evBoxOk 4 ⟨2467, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_385 :
    m9t07q_03a_evBoxOk 4 ⟨2475, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_386 :
    m9t07q_03a_evBoxOk 4 ⟨2483, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_387 :
    m9t07q_03a_evBoxOk 4 ⟨2491, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_388 :
    m9t07q_03a_evBoxOk 4 ⟨2499, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_389 :
    m9t07q_03a_evBoxOk 4 ⟨2507, 2515, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_390 :
    m9t07q_03a_evBoxOk 4 ⟨2515, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_391 :
    m9t07q_03a_evBoxOk 4 ⟨2523, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_392 :
    m9t07q_03a_evBoxOk 4 ⟨2531, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_393 :
    m9t07q_03a_evBoxOk 4 ⟨2539, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_394 :
    m9t07q_03a_evBoxOk 4 ⟨2547, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_395 :
    m9t07q_03a_evBoxOk 4 ⟨2555, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_396 :
    m9t07q_03a_evBoxOk 4 ⟨2563, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_397 :
    m9t07q_03a_evBoxOk 4 ⟨2571, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_398 :
    m9t07q_03a_evBoxOk 4 ⟨2579, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_399 :
    m9t07q_03a_evBoxOk 4 ⟨2587, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_400 :
    m9t07q_03a_evBoxOk 4 ⟨2595, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_401 :
    m9t07q_03a_evBoxOk 4 ⟨2603, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_402 :
    m9t07q_03a_evBoxOk 4 ⟨2611, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_403 :
    m9t07q_03a_evBoxOk 4 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_404 :
    m9t07q_03a_evBoxOk 4 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_405 :
    m9t07q_03a_evBoxOk 4 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_406 :
    m9t07q_03a_evBoxOk 4 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_407 :
    m9t07q_03a_evBoxOk 4 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_408 :
    m9t07q_03a_evBoxOk 4 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_409 :
    m9t07q_03a_evBoxOk 4 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_410 :
    m9t07q_03a_evBoxOk 4 ⟨2675, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_411 :
    m9t07q_03a_evBoxOk 4 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_412 :
    m9t07q_03a_evBoxOk 4 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_413 :
    m9t07q_03a_evBoxOk 4 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_414 :
    m9t07q_03a_evBoxOk 4 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_415 :
    m9t07q_03a_evBoxOk 4 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_416 :
    m9t07q_03a_evBoxOk 4 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_417 :
    m9t07q_03a_evBoxOk 4 ⟨2731, 2739, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_418 :
    m9t07q_03a_evBoxOk 4 ⟨2739, 2747, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_419 :
    m9t07q_03a_evBoxOk 4 ⟨2747, 2755, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_420 :
    m9t07q_03a_evBoxOk 4 ⟨2755, 2763, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_421 :
    m9t07q_03a_evBoxOk 4 ⟨2763, 2771, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_422 :
    m9t07q_03a_evBoxOk 4 ⟨2771, 2779, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_423 :
    m9t07q_03a_evBoxOk 4 ⟨2779, 2787, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_424 :
    m9t07q_03a_evBoxOk 4 ⟨2787, 2795, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_425 :
    m9t07q_03a_evBoxOk 4 ⟨2795, 2803, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_426 :
    m9t07q_03a_evBoxOk 4 ⟨2803, 2819, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_427 :
    m9t07q_03a_evBoxOk 4 ⟨2819, 2835, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_428 :
    m9t07q_03a_evBoxOk 4 ⟨2835, 2851, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_429 :
    m9t07q_03a_evBoxOk 4 ⟨2851, 2867, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_430 :
    m9t07q_03a_evBoxOk 4 ⟨2867, 2883, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_431 :
    m9t07q_03a_evBoxOk 4 ⟨2883, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_432 :
    m9t07q_03a_evBoxOk 4 ⟨2899, 2915, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_433 :
    m9t07q_03a_evBoxOk 4 ⟨2915, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_434 :
    m9t07q_03a_evBoxOk 4 ⟨2931, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_435 :
    m9t07q_03a_evBoxOk 4 ⟨2947, 2963, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_436 :
    m9t07q_03a_evBoxOk 4 ⟨2963, 2979, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_437 :
    m9t07q_03a_evBoxOk 4 ⟨2979, 2995, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_438 :
    m9t07q_03a_evBoxOk 4 ⟨2995, 3011, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_439 :
    m9t07q_03a_evBoxOk 4 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_440 :
    m9t07q_03a_evBoxOk 4 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_441 :
    m9t07q_03a_evBoxOk 4 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_442 :
    m9t07q_03a_evBoxOk 4 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_443 :
    m9t07q_03a_evBoxOk 4 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_444 :
    m9t07q_03a_evBoxOk 4 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_445 :
    m9t07q_03a_evBoxOk 4 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_446 :
    m9t07q_03a_evBoxOk 4 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_447 :
    m9t07q_03a_evBoxOk 4 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_448 :
    m9t07q_03a_evBoxOk 4 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_449 :
    m9t07q_03a_evBoxOk 4 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_450 :
    m9t07q_03a_evBoxOk 4 ⟨3187, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_451 :
    m9t07q_03a_evBoxOk 4 ⟨3203, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_452 :
    m9t07q_03a_evBoxOk 4 ⟨3219, 3235, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_453 :
    m9t07q_03a_evBoxOk 4 ⟨3235, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_454 :
    m9t07q_03a_evBoxOk 4 ⟨3251, 3267, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_455 :
    m9t07q_03a_evBoxOk 4 ⟨3267, 3283, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_456 :
    m9t07q_03a_evBoxOk 4 ⟨3283, 3299, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_457 :
    m9t07q_03a_evBoxOk 4 ⟨3299, 3331, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_458 :
    m9t07q_03a_evBoxOk 4 ⟨3331, 3363, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_459 :
    m9t07q_03a_evBoxOk 4 ⟨3363, 3395, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_460 :
    m9t07q_03a_evBoxOk 4 ⟨3395, 3427, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_461 :
    m9t07q_03a_evBoxOk 4 ⟨3427, 3459, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_462 :
    m9t07q_03a_evBoxOk 4 ⟨3459, 3491, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_463 :
    m9t07q_03a_evBoxOk 4 ⟨3491, 3523, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_464 :
    m9t07q_03a_evBoxOk 4 ⟨3523, 3555, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_465 :
    m9t07q_03a_evBoxOk 4 ⟨3555, 3587, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_466 :
    m9t07q_03a_evBoxOk 4 ⟨3587, 3619, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_467 :
    m9t07q_03a_evBoxOk 4 ⟨3619, 3651, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_468 :
    m9t07q_03a_evBoxOk 4 ⟨3651, 3683, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_469 :
    m9t07q_03a_evBoxOk 4 ⟨3683, 3715, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_470 :
    m9t07q_03a_evBoxOk 4 ⟨3715, 3747, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_471 :
    m9t07q_03a_evBoxOk 4 ⟨3747, 3779, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_472 :
    m9t07q_03a_evBoxOk 4 ⟨3779, 3811, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_473 :
    m9t07q_03a_evBoxOk 4 ⟨3811, 3843, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_474 :
    m9t07q_03a_evBoxOk 4 ⟨3843, 3875, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_475 :
    m9t07q_03a_evBoxOk 4 ⟨3875, 3939, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_476 :
    m9t07q_03a_evBoxOk 4 ⟨3939, 4003, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_477 :
    m9t07q_03a_evBoxOk 4 ⟨4003, 4067, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_478 :
    m9t07q_03a_evBoxOk 4 ⟨4067, 4131, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_479 :
    m9t07q_03a_evBoxOk 4 ⟨4131, 4195, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_480 :
    m9t07q_03a_evBoxOk 4 ⟨4195, 4259, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_481 :
    m9t07q_03a_evBoxOk 4 ⟨4259, 4323, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_482 :
    m9t07q_03a_evBoxOk 4 ⟨4323, 4387, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_483 :
    m9t07q_03a_evBoxOk 4 ⟨4387, 4451, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_484 :
    m9t07q_03a_evBoxOk 4 ⟨4451, 4515, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_485 :
    m9t07q_03a_evBoxOk 4 ⟨4515, 4579, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_486 :
    m9t07q_03a_evBoxOk 4 ⟨4579, 4643, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_487 :
    m9t07q_03a_evBoxOk 4 ⟨4643, 4707, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_488 :
    m9t07q_03a_evBoxOk 4 ⟨4707, 4771, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_489 :
    m9t07q_03a_evBoxOk 4 ⟨4771, 4835, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_490 :
    m9t07q_03a_evBoxOk 4 ⟨4835, 4963, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_491 :
    m9t07q_03a_evBoxOk 4 ⟨4963, 5091, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_492 :
    m9t07q_03a_evBoxOk 4 ⟨5091, 5219, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_493 :
    m9t07q_03a_evBoxOk 4 ⟨5219, 5347, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_494 :
    m9t07q_03a_evBoxOk 4 ⟨5347, 5475, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_495 :
    m9t07q_03a_evBoxOk 4 ⟨5475, 5603, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_496 :
    m9t07q_03a_evBoxOk 4 ⟨5603, 5731, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_497 :
    m9t07q_03a_evBoxOk 4 ⟨5731, 5859, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_498 :
    m9t07q_03a_evBoxOk 4 ⟨5859, 5987, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_499 :
    m9t07q_03a_evBoxOk 4 ⟨5987, 6115, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_500 :
    m9t07q_03a_evBoxOk 4 ⟨6115, 6243, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_501 :
    m9t07q_03a_evBoxOk 4 ⟨6243, 6371, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_502 :
    m9t07q_03a_evBoxOk 4 ⟨6371, 6499, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_503 :
    m9t07q_03a_evBoxOk 4 ⟨6499, 6755, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_504 :
    m9t07q_03a_evBoxOk 4 ⟨6755, 7011, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_505 :
    m9t07q_03a_evBoxOk 4 ⟨7011, 7267, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_506 :
    m9t07q_03a_evBoxOk 4 ⟨7267, 7523, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_507 :
    m9t07q_03a_evBoxOk 4 ⟨7523, 7779, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_508 :
    m9t07q_03a_evBoxOk 4 ⟨7779, 8035, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_509 :
    m9t07q_03a_evBoxOk 4 ⟨8035, 8291, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_510 :
    m9t07q_03a_evBoxOk 4 ⟨8291, 8547, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_511 :
    m9t07q_03a_evBoxOk 4 ⟨8547, 8803, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_512 :
    m9t07q_03a_evBoxOk 4 ⟨8803, 9059, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_513 :
    m9t07q_03a_evBoxOk 4 ⟨9059, 9315, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_514 :
    m9t07q_03a_evBoxOk 4 ⟨9315, 9571, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_515 :
    m9t07q_03a_evBoxOk 4 ⟨9571, 9827, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_516 :
    m9t07q_03a_evBoxOk 4 ⟨9827, 10083, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_517 :
    m9t07q_03a_evBoxOk 4 ⟨10083, 10339, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_518 :
    m9t07q_03a_evBoxOk 4 ⟨10339, 10851, 256, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_519 :
    m9t07q_03a_evBoxOk 4 ⟨10851, 11363, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_520 :
    m9t07q_03a_evBoxOk 4 ⟨22726, 23651, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_521 :
    m9t07q_03a_evBoxOk 4 ⟨23651, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_03a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1375 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      5 1 (m9t07q_03a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_59 <|
  hr
private theorem m9t07q_03a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1609 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1375 256 (m9t07q_03a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_119 <|
  hr
private theorem m9t07q_03a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1793 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1609 256 (m9t07q_03a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_179 <|
  hr
private theorem m9t07q_03a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1913 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1793 256 (m9t07q_03a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_239 <|
  hr
private theorem m9t07q_03a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      2033 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      1913 256 (m9t07q_03a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_299 <|
  hr
private theorem m9t07q_03a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      2275 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      2033 256 (m9t07q_03a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_359 <|
  hr
private theorem m9t07q_03a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      2755 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      2275 256 (m9t07q_03a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_419 <|
  hr
private theorem m9t07q_03a_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      4195 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      2755 256 (m9t07q_03a_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_479 <|
  hr
private theorem m9t07q_03a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      4195 256 m9t07q_03a_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_03a_ev4_521 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07q_03a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03a_m11 m9t07q_03a_m12 m9t07q_03a_m22
      m9t07q_03a_m11Col m9t07q_03a_m12Col m9t07q_03a_m22Col
      m9t07q_03a_hsI m9t07q_03a_hσI m9t07q_03a_heI
      4 48 1
      5 1 m9t07q_03a_ev4_boxes = true :=
  m9t07q_03a_ev4_ok_s0 <|
  m9t07q_03a_ev4_ok_s1 <|
  m9t07q_03a_ev4_ok_s2 <|
  m9t07q_03a_ev4_ok_s3 <|
  m9t07q_03a_ev4_ok_s4 <|
  m9t07q_03a_ev4_ok_s5 <|
  m9t07q_03a_ev4_ok_s6 <|
  m9t07q_03a_ev4_ok_s7 <|
  m9t07q_03a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
