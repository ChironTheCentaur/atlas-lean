/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B03Core

/-!
# Mixed Even Chunk 4 for `[0.51805,0.5184]x[1.3998,1.3999]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6r6b_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r6b_03_ev8_0 :
    b6r6b_03_evBoxOk 8 ⟨1152, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_1 :
    b6r6b_03_evBoxOk 8 ⟨1153, 1155, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_2 :
    b6r6b_03_evBoxOk 8 ⟨1155, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_3 :
    b6r6b_03_evBoxOk 8 ⟨1157, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_4 :
    b6r6b_03_evBoxOk 8 ⟨1159, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_5 :
    b6r6b_03_evBoxOk 8 ⟨1161, 1163, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_6 :
    b6r6b_03_evBoxOk 8 ⟨1163, 1165, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_7 :
    b6r6b_03_evBoxOk 8 ⟨1165, 1167, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_8 :
    b6r6b_03_evBoxOk 8 ⟨1167, 1169, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_9 :
    b6r6b_03_evBoxOk 8 ⟨1169, 1171, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_10 :
    b6r6b_03_evBoxOk 8 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_11 :
    b6r6b_03_evBoxOk 8 ⟨1173, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_12 :
    b6r6b_03_evBoxOk 8 ⟨1175, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_13 :
    b6r6b_03_evBoxOk 8 ⟨1177, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_14 :
    b6r6b_03_evBoxOk 8 ⟨1179, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_15 :
    b6r6b_03_evBoxOk 8 ⟨1181, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_16 :
    b6r6b_03_evBoxOk 8 ⟨1183, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_17 :
    b6r6b_03_evBoxOk 8 ⟨1185, 1189, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_18 :
    b6r6b_03_evBoxOk 8 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_19 :
    b6r6b_03_evBoxOk 8 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_20 :
    b6r6b_03_evBoxOk 8 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_21 :
    b6r6b_03_evBoxOk 8 ⟨1201, 1205, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_22 :
    b6r6b_03_evBoxOk 8 ⟨1205, 1209, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_23 :
    b6r6b_03_evBoxOk 8 ⟨1209, 1213, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_24 :
    b6r6b_03_evBoxOk 8 ⟨1213, 1217, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_25 :
    b6r6b_03_evBoxOk 8 ⟨1217, 1221, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_26 :
    b6r6b_03_evBoxOk 8 ⟨1221, 1225, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_27 :
    b6r6b_03_evBoxOk 8 ⟨1225, 1229, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_28 :
    b6r6b_03_evBoxOk 8 ⟨1229, 1233, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_29 :
    b6r6b_03_evBoxOk 8 ⟨1233, 1237, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_30 :
    b6r6b_03_evBoxOk 8 ⟨1237, 1241, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_31 :
    b6r6b_03_evBoxOk 8 ⟨1241, 1245, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_32 :
    b6r6b_03_evBoxOk 8 ⟨1245, 1249, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_33 :
    b6r6b_03_evBoxOk 8 ⟨1249, 1253, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_34 :
    b6r6b_03_evBoxOk 8 ⟨1253, 1257, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_35 :
    b6r6b_03_evBoxOk 8 ⟨1257, 1261, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_36 :
    b6r6b_03_evBoxOk 8 ⟨1261, 1265, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_37 :
    b6r6b_03_evBoxOk 8 ⟨1265, 1269, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_38 :
    b6r6b_03_evBoxOk 8 ⟨1269, 1273, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_39 :
    b6r6b_03_evBoxOk 8 ⟨1273, 1277, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_40 :
    b6r6b_03_evBoxOk 8 ⟨1277, 1281, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_41 :
    b6r6b_03_evBoxOk 8 ⟨1281, 1285, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_42 :
    b6r6b_03_evBoxOk 8 ⟨1285, 1289, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_43 :
    b6r6b_03_evBoxOk 8 ⟨1289, 1293, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_44 :
    b6r6b_03_evBoxOk 8 ⟨1293, 1297, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_45 :
    b6r6b_03_evBoxOk 8 ⟨1297, 1301, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_46 :
    b6r6b_03_evBoxOk 8 ⟨1301, 1305, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_47 :
    b6r6b_03_evBoxOk 8 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_48 :
    b6r6b_03_evBoxOk 8 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_49 :
    b6r6b_03_evBoxOk 8 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_50 :
    b6r6b_03_evBoxOk 8 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_51 :
    b6r6b_03_evBoxOk 8 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_52 :
    b6r6b_03_evBoxOk 8 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_53 :
    b6r6b_03_evBoxOk 8 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_54 :
    b6r6b_03_evBoxOk 8 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_55 :
    b6r6b_03_evBoxOk 8 ⟨1337, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_56 :
    b6r6b_03_evBoxOk 8 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_57 :
    b6r6b_03_evBoxOk 8 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_58 :
    b6r6b_03_evBoxOk 8 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_59 :
    b6r6b_03_evBoxOk 8 ⟨1347, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_60 :
    b6r6b_03_evBoxOk 8 ⟨1349, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_61 :
    b6r6b_03_evBoxOk 8 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_62 :
    b6r6b_03_evBoxOk 8 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_63 :
    b6r6b_03_evBoxOk 8 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_64 :
    b6r6b_03_evBoxOk 8 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_65 :
    b6r6b_03_evBoxOk 8 ⟨1359, 1361, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_66 :
    b6r6b_03_evBoxOk 8 ⟨1361, 1363, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_67 :
    b6r6b_03_evBoxOk 8 ⟨1363, 1365, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_68 :
    b6r6b_03_evBoxOk 8 ⟨1365, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_69 :
    b6r6b_03_evBoxOk 8 ⟨1367, 1369, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_70 :
    b6r6b_03_evBoxOk 8 ⟨1369, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_71 :
    b6r6b_03_evBoxOk 8 ⟨1371, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_72 :
    b6r6b_03_evBoxOk 8 ⟨1373, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_73 :
    b6r6b_03_evBoxOk 8 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_74 :
    b6r6b_03_evBoxOk 8 ⟨1377, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_75 :
    b6r6b_03_evBoxOk 8 ⟨1379, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_76 :
    b6r6b_03_evBoxOk 8 ⟨1381, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_77 :
    b6r6b_03_evBoxOk 8 ⟨1383, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_78 :
    b6r6b_03_evBoxOk 8 ⟨1385, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_79 :
    b6r6b_03_evBoxOk 8 ⟨1387, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_80 :
    b6r6b_03_evBoxOk 8 ⟨1389, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_81 :
    b6r6b_03_evBoxOk 8 ⟨1391, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_82 :
    b6r6b_03_evBoxOk 8 ⟨1393, 1397, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_83 :
    b6r6b_03_evBoxOk 8 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_84 :
    b6r6b_03_evBoxOk 8 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_85 :
    b6r6b_03_evBoxOk 8 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_86 :
    b6r6b_03_evBoxOk 8 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_87 :
    b6r6b_03_evBoxOk 8 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_88 :
    b6r6b_03_evBoxOk 8 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_89 :
    b6r6b_03_evBoxOk 8 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_90 :
    b6r6b_03_evBoxOk 8 ⟨1425, 1429, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_91 :
    b6r6b_03_evBoxOk 8 ⟨1429, 1433, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_92 :
    b6r6b_03_evBoxOk 8 ⟨1433, 1437, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_93 :
    b6r6b_03_evBoxOk 8 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_94 :
    b6r6b_03_evBoxOk 8 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_95 :
    b6r6b_03_evBoxOk 8 ⟨1445, 1453, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_96 :
    b6r6b_03_evBoxOk 8 ⟨1453, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_97 :
    b6r6b_03_evBoxOk 8 ⟨1461, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_98 :
    b6r6b_03_evBoxOk 8 ⟨1469, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_99 :
    b6r6b_03_evBoxOk 8 ⟨1477, 1485, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_100 :
    b6r6b_03_evBoxOk 8 ⟨1485, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_101 :
    b6r6b_03_evBoxOk 8 ⟨1493, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_102 :
    b6r6b_03_evBoxOk 8 ⟨1501, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_103 :
    b6r6b_03_evBoxOk 8 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_104 :
    b6r6b_03_evBoxOk 8 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_105 :
    b6r6b_03_evBoxOk 8 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_106 :
    b6r6b_03_evBoxOk 8 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_107 :
    b6r6b_03_evBoxOk 8 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_108 :
    b6r6b_03_evBoxOk 8 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_109 :
    b6r6b_03_evBoxOk 8 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_110 :
    b6r6b_03_evBoxOk 8 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_111 :
    b6r6b_03_evBoxOk 8 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_112 :
    b6r6b_03_evBoxOk 8 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_113 :
    b6r6b_03_evBoxOk 8 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_114 :
    b6r6b_03_evBoxOk 8 ⟨1597, 1613, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_115 :
    b6r6b_03_evBoxOk 8 ⟨1613, 1629, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_116 :
    b6r6b_03_evBoxOk 8 ⟨1629, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_117 :
    b6r6b_03_evBoxOk 8 ⟨1645, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_118 :
    b6r6b_03_evBoxOk 8 ⟨1661, 1677, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_119 :
    b6r6b_03_evBoxOk 8 ⟨1677, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_120 :
    b6r6b_03_evBoxOk 8 ⟨1693, 1709, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_121 :
    b6r6b_03_evBoxOk 8 ⟨1709, 1725, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_122 :
    b6r6b_03_evBoxOk 8 ⟨1725, 1741, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_123 :
    b6r6b_03_evBoxOk 8 ⟨1741, 1757, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_124 :
    b6r6b_03_evBoxOk 8 ⟨1757, 1773, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_125 :
    b6r6b_03_evBoxOk 8 ⟨1773, 1789, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_126 :
    b6r6b_03_evBoxOk 8 ⟨1789, 1805, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_127 :
    b6r6b_03_evBoxOk 8 ⟨1805, 1821, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_128 :
    b6r6b_03_evBoxOk 8 ⟨1821, 1837, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_129 :
    b6r6b_03_evBoxOk 8 ⟨1837, 1853, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_130 :
    b6r6b_03_evBoxOk 8 ⟨1853, 1869, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_131 :
    b6r6b_03_evBoxOk 8 ⟨1869, 1885, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_132 :
    b6r6b_03_evBoxOk 8 ⟨1885, 1901, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_133 :
    b6r6b_03_evBoxOk 8 ⟨1901, 1917, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_134 :
    b6r6b_03_evBoxOk 8 ⟨1917, 1933, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_135 :
    b6r6b_03_evBoxOk 8 ⟨1933, 1949, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_136 :
    b6r6b_03_evBoxOk 8 ⟨1949, 1965, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_137 :
    b6r6b_03_evBoxOk 8 ⟨1965, 1981, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_138 :
    b6r6b_03_evBoxOk 8 ⟨1981, 1997, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_139 :
    b6r6b_03_evBoxOk 8 ⟨1997, 2013, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_140 :
    b6r6b_03_evBoxOk 8 ⟨2013, 2029, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_141 :
    b6r6b_03_evBoxOk 8 ⟨2029, 2045, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_142 :
    b6r6b_03_evBoxOk 8 ⟨2045, 2061, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_143 :
    b6r6b_03_evBoxOk 8 ⟨2061, 2093, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_144 :
    b6r6b_03_evBoxOk 8 ⟨2093, 2125, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_145 :
    b6r6b_03_evBoxOk 8 ⟨2125, 2157, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_146 :
    b6r6b_03_evBoxOk 8 ⟨2157, 2189, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_147 :
    b6r6b_03_evBoxOk 8 ⟨2189, 2221, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_148 :
    b6r6b_03_evBoxOk 8 ⟨2221, 2253, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_149 :
    b6r6b_03_evBoxOk 8 ⟨2253, 2285, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_150 :
    b6r6b_03_evBoxOk 8 ⟨2285, 2317, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_151 :
    b6r6b_03_evBoxOk 8 ⟨2317, 2349, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_152 :
    b6r6b_03_evBoxOk 8 ⟨2349, 2381, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_153 :
    b6r6b_03_evBoxOk 8 ⟨2381, 2413, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_154 :
    b6r6b_03_evBoxOk 8 ⟨2413, 2445, 128, 15, 5, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_155 :
    b6r6b_03_evBoxOk 8 ⟨2445, 2477, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_156 :
    b6r6b_03_evBoxOk 8 ⟨2477, 2509, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_157 :
    b6r6b_03_evBoxOk 8 ⟨2509, 2541, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_158 :
    b6r6b_03_evBoxOk 8 ⟨2541, 2573, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_159 :
    b6r6b_03_evBoxOk 8 ⟨2573, 2605, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_160 :
    b6r6b_03_evBoxOk 8 ⟨2605, 2637, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_161 :
    b6r6b_03_evBoxOk 8 ⟨2637, 2669, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_162 :
    b6r6b_03_evBoxOk 8 ⟨2669, 2701, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_163 :
    b6r6b_03_evBoxOk 8 ⟨2701, 2733, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_164 :
    b6r6b_03_evBoxOk 8 ⟨2733, 2765, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_165 :
    b6r6b_03_evBoxOk 8 ⟨2765, 2797, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_166 :
    b6r6b_03_evBoxOk 8 ⟨2797, 2829, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_167 :
    b6r6b_03_evBoxOk 8 ⟨2829, 2893, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_168 :
    b6r6b_03_evBoxOk 8 ⟨2893, 2957, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_169 :
    b6r6b_03_evBoxOk 8 ⟨2957, 3021, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_170 :
    b6r6b_03_evBoxOk 8 ⟨3021, 3085, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_171 :
    b6r6b_03_evBoxOk 8 ⟨3085, 3149, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_172 :
    b6r6b_03_evBoxOk 8 ⟨3149, 3213, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_173 :
    b6r6b_03_evBoxOk 8 ⟨3213, 3277, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_174 :
    b6r6b_03_evBoxOk 8 ⟨3277, 3341, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_175 :
    b6r6b_03_evBoxOk 8 ⟨3341, 3405, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_176 :
    b6r6b_03_evBoxOk 8 ⟨3405, 3469, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_177 :
    b6r6b_03_evBoxOk 8 ⟨3469, 3533, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_178 :
    b6r6b_03_evBoxOk 8 ⟨3533, 3597, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_179 :
    b6r6b_03_evBoxOk 8 ⟨3597, 3661, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_180 :
    b6r6b_03_evBoxOk 8 ⟨3661, 3725, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_181 :
    b6r6b_03_evBoxOk 8 ⟨3725, 3789, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_182 :
    b6r6b_03_evBoxOk 8 ⟨3789, 3853, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_183 :
    b6r6b_03_evBoxOk 8 ⟨3853, 3917, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_184 :
    b6r6b_03_evBoxOk 8 ⟨3917, 3981, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_185 :
    b6r6b_03_evBoxOk 8 ⟨3981, 4045, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_186 :
    b6r6b_03_evBoxOk 8 ⟨4045, 4173, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_187 :
    b6r6b_03_evBoxOk 8 ⟨4173, 4301, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_188 :
    b6r6b_03_evBoxOk 8 ⟨4301, 4429, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_189 :
    b6r6b_03_evBoxOk 8 ⟨4429, 4557, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_190 :
    b6r6b_03_evBoxOk 8 ⟨4557, 4685, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_191 :
    b6r6b_03_evBoxOk 8 ⟨4685, 4813, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_192 :
    b6r6b_03_evBoxOk 8 ⟨4813, 4941, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_193 :
    b6r6b_03_evBoxOk 8 ⟨4941, 5069, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_194 :
    b6r6b_03_evBoxOk 8 ⟨5069, 5197, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_195 :
    b6r6b_03_evBoxOk 8 ⟨5197, 5325, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_196 :
    b6r6b_03_evBoxOk 8 ⟨5325, 5453, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_197 :
    b6r6b_03_evBoxOk 8 ⟨5453, 5581, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_198 :
    b6r6b_03_evBoxOk 8 ⟨5581, 5709, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_199 :
    b6r6b_03_evBoxOk 8 ⟨5709, 5837, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_200 :
    b6r6b_03_evBoxOk 8 ⟨5837, 5965, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_201 :
    b6r6b_03_evBoxOk 8 ⟨5965, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r6b_03_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      1349 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      9 1 (b6r6b_03_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_59 <|
  hr
private theorem b6r6b_03_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      1693 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      1349 128 (b6r6b_03_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_119 <|
  hr
private theorem b6r6b_03_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      3661 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      1693 128 (b6r6b_03_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_179 <|
  hr
private theorem b6r6b_03_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      3661 128 b6r6b_03_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r6b_03_ev8_201 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r6b_03_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      8 48 1
      9 1 b6r6b_03_ev8_boxes = true :=
  b6r6b_03_ev8_ok_s0 <|
  b6r6b_03_ev8_ok_s1 <|
  b6r6b_03_ev8_ok_s2 <|
  b6r6b_03_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
