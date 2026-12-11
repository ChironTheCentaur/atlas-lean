/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0505baCore

/-!
# Mixed Even Chunk 4 for `[0.5165,0.51675]x[1.3925,1.393]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t05_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_05ba_ev8_0 :
    m9t05_05ba_evBoxOk 8 ⟨1152, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_1 :
    m9t05_05ba_evBoxOk 8 ⟨1153, 1154, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_2 :
    m9t05_05ba_evBoxOk 8 ⟨1154, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_3 :
    m9t05_05ba_evBoxOk 8 ⟨1155, 1156, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_4 :
    m9t05_05ba_evBoxOk 8 ⟨1156, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_5 :
    m9t05_05ba_evBoxOk 8 ⟨1157, 1158, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_6 :
    m9t05_05ba_evBoxOk 8 ⟨1158, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_7 :
    m9t05_05ba_evBoxOk 8 ⟨1159, 1160, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_8 :
    m9t05_05ba_evBoxOk 8 ⟨1160, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_9 :
    m9t05_05ba_evBoxOk 8 ⟨1161, 1163, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_10 :
    m9t05_05ba_evBoxOk 8 ⟨1163, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_11 :
    m9t05_05ba_evBoxOk 8 ⟨1165, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_12 :
    m9t05_05ba_evBoxOk 8 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_13 :
    m9t05_05ba_evBoxOk 8 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_14 :
    m9t05_05ba_evBoxOk 8 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_15 :
    m9t05_05ba_evBoxOk 8 ⟨1173, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_16 :
    m9t05_05ba_evBoxOk 8 ⟨1175, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_17 :
    m9t05_05ba_evBoxOk 8 ⟨1177, 1181, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_18 :
    m9t05_05ba_evBoxOk 8 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_19 :
    m9t05_05ba_evBoxOk 8 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_20 :
    m9t05_05ba_evBoxOk 8 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_21 :
    m9t05_05ba_evBoxOk 8 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_22 :
    m9t05_05ba_evBoxOk 8 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_23 :
    m9t05_05ba_evBoxOk 8 ⟨1201, 1205, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_24 :
    m9t05_05ba_evBoxOk 8 ⟨1205, 1209, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_25 :
    m9t05_05ba_evBoxOk 8 ⟨1209, 1213, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_26 :
    m9t05_05ba_evBoxOk 8 ⟨1213, 1217, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_27 :
    m9t05_05ba_evBoxOk 8 ⟨1217, 1221, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_28 :
    m9t05_05ba_evBoxOk 8 ⟨1221, 1225, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_29 :
    m9t05_05ba_evBoxOk 8 ⟨1225, 1229, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_30 :
    m9t05_05ba_evBoxOk 8 ⟨1229, 1233, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_31 :
    m9t05_05ba_evBoxOk 8 ⟨1233, 1237, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_32 :
    m9t05_05ba_evBoxOk 8 ⟨1237, 1241, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_33 :
    m9t05_05ba_evBoxOk 8 ⟨1241, 1245, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_34 :
    m9t05_05ba_evBoxOk 8 ⟨1245, 1249, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_35 :
    m9t05_05ba_evBoxOk 8 ⟨1249, 1253, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_36 :
    m9t05_05ba_evBoxOk 8 ⟨1253, 1257, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_37 :
    m9t05_05ba_evBoxOk 8 ⟨1257, 1261, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_38 :
    m9t05_05ba_evBoxOk 8 ⟨1261, 1265, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_39 :
    m9t05_05ba_evBoxOk 8 ⟨1265, 1269, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_40 :
    m9t05_05ba_evBoxOk 8 ⟨1269, 1273, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_41 :
    m9t05_05ba_evBoxOk 8 ⟨1273, 1277, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_42 :
    m9t05_05ba_evBoxOk 8 ⟨1277, 1281, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_43 :
    m9t05_05ba_evBoxOk 8 ⟨1281, 1285, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_44 :
    m9t05_05ba_evBoxOk 8 ⟨1285, 1289, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_45 :
    m9t05_05ba_evBoxOk 8 ⟨1289, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_46 :
    m9t05_05ba_evBoxOk 8 ⟨1293, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_47 :
    m9t05_05ba_evBoxOk 8 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_48 :
    m9t05_05ba_evBoxOk 8 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_49 :
    m9t05_05ba_evBoxOk 8 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_50 :
    m9t05_05ba_evBoxOk 8 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_51 :
    m9t05_05ba_evBoxOk 8 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_52 :
    m9t05_05ba_evBoxOk 8 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_53 :
    m9t05_05ba_evBoxOk 8 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_54 :
    m9t05_05ba_evBoxOk 8 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_55 :
    m9t05_05ba_evBoxOk 8 ⟨1329, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_56 :
    m9t05_05ba_evBoxOk 8 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_57 :
    m9t05_05ba_evBoxOk 8 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_58 :
    m9t05_05ba_evBoxOk 8 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_59 :
    m9t05_05ba_evBoxOk 8 ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_60 :
    m9t05_05ba_evBoxOk 8 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_61 :
    m9t05_05ba_evBoxOk 8 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_62 :
    m9t05_05ba_evBoxOk 8 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_63 :
    m9t05_05ba_evBoxOk 8 ⟨1347, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_64 :
    m9t05_05ba_evBoxOk 8 ⟨1349, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_65 :
    m9t05_05ba_evBoxOk 8 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_66 :
    m9t05_05ba_evBoxOk 8 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_67 :
    m9t05_05ba_evBoxOk 8 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_68 :
    m9t05_05ba_evBoxOk 8 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_69 :
    m9t05_05ba_evBoxOk 8 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_70 :
    m9t05_05ba_evBoxOk 8 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_71 :
    m9t05_05ba_evBoxOk 8 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_72 :
    m9t05_05ba_evBoxOk 8 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_73 :
    m9t05_05ba_evBoxOk 8 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_74 :
    m9t05_05ba_evBoxOk 8 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_75 :
    m9t05_05ba_evBoxOk 8 ⟨1371, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_76 :
    m9t05_05ba_evBoxOk 8 ⟨1373, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_77 :
    m9t05_05ba_evBoxOk 8 ⟨1375, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_78 :
    m9t05_05ba_evBoxOk 8 ⟨1377, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_79 :
    m9t05_05ba_evBoxOk 8 ⟨1379, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_80 :
    m9t05_05ba_evBoxOk 8 ⟨1381, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_81 :
    m9t05_05ba_evBoxOk 8 ⟨1383, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_82 :
    m9t05_05ba_evBoxOk 8 ⟨1385, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_83 :
    m9t05_05ba_evBoxOk 8 ⟨1387, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_84 :
    m9t05_05ba_evBoxOk 8 ⟨1389, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_85 :
    m9t05_05ba_evBoxOk 8 ⟨1391, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_86 :
    m9t05_05ba_evBoxOk 8 ⟨1393, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_87 :
    m9t05_05ba_evBoxOk 8 ⟨1395, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_88 :
    m9t05_05ba_evBoxOk 8 ⟨1397, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_89 :
    m9t05_05ba_evBoxOk 8 ⟨1399, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_90 :
    m9t05_05ba_evBoxOk 8 ⟨1401, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_91 :
    m9t05_05ba_evBoxOk 8 ⟨1403, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_92 :
    m9t05_05ba_evBoxOk 8 ⟨1405, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_93 :
    m9t05_05ba_evBoxOk 8 ⟨1407, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_94 :
    m9t05_05ba_evBoxOk 8 ⟨1409, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_95 :
    m9t05_05ba_evBoxOk 8 ⟨1411, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_96 :
    m9t05_05ba_evBoxOk 8 ⟨1413, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_97 :
    m9t05_05ba_evBoxOk 8 ⟨1415, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_98 :
    m9t05_05ba_evBoxOk 8 ⟨1417, 1421, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_99 :
    m9t05_05ba_evBoxOk 8 ⟨1421, 1425, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_100 :
    m9t05_05ba_evBoxOk 8 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_101 :
    m9t05_05ba_evBoxOk 8 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_102 :
    m9t05_05ba_evBoxOk 8 ⟨1433, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_103 :
    m9t05_05ba_evBoxOk 8 ⟨1437, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_104 :
    m9t05_05ba_evBoxOk 8 ⟨1441, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_105 :
    m9t05_05ba_evBoxOk 8 ⟨1445, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_106 :
    m9t05_05ba_evBoxOk 8 ⟨1449, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_107 :
    m9t05_05ba_evBoxOk 8 ⟨1453, 1457, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_108 :
    m9t05_05ba_evBoxOk 8 ⟨1457, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_109 :
    m9t05_05ba_evBoxOk 8 ⟨1461, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_110 :
    m9t05_05ba_evBoxOk 8 ⟨1465, 1469, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_111 :
    m9t05_05ba_evBoxOk 8 ⟨1469, 1473, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_112 :
    m9t05_05ba_evBoxOk 8 ⟨1473, 1477, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_113 :
    m9t05_05ba_evBoxOk 8 ⟨1477, 1481, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_114 :
    m9t05_05ba_evBoxOk 8 ⟨1481, 1485, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_115 :
    m9t05_05ba_evBoxOk 8 ⟨1485, 1489, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_116 :
    m9t05_05ba_evBoxOk 8 ⟨1489, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_117 :
    m9t05_05ba_evBoxOk 8 ⟨1493, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_118 :
    m9t05_05ba_evBoxOk 8 ⟨1497, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_119 :
    m9t05_05ba_evBoxOk 8 ⟨1501, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_120 :
    m9t05_05ba_evBoxOk 8 ⟨1505, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_121 :
    m9t05_05ba_evBoxOk 8 ⟨1509, 1517, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_122 :
    m9t05_05ba_evBoxOk 8 ⟨1517, 1525, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_123 :
    m9t05_05ba_evBoxOk 8 ⟨1525, 1533, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_124 :
    m9t05_05ba_evBoxOk 8 ⟨1533, 1541, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_125 :
    m9t05_05ba_evBoxOk 8 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_126 :
    m9t05_05ba_evBoxOk 8 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_127 :
    m9t05_05ba_evBoxOk 8 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_128 :
    m9t05_05ba_evBoxOk 8 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_129 :
    m9t05_05ba_evBoxOk 8 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_130 :
    m9t05_05ba_evBoxOk 8 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_131 :
    m9t05_05ba_evBoxOk 8 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_132 :
    m9t05_05ba_evBoxOk 8 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_133 :
    m9t05_05ba_evBoxOk 8 ⟨1605, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_134 :
    m9t05_05ba_evBoxOk 8 ⟨1613, 1621, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_135 :
    m9t05_05ba_evBoxOk 8 ⟨1621, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_136 :
    m9t05_05ba_evBoxOk 8 ⟨1629, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_137 :
    m9t05_05ba_evBoxOk 8 ⟨1637, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_138 :
    m9t05_05ba_evBoxOk 8 ⟨1645, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_139 :
    m9t05_05ba_evBoxOk 8 ⟨1653, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_140 :
    m9t05_05ba_evBoxOk 8 ⟨1661, 1669, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_141 :
    m9t05_05ba_evBoxOk 8 ⟨1669, 1677, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_142 :
    m9t05_05ba_evBoxOk 8 ⟨1677, 1685, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_143 :
    m9t05_05ba_evBoxOk 8 ⟨1685, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_144 :
    m9t05_05ba_evBoxOk 8 ⟨1693, 1701, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_145 :
    m9t05_05ba_evBoxOk 8 ⟨1701, 1717, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_146 :
    m9t05_05ba_evBoxOk 8 ⟨1717, 1733, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_147 :
    m9t05_05ba_evBoxOk 8 ⟨1733, 1749, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_148 :
    m9t05_05ba_evBoxOk 8 ⟨1749, 1765, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_149 :
    m9t05_05ba_evBoxOk 8 ⟨1765, 1781, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_150 :
    m9t05_05ba_evBoxOk 8 ⟨1781, 1797, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_151 :
    m9t05_05ba_evBoxOk 8 ⟨1797, 1813, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_152 :
    m9t05_05ba_evBoxOk 8 ⟨1813, 1829, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_153 :
    m9t05_05ba_evBoxOk 8 ⟨1829, 1845, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_154 :
    m9t05_05ba_evBoxOk 8 ⟨1845, 1861, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_155 :
    m9t05_05ba_evBoxOk 8 ⟨1861, 1877, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_156 :
    m9t05_05ba_evBoxOk 8 ⟨1877, 1893, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_157 :
    m9t05_05ba_evBoxOk 8 ⟨1893, 1909, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_158 :
    m9t05_05ba_evBoxOk 8 ⟨1909, 1925, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_159 :
    m9t05_05ba_evBoxOk 8 ⟨1925, 1941, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_160 :
    m9t05_05ba_evBoxOk 8 ⟨1941, 1957, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_161 :
    m9t05_05ba_evBoxOk 8 ⟨1957, 1973, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_162 :
    m9t05_05ba_evBoxOk 8 ⟨1973, 1989, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_163 :
    m9t05_05ba_evBoxOk 8 ⟨1989, 2005, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_164 :
    m9t05_05ba_evBoxOk 8 ⟨2005, 2037, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_165 :
    m9t05_05ba_evBoxOk 8 ⟨2037, 2069, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_166 :
    m9t05_05ba_evBoxOk 8 ⟨2069, 2101, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_167 :
    m9t05_05ba_evBoxOk 8 ⟨2101, 2133, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_168 :
    m9t05_05ba_evBoxOk 8 ⟨2133, 2165, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_169 :
    m9t05_05ba_evBoxOk 8 ⟨2165, 2197, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_170 :
    m9t05_05ba_evBoxOk 8 ⟨2197, 2229, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_171 :
    m9t05_05ba_evBoxOk 8 ⟨2229, 2261, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_172 :
    m9t05_05ba_evBoxOk 8 ⟨2261, 2293, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_173 :
    m9t05_05ba_evBoxOk 8 ⟨2293, 2325, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_174 :
    m9t05_05ba_evBoxOk 8 ⟨2325, 2357, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_175 :
    m9t05_05ba_evBoxOk 8 ⟨2357, 2389, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_176 :
    m9t05_05ba_evBoxOk 8 ⟨2389, 2421, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_177 :
    m9t05_05ba_evBoxOk 8 ⟨2421, 2453, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_178 :
    m9t05_05ba_evBoxOk 8 ⟨2453, 2485, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_179 :
    m9t05_05ba_evBoxOk 8 ⟨2485, 2549, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_180 :
    m9t05_05ba_evBoxOk 8 ⟨2549, 2613, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_181 :
    m9t05_05ba_evBoxOk 8 ⟨2613, 2677, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_182 :
    m9t05_05ba_evBoxOk 8 ⟨2677, 2741, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_183 :
    m9t05_05ba_evBoxOk 8 ⟨2741, 2805, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_184 :
    m9t05_05ba_evBoxOk 8 ⟨2805, 2869, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_185 :
    m9t05_05ba_evBoxOk 8 ⟨2869, 2933, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_186 :
    m9t05_05ba_evBoxOk 8 ⟨2933, 2997, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_187 :
    m9t05_05ba_evBoxOk 8 ⟨2997, 3061, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_188 :
    m9t05_05ba_evBoxOk 8 ⟨3061, 3125, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_189 :
    m9t05_05ba_evBoxOk 8 ⟨3125, 3189, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_190 :
    m9t05_05ba_evBoxOk 8 ⟨3189, 3253, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_191 :
    m9t05_05ba_evBoxOk 8 ⟨3253, 3317, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_192 :
    m9t05_05ba_evBoxOk 8 ⟨3317, 3381, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_193 :
    m9t05_05ba_evBoxOk 8 ⟨3381, 3509, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_194 :
    m9t05_05ba_evBoxOk 8 ⟨3509, 3637, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_195 :
    m9t05_05ba_evBoxOk 8 ⟨3637, 3765, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_196 :
    m9t05_05ba_evBoxOk 8 ⟨3765, 3893, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_197 :
    m9t05_05ba_evBoxOk 8 ⟨3893, 4021, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_198 :
    m9t05_05ba_evBoxOk 8 ⟨4021, 4149, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_199 :
    m9t05_05ba_evBoxOk 8 ⟨4149, 4277, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_200 :
    m9t05_05ba_evBoxOk 8 ⟨4277, 4405, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_201 :
    m9t05_05ba_evBoxOk 8 ⟨4405, 4533, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_202 :
    m9t05_05ba_evBoxOk 8 ⟨4533, 4661, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_203 :
    m9t05_05ba_evBoxOk 8 ⟨4661, 4789, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_204 :
    m9t05_05ba_evBoxOk 8 ⟨4789, 4917, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_205 :
    m9t05_05ba_evBoxOk 8 ⟨4917, 5045, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_206 :
    m9t05_05ba_evBoxOk 8 ⟨5045, 5173, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_207 :
    m9t05_05ba_evBoxOk 8 ⟨5173, 5301, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_208 :
    m9t05_05ba_evBoxOk 8 ⟨5301, 5429, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_209 :
    m9t05_05ba_evBoxOk 8 ⟨5429, 5557, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_210 :
    m9t05_05ba_evBoxOk 8 ⟨5557, 5685, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_211 :
    m9t05_05ba_evBoxOk 8 ⟨5685, 5941, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_212 :
    m9t05_05ba_evBoxOk 8 ⟨5941, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      1341 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      9 1 (m9t05_05ba_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_59 <|
  hr
private theorem m9t05_05ba_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      1505 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      1341 128 (m9t05_05ba_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_119 <|
  hr
private theorem m9t05_05ba_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      2549 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      1505 128 (m9t05_05ba_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_179 <|
  hr
private theorem m9t05_05ba_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      2549 128 m9t05_05ba_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev8_212 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05_05ba_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      8 48 1
      9 1 m9t05_05ba_ev8_boxes = true :=
  m9t05_05ba_ev8_ok_s0 <|
  m9t05_05ba_ev8_ok_s1 <|
  m9t05_05ba_ev8_ok_s2 <|
  m9t05_05ba_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
