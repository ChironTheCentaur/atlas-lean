/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0600bCore

/-!
# Mixed Even Chunk 4 for `[0.5155,0.516]x[1.394,1.3945]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t06_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_00b_ev8_0 :
    m9t06_00b_evBoxOk 8 ⟨1152, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_1 :
    m9t06_00b_evBoxOk 8 ⟨1153, 1154, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_2 :
    m9t06_00b_evBoxOk 8 ⟨1154, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_3 :
    m9t06_00b_evBoxOk 8 ⟨1155, 1156, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_4 :
    m9t06_00b_evBoxOk 8 ⟨1156, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_5 :
    m9t06_00b_evBoxOk 8 ⟨1157, 1159, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_6 :
    m9t06_00b_evBoxOk 8 ⟨1159, 1161, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_7 :
    m9t06_00b_evBoxOk 8 ⟨1161, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_8 :
    m9t06_00b_evBoxOk 8 ⟨1163, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_9 :
    m9t06_00b_evBoxOk 8 ⟨1165, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_10 :
    m9t06_00b_evBoxOk 8 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_11 :
    m9t06_00b_evBoxOk 8 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_12 :
    m9t06_00b_evBoxOk 8 ⟨1171, 1175, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_13 :
    m9t06_00b_evBoxOk 8 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_14 :
    m9t06_00b_evBoxOk 8 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_15 :
    m9t06_00b_evBoxOk 8 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_16 :
    m9t06_00b_evBoxOk 8 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_17 :
    m9t06_00b_evBoxOk 8 ⟨1191, 1195, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_18 :
    m9t06_00b_evBoxOk 8 ⟨1195, 1199, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_19 :
    m9t06_00b_evBoxOk 8 ⟨1199, 1203, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_20 :
    m9t06_00b_evBoxOk 8 ⟨1203, 1207, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_21 :
    m9t06_00b_evBoxOk 8 ⟨1207, 1211, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_22 :
    m9t06_00b_evBoxOk 8 ⟨1211, 1215, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_23 :
    m9t06_00b_evBoxOk 8 ⟨1215, 1219, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_24 :
    m9t06_00b_evBoxOk 8 ⟨1219, 1223, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_25 :
    m9t06_00b_evBoxOk 8 ⟨1223, 1227, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_26 :
    m9t06_00b_evBoxOk 8 ⟨1227, 1231, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_27 :
    m9t06_00b_evBoxOk 8 ⟨1231, 1235, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_28 :
    m9t06_00b_evBoxOk 8 ⟨1235, 1239, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_29 :
    m9t06_00b_evBoxOk 8 ⟨1239, 1243, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_30 :
    m9t06_00b_evBoxOk 8 ⟨1243, 1247, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_31 :
    m9t06_00b_evBoxOk 8 ⟨1247, 1251, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_32 :
    m9t06_00b_evBoxOk 8 ⟨1251, 1255, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_33 :
    m9t06_00b_evBoxOk 8 ⟨1255, 1259, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_34 :
    m9t06_00b_evBoxOk 8 ⟨1259, 1263, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_35 :
    m9t06_00b_evBoxOk 8 ⟨1263, 1267, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_36 :
    m9t06_00b_evBoxOk 8 ⟨1267, 1271, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_37 :
    m9t06_00b_evBoxOk 8 ⟨1271, 1275, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_38 :
    m9t06_00b_evBoxOk 8 ⟨1275, 1279, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_39 :
    m9t06_00b_evBoxOk 8 ⟨1279, 1283, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_40 :
    m9t06_00b_evBoxOk 8 ⟨1283, 1287, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_41 :
    m9t06_00b_evBoxOk 8 ⟨1287, 1291, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_42 :
    m9t06_00b_evBoxOk 8 ⟨1291, 1295, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_43 :
    m9t06_00b_evBoxOk 8 ⟨1295, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_44 :
    m9t06_00b_evBoxOk 8 ⟨1299, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_45 :
    m9t06_00b_evBoxOk 8 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_46 :
    m9t06_00b_evBoxOk 8 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_47 :
    m9t06_00b_evBoxOk 8 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_48 :
    m9t06_00b_evBoxOk 8 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_49 :
    m9t06_00b_evBoxOk 8 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_50 :
    m9t06_00b_evBoxOk 8 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_51 :
    m9t06_00b_evBoxOk 8 ⟨1327, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_52 :
    m9t06_00b_evBoxOk 8 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_53 :
    m9t06_00b_evBoxOk 8 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_54 :
    m9t06_00b_evBoxOk 8 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_55 :
    m9t06_00b_evBoxOk 8 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_56 :
    m9t06_00b_evBoxOk 8 ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_57 :
    m9t06_00b_evBoxOk 8 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_58 :
    m9t06_00b_evBoxOk 8 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_59 :
    m9t06_00b_evBoxOk 8 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_60 :
    m9t06_00b_evBoxOk 8 ⟨1347, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_61 :
    m9t06_00b_evBoxOk 8 ⟨1349, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_62 :
    m9t06_00b_evBoxOk 8 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_63 :
    m9t06_00b_evBoxOk 8 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_64 :
    m9t06_00b_evBoxOk 8 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_65 :
    m9t06_00b_evBoxOk 8 ⟨1357, 1359, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_66 :
    m9t06_00b_evBoxOk 8 ⟨1359, 1361, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_67 :
    m9t06_00b_evBoxOk 8 ⟨1361, 1363, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_68 :
    m9t06_00b_evBoxOk 8 ⟨1363, 1365, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_69 :
    m9t06_00b_evBoxOk 8 ⟨1365, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_70 :
    m9t06_00b_evBoxOk 8 ⟨1367, 1369, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_71 :
    m9t06_00b_evBoxOk 8 ⟨1369, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_72 :
    m9t06_00b_evBoxOk 8 ⟨1371, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_73 :
    m9t06_00b_evBoxOk 8 ⟨1373, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_74 :
    m9t06_00b_evBoxOk 8 ⟨1375, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_75 :
    m9t06_00b_evBoxOk 8 ⟨1377, 1379, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_76 :
    m9t06_00b_evBoxOk 8 ⟨1379, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_77 :
    m9t06_00b_evBoxOk 8 ⟨1381, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_78 :
    m9t06_00b_evBoxOk 8 ⟨1383, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_79 :
    m9t06_00b_evBoxOk 8 ⟨1385, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_80 :
    m9t06_00b_evBoxOk 8 ⟨1387, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_81 :
    m9t06_00b_evBoxOk 8 ⟨1389, 1391, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_82 :
    m9t06_00b_evBoxOk 8 ⟨1391, 1393, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_83 :
    m9t06_00b_evBoxOk 8 ⟨1393, 1395, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_84 :
    m9t06_00b_evBoxOk 8 ⟨1395, 1397, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_85 :
    m9t06_00b_evBoxOk 8 ⟨1397, 1399, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_86 :
    m9t06_00b_evBoxOk 8 ⟨1399, 1401, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_87 :
    m9t06_00b_evBoxOk 8 ⟨1401, 1403, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_88 :
    m9t06_00b_evBoxOk 8 ⟨1403, 1405, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_89 :
    m9t06_00b_evBoxOk 8 ⟨1405, 1407, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_90 :
    m9t06_00b_evBoxOk 8 ⟨1407, 1409, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_91 :
    m9t06_00b_evBoxOk 8 ⟨1409, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_92 :
    m9t06_00b_evBoxOk 8 ⟨1411, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_93 :
    m9t06_00b_evBoxOk 8 ⟨1413, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_94 :
    m9t06_00b_evBoxOk 8 ⟨1415, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_95 :
    m9t06_00b_evBoxOk 8 ⟨1417, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_96 :
    m9t06_00b_evBoxOk 8 ⟨1419, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_97 :
    m9t06_00b_evBoxOk 8 ⟨1421, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_98 :
    m9t06_00b_evBoxOk 8 ⟨1423, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_99 :
    m9t06_00b_evBoxOk 8 ⟨1425, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_100 :
    m9t06_00b_evBoxOk 8 ⟨1427, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_101 :
    m9t06_00b_evBoxOk 8 ⟨1429, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_102 :
    m9t06_00b_evBoxOk 8 ⟨1431, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_103 :
    m9t06_00b_evBoxOk 8 ⟨1433, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_104 :
    m9t06_00b_evBoxOk 8 ⟨1435, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_105 :
    m9t06_00b_evBoxOk 8 ⟨1437, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_106 :
    m9t06_00b_evBoxOk 8 ⟨1439, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_107 :
    m9t06_00b_evBoxOk 8 ⟨1441, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_108 :
    m9t06_00b_evBoxOk 8 ⟨1443, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_109 :
    m9t06_00b_evBoxOk 8 ⟨1445, 1447, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_110 :
    m9t06_00b_evBoxOk 8 ⟨1447, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_111 :
    m9t06_00b_evBoxOk 8 ⟨1449, 1451, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_112 :
    m9t06_00b_evBoxOk 8 ⟨1451, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_113 :
    m9t06_00b_evBoxOk 8 ⟨1453, 1455, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_114 :
    m9t06_00b_evBoxOk 8 ⟨1455, 1457, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_115 :
    m9t06_00b_evBoxOk 8 ⟨1457, 1459, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_116 :
    m9t06_00b_evBoxOk 8 ⟨1459, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_117 :
    m9t06_00b_evBoxOk 8 ⟨1461, 1463, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_118 :
    m9t06_00b_evBoxOk 8 ⟨1463, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_119 :
    m9t06_00b_evBoxOk 8 ⟨1465, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_120 :
    m9t06_00b_evBoxOk 8 ⟨1467, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_121 :
    m9t06_00b_evBoxOk 8 ⟨1469, 1471, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_122 :
    m9t06_00b_evBoxOk 8 ⟨1471, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_123 :
    m9t06_00b_evBoxOk 8 ⟨1473, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_124 :
    m9t06_00b_evBoxOk 8 ⟨1475, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_125 :
    m9t06_00b_evBoxOk 8 ⟨1477, 1479, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_126 :
    m9t06_00b_evBoxOk 8 ⟨1479, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_127 :
    m9t06_00b_evBoxOk 8 ⟨1481, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_128 :
    m9t06_00b_evBoxOk 8 ⟨1483, 1485, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_129 :
    m9t06_00b_evBoxOk 8 ⟨1485, 1487, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_130 :
    m9t06_00b_evBoxOk 8 ⟨1487, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_131 :
    m9t06_00b_evBoxOk 8 ⟨1489, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_132 :
    m9t06_00b_evBoxOk 8 ⟨1491, 1493, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_133 :
    m9t06_00b_evBoxOk 8 ⟨1493, 1495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_134 :
    m9t06_00b_evBoxOk 8 ⟨1495, 1499, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_135 :
    m9t06_00b_evBoxOk 8 ⟨1499, 1503, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_136 :
    m9t06_00b_evBoxOk 8 ⟨1503, 1507, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_137 :
    m9t06_00b_evBoxOk 8 ⟨1507, 1511, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_138 :
    m9t06_00b_evBoxOk 8 ⟨1511, 1515, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_139 :
    m9t06_00b_evBoxOk 8 ⟨1515, 1519, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_140 :
    m9t06_00b_evBoxOk 8 ⟨1519, 1523, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_141 :
    m9t06_00b_evBoxOk 8 ⟨1523, 1527, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_142 :
    m9t06_00b_evBoxOk 8 ⟨1527, 1531, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_143 :
    m9t06_00b_evBoxOk 8 ⟨1531, 1535, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_144 :
    m9t06_00b_evBoxOk 8 ⟨1535, 1539, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_145 :
    m9t06_00b_evBoxOk 8 ⟨1539, 1543, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_146 :
    m9t06_00b_evBoxOk 8 ⟨1543, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_147 :
    m9t06_00b_evBoxOk 8 ⟨1547, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_148 :
    m9t06_00b_evBoxOk 8 ⟨1551, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_149 :
    m9t06_00b_evBoxOk 8 ⟨1555, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_150 :
    m9t06_00b_evBoxOk 8 ⟨1559, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_151 :
    m9t06_00b_evBoxOk 8 ⟨1563, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_152 :
    m9t06_00b_evBoxOk 8 ⟨1567, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_153 :
    m9t06_00b_evBoxOk 8 ⟨1571, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_154 :
    m9t06_00b_evBoxOk 8 ⟨1575, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_155 :
    m9t06_00b_evBoxOk 8 ⟨1579, 1587, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_156 :
    m9t06_00b_evBoxOk 8 ⟨1587, 1595, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_157 :
    m9t06_00b_evBoxOk 8 ⟨1595, 1603, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_158 :
    m9t06_00b_evBoxOk 8 ⟨1603, 1611, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_159 :
    m9t06_00b_evBoxOk 8 ⟨1611, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_160 :
    m9t06_00b_evBoxOk 8 ⟨1619, 1627, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_161 :
    m9t06_00b_evBoxOk 8 ⟨1627, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_162 :
    m9t06_00b_evBoxOk 8 ⟨1635, 1643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_163 :
    m9t06_00b_evBoxOk 8 ⟨1643, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_164 :
    m9t06_00b_evBoxOk 8 ⟨1651, 1659, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_165 :
    m9t06_00b_evBoxOk 8 ⟨1659, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_166 :
    m9t06_00b_evBoxOk 8 ⟨1667, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_167 :
    m9t06_00b_evBoxOk 8 ⟨1675, 1683, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_168 :
    m9t06_00b_evBoxOk 8 ⟨1683, 1691, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_169 :
    m9t06_00b_evBoxOk 8 ⟨1691, 1699, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_170 :
    m9t06_00b_evBoxOk 8 ⟨1699, 1707, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_171 :
    m9t06_00b_evBoxOk 8 ⟨1707, 1715, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_172 :
    m9t06_00b_evBoxOk 8 ⟨1715, 1723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_173 :
    m9t06_00b_evBoxOk 8 ⟨1723, 1731, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_174 :
    m9t06_00b_evBoxOk 8 ⟨1731, 1739, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_175 :
    m9t06_00b_evBoxOk 8 ⟨1739, 1747, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_176 :
    m9t06_00b_evBoxOk 8 ⟨1747, 1763, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_177 :
    m9t06_00b_evBoxOk 8 ⟨1763, 1779, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_178 :
    m9t06_00b_evBoxOk 8 ⟨1779, 1795, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_179 :
    m9t06_00b_evBoxOk 8 ⟨1795, 1811, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_180 :
    m9t06_00b_evBoxOk 8 ⟨1811, 1827, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_181 :
    m9t06_00b_evBoxOk 8 ⟨1827, 1843, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_182 :
    m9t06_00b_evBoxOk 8 ⟨1843, 1859, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_183 :
    m9t06_00b_evBoxOk 8 ⟨1859, 1875, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_184 :
    m9t06_00b_evBoxOk 8 ⟨1875, 1891, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_185 :
    m9t06_00b_evBoxOk 8 ⟨1891, 1907, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_186 :
    m9t06_00b_evBoxOk 8 ⟨1907, 1923, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_187 :
    m9t06_00b_evBoxOk 8 ⟨1923, 1939, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_188 :
    m9t06_00b_evBoxOk 8 ⟨1939, 1955, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_189 :
    m9t06_00b_evBoxOk 8 ⟨1955, 1971, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_190 :
    m9t06_00b_evBoxOk 8 ⟨1971, 1987, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_191 :
    m9t06_00b_evBoxOk 8 ⟨1987, 2003, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_192 :
    m9t06_00b_evBoxOk 8 ⟨2003, 2019, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_193 :
    m9t06_00b_evBoxOk 8 ⟨2019, 2035, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_194 :
    m9t06_00b_evBoxOk 8 ⟨2035, 2051, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_195 :
    m9t06_00b_evBoxOk 8 ⟨2051, 2067, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_196 :
    m9t06_00b_evBoxOk 8 ⟨2067, 2083, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_197 :
    m9t06_00b_evBoxOk 8 ⟨2083, 2099, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_198 :
    m9t06_00b_evBoxOk 8 ⟨2099, 2115, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_199 :
    m9t06_00b_evBoxOk 8 ⟨2115, 2131, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_200 :
    m9t06_00b_evBoxOk 8 ⟨2131, 2147, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_201 :
    m9t06_00b_evBoxOk 8 ⟨2147, 2179, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_202 :
    m9t06_00b_evBoxOk 8 ⟨2179, 2211, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_203 :
    m9t06_00b_evBoxOk 8 ⟨2211, 2243, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_204 :
    m9t06_00b_evBoxOk 8 ⟨2243, 2275, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_205 :
    m9t06_00b_evBoxOk 8 ⟨2275, 2307, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_206 :
    m9t06_00b_evBoxOk 8 ⟨2307, 2339, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_207 :
    m9t06_00b_evBoxOk 8 ⟨2339, 2371, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_208 :
    m9t06_00b_evBoxOk 8 ⟨2371, 2403, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_209 :
    m9t06_00b_evBoxOk 8 ⟨2403, 2435, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_210 :
    m9t06_00b_evBoxOk 8 ⟨2435, 2467, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_211 :
    m9t06_00b_evBoxOk 8 ⟨2467, 2499, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_212 :
    m9t06_00b_evBoxOk 8 ⟨2499, 2531, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_213 :
    m9t06_00b_evBoxOk 8 ⟨2531, 2563, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_214 :
    m9t06_00b_evBoxOk 8 ⟨2563, 2595, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_215 :
    m9t06_00b_evBoxOk 8 ⟨2595, 2627, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_216 :
    m9t06_00b_evBoxOk 8 ⟨2627, 2659, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_217 :
    m9t06_00b_evBoxOk 8 ⟨2659, 2691, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_218 :
    m9t06_00b_evBoxOk 8 ⟨2691, 2723, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_219 :
    m9t06_00b_evBoxOk 8 ⟨2723, 2755, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_220 :
    m9t06_00b_evBoxOk 8 ⟨2755, 2819, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_221 :
    m9t06_00b_evBoxOk 8 ⟨2819, 2883, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_222 :
    m9t06_00b_evBoxOk 8 ⟨2883, 2947, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_223 :
    m9t06_00b_evBoxOk 8 ⟨2947, 3011, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_224 :
    m9t06_00b_evBoxOk 8 ⟨3011, 3075, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_225 :
    m9t06_00b_evBoxOk 8 ⟨3075, 3139, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_226 :
    m9t06_00b_evBoxOk 8 ⟨3139, 3203, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_227 :
    m9t06_00b_evBoxOk 8 ⟨3203, 3267, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_228 :
    m9t06_00b_evBoxOk 8 ⟨3267, 3331, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_229 :
    m9t06_00b_evBoxOk 8 ⟨3331, 3395, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_230 :
    m9t06_00b_evBoxOk 8 ⟨3395, 3459, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_231 :
    m9t06_00b_evBoxOk 8 ⟨3459, 3523, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_232 :
    m9t06_00b_evBoxOk 8 ⟨3523, 3587, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_233 :
    m9t06_00b_evBoxOk 8 ⟨3587, 3651, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_234 :
    m9t06_00b_evBoxOk 8 ⟨3651, 3715, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_235 :
    m9t06_00b_evBoxOk 8 ⟨3715, 3843, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_236 :
    m9t06_00b_evBoxOk 8 ⟨3843, 3971, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_237 :
    m9t06_00b_evBoxOk 8 ⟨3971, 4099, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_238 :
    m9t06_00b_evBoxOk 8 ⟨4099, 4227, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_239 :
    m9t06_00b_evBoxOk 8 ⟨4227, 4355, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_240 :
    m9t06_00b_evBoxOk 8 ⟨4355, 4483, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_241 :
    m9t06_00b_evBoxOk 8 ⟨4483, 4611, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_242 :
    m9t06_00b_evBoxOk 8 ⟨4611, 4739, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_243 :
    m9t06_00b_evBoxOk 8 ⟨4739, 4867, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_244 :
    m9t06_00b_evBoxOk 8 ⟨4867, 4995, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_245 :
    m9t06_00b_evBoxOk 8 ⟨4995, 5123, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_246 :
    m9t06_00b_evBoxOk 8 ⟨5123, 5251, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_247 :
    m9t06_00b_evBoxOk 8 ⟨5251, 5379, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_248 :
    m9t06_00b_evBoxOk 8 ⟨5379, 5507, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_249 :
    m9t06_00b_evBoxOk 8 ⟨5507, 5635, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_250 :
    m9t06_00b_evBoxOk 8 ⟨5635, 5763, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_251 :
    m9t06_00b_evBoxOk 8 ⟨5763, 5891, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_252 :
    m9t06_00b_evBoxOk 8 ⟨11782, 12035, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_253 :
    m9t06_00b_evBoxOk 8 ⟨12035, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_00b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      1347 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      9 1 (m9t06_00b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_59 <|
  hr
private theorem m9t06_00b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      1467 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      1347 128 (m9t06_00b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_119 <|
  hr
private theorem m9t06_00b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      1811 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      1467 128 (m9t06_00b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_179 <|
  hr
private theorem m9t06_00b_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      4355 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      1811 128 (m9t06_00b_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_239 <|
  hr
private theorem m9t06_00b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      4355 128 m9t06_00b_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_00b_ev8_253 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t06_00b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00b_m11 m9t06_00b_m12 m9t06_00b_m22
      m9t06_00b_m11Col m9t06_00b_m12Col m9t06_00b_m22Col
      m9t06_00b_hsI m9t06_00b_hσI m9t06_00b_heI
      8 48 1
      9 1 m9t06_00b_ev8_boxes = true :=
  m9t06_00b_ev8_ok_s0 <|
  m9t06_00b_ev8_ok_s1 <|
  m9t06_00b_ev8_ok_s2 <|
  m9t06_00b_ev8_ok_s3 <|
  m9t06_00b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
