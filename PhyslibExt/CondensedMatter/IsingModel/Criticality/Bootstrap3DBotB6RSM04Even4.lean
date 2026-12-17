/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM04Core

/-!
# Mixed Even Chunk 4 for `[0.517625,0.51775]x[1.3995,1.3997]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6rsm_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_04_ev8_0 :
    b6rsm_04_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_1 :
    b6rsm_04_evBoxOk 8 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_2 :
    b6rsm_04_evBoxOk 8 ⟨578, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_3 :
    b6rsm_04_evBoxOk 8 ⟨579, 580, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_4 :
    b6rsm_04_evBoxOk 8 ⟨580, 581, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_5 :
    b6rsm_04_evBoxOk 8 ⟨1162, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_6 :
    b6rsm_04_evBoxOk 8 ⟨1163, 1164, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_7 :
    b6rsm_04_evBoxOk 8 ⟨1164, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_8 :
    b6rsm_04_evBoxOk 8 ⟨1165, 1167, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_9 :
    b6rsm_04_evBoxOk 8 ⟨1167, 1169, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_10 :
    b6rsm_04_evBoxOk 8 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_11 :
    b6rsm_04_evBoxOk 8 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_12 :
    b6rsm_04_evBoxOk 8 ⟨1173, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_13 :
    b6rsm_04_evBoxOk 8 ⟨1175, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_14 :
    b6rsm_04_evBoxOk 8 ⟨1177, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_15 :
    b6rsm_04_evBoxOk 8 ⟨1179, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_16 :
    b6rsm_04_evBoxOk 8 ⟨1181, 1183, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_17 :
    b6rsm_04_evBoxOk 8 ⟨1183, 1187, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_18 :
    b6rsm_04_evBoxOk 8 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_19 :
    b6rsm_04_evBoxOk 8 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_20 :
    b6rsm_04_evBoxOk 8 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_21 :
    b6rsm_04_evBoxOk 8 ⟨1199, 1203, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_22 :
    b6rsm_04_evBoxOk 8 ⟨1203, 1207, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_23 :
    b6rsm_04_evBoxOk 8 ⟨1207, 1211, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_24 :
    b6rsm_04_evBoxOk 8 ⟨1211, 1215, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_25 :
    b6rsm_04_evBoxOk 8 ⟨1215, 1219, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_26 :
    b6rsm_04_evBoxOk 8 ⟨1219, 1223, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_27 :
    b6rsm_04_evBoxOk 8 ⟨1223, 1227, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_28 :
    b6rsm_04_evBoxOk 8 ⟨1227, 1231, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_29 :
    b6rsm_04_evBoxOk 8 ⟨1231, 1235, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_30 :
    b6rsm_04_evBoxOk 8 ⟨1235, 1239, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_31 :
    b6rsm_04_evBoxOk 8 ⟨1239, 1243, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_32 :
    b6rsm_04_evBoxOk 8 ⟨1243, 1247, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_33 :
    b6rsm_04_evBoxOk 8 ⟨1247, 1251, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_34 :
    b6rsm_04_evBoxOk 8 ⟨1251, 1255, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_35 :
    b6rsm_04_evBoxOk 8 ⟨1255, 1259, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_36 :
    b6rsm_04_evBoxOk 8 ⟨1259, 1263, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_37 :
    b6rsm_04_evBoxOk 8 ⟨1263, 1267, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_38 :
    b6rsm_04_evBoxOk 8 ⟨1267, 1271, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_39 :
    b6rsm_04_evBoxOk 8 ⟨1271, 1275, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_40 :
    b6rsm_04_evBoxOk 8 ⟨1275, 1279, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_41 :
    b6rsm_04_evBoxOk 8 ⟨1279, 1283, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_42 :
    b6rsm_04_evBoxOk 8 ⟨1283, 1287, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_43 :
    b6rsm_04_evBoxOk 8 ⟨1287, 1291, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_44 :
    b6rsm_04_evBoxOk 8 ⟨1291, 1295, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_45 :
    b6rsm_04_evBoxOk 8 ⟨1295, 1299, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_46 :
    b6rsm_04_evBoxOk 8 ⟨1299, 1303, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_47 :
    b6rsm_04_evBoxOk 8 ⟨1303, 1307, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_48 :
    b6rsm_04_evBoxOk 8 ⟨1307, 1311, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_49 :
    b6rsm_04_evBoxOk 8 ⟨1311, 1315, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_50 :
    b6rsm_04_evBoxOk 8 ⟨1315, 1319, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_51 :
    b6rsm_04_evBoxOk 8 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_52 :
    b6rsm_04_evBoxOk 8 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_53 :
    b6rsm_04_evBoxOk 8 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_54 :
    b6rsm_04_evBoxOk 8 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_55 :
    b6rsm_04_evBoxOk 8 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_56 :
    b6rsm_04_evBoxOk 8 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_57 :
    b6rsm_04_evBoxOk 8 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_58 :
    b6rsm_04_evBoxOk 8 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_59 :
    b6rsm_04_evBoxOk 8 ⟨1351, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_60 :
    b6rsm_04_evBoxOk 8 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_61 :
    b6rsm_04_evBoxOk 8 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_62 :
    b6rsm_04_evBoxOk 8 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_63 :
    b6rsm_04_evBoxOk 8 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_64 :
    b6rsm_04_evBoxOk 8 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_65 :
    b6rsm_04_evBoxOk 8 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_66 :
    b6rsm_04_evBoxOk 8 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_67 :
    b6rsm_04_evBoxOk 8 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_68 :
    b6rsm_04_evBoxOk 8 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_69 :
    b6rsm_04_evBoxOk 8 ⟨1373, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_70 :
    b6rsm_04_evBoxOk 8 ⟨1375, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_71 :
    b6rsm_04_evBoxOk 8 ⟨1377, 1379, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_72 :
    b6rsm_04_evBoxOk 8 ⟨1379, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_73 :
    b6rsm_04_evBoxOk 8 ⟨1381, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_74 :
    b6rsm_04_evBoxOk 8 ⟨1383, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_75 :
    b6rsm_04_evBoxOk 8 ⟨1385, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_76 :
    b6rsm_04_evBoxOk 8 ⟨1387, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_77 :
    b6rsm_04_evBoxOk 8 ⟨1389, 1391, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_78 :
    b6rsm_04_evBoxOk 8 ⟨1391, 1393, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_79 :
    b6rsm_04_evBoxOk 8 ⟨1393, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_80 :
    b6rsm_04_evBoxOk 8 ⟨1395, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_81 :
    b6rsm_04_evBoxOk 8 ⟨1397, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_82 :
    b6rsm_04_evBoxOk 8 ⟨1399, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_83 :
    b6rsm_04_evBoxOk 8 ⟨1401, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_84 :
    b6rsm_04_evBoxOk 8 ⟨1403, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_85 :
    b6rsm_04_evBoxOk 8 ⟨1405, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_86 :
    b6rsm_04_evBoxOk 8 ⟨1407, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_87 :
    b6rsm_04_evBoxOk 8 ⟨1409, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_88 :
    b6rsm_04_evBoxOk 8 ⟨1411, 1415, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_89 :
    b6rsm_04_evBoxOk 8 ⟨1415, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_90 :
    b6rsm_04_evBoxOk 8 ⟨1419, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_91 :
    b6rsm_04_evBoxOk 8 ⟨1423, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_92 :
    b6rsm_04_evBoxOk 8 ⟨1427, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_93 :
    b6rsm_04_evBoxOk 8 ⟨1431, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_94 :
    b6rsm_04_evBoxOk 8 ⟨1435, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_95 :
    b6rsm_04_evBoxOk 8 ⟨1439, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_96 :
    b6rsm_04_evBoxOk 8 ⟨1443, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_97 :
    b6rsm_04_evBoxOk 8 ⟨1447, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_98 :
    b6rsm_04_evBoxOk 8 ⟨1451, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_99 :
    b6rsm_04_evBoxOk 8 ⟨1455, 1459, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_100 :
    b6rsm_04_evBoxOk 8 ⟨1459, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_101 :
    b6rsm_04_evBoxOk 8 ⟨1463, 1467, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_102 :
    b6rsm_04_evBoxOk 8 ⟨1467, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_103 :
    b6rsm_04_evBoxOk 8 ⟨1471, 1479, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_104 :
    b6rsm_04_evBoxOk 8 ⟨1479, 1487, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_105 :
    b6rsm_04_evBoxOk 8 ⟨1487, 1495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_106 :
    b6rsm_04_evBoxOk 8 ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_107 :
    b6rsm_04_evBoxOk 8 ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_108 :
    b6rsm_04_evBoxOk 8 ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_109 :
    b6rsm_04_evBoxOk 8 ⟨1519, 1527, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_110 :
    b6rsm_04_evBoxOk 8 ⟨1527, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_111 :
    b6rsm_04_evBoxOk 8 ⟨1535, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_112 :
    b6rsm_04_evBoxOk 8 ⟨1543, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_113 :
    b6rsm_04_evBoxOk 8 ⟨1551, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_114 :
    b6rsm_04_evBoxOk 8 ⟨1559, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_115 :
    b6rsm_04_evBoxOk 8 ⟨1567, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_116 :
    b6rsm_04_evBoxOk 8 ⟨1575, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_117 :
    b6rsm_04_evBoxOk 8 ⟨1583, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_118 :
    b6rsm_04_evBoxOk 8 ⟨1591, 1599, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_119 :
    b6rsm_04_evBoxOk 8 ⟨1599, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_120 :
    b6rsm_04_evBoxOk 8 ⟨1607, 1615, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_121 :
    b6rsm_04_evBoxOk 8 ⟨1615, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_122 :
    b6rsm_04_evBoxOk 8 ⟨1623, 1639, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_123 :
    b6rsm_04_evBoxOk 8 ⟨1639, 1655, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_124 :
    b6rsm_04_evBoxOk 8 ⟨1655, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_125 :
    b6rsm_04_evBoxOk 8 ⟨1671, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_126 :
    b6rsm_04_evBoxOk 8 ⟨1687, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_127 :
    b6rsm_04_evBoxOk 8 ⟨1703, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_128 :
    b6rsm_04_evBoxOk 8 ⟨1719, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_129 :
    b6rsm_04_evBoxOk 8 ⟨1735, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_130 :
    b6rsm_04_evBoxOk 8 ⟨1751, 1767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_131 :
    b6rsm_04_evBoxOk 8 ⟨1767, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_132 :
    b6rsm_04_evBoxOk 8 ⟨1783, 1799, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_133 :
    b6rsm_04_evBoxOk 8 ⟨1799, 1815, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_134 :
    b6rsm_04_evBoxOk 8 ⟨1815, 1831, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_135 :
    b6rsm_04_evBoxOk 8 ⟨1831, 1847, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_136 :
    b6rsm_04_evBoxOk 8 ⟨1847, 1863, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_137 :
    b6rsm_04_evBoxOk 8 ⟨1863, 1879, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_138 :
    b6rsm_04_evBoxOk 8 ⟨1879, 1895, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_139 :
    b6rsm_04_evBoxOk 8 ⟨1895, 1911, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_140 :
    b6rsm_04_evBoxOk 8 ⟨1911, 1927, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_141 :
    b6rsm_04_evBoxOk 8 ⟨1927, 1943, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_142 :
    b6rsm_04_evBoxOk 8 ⟨1943, 1959, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_143 :
    b6rsm_04_evBoxOk 8 ⟨1959, 1975, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_144 :
    b6rsm_04_evBoxOk 8 ⟨1975, 1991, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_145 :
    b6rsm_04_evBoxOk 8 ⟨1991, 2007, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_146 :
    b6rsm_04_evBoxOk 8 ⟨2007, 2023, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_147 :
    b6rsm_04_evBoxOk 8 ⟨2023, 2039, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_148 :
    b6rsm_04_evBoxOk 8 ⟨2039, 2055, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_149 :
    b6rsm_04_evBoxOk 8 ⟨2055, 2071, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_150 :
    b6rsm_04_evBoxOk 8 ⟨2071, 2087, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_151 :
    b6rsm_04_evBoxOk 8 ⟨2087, 2103, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_152 :
    b6rsm_04_evBoxOk 8 ⟨2103, 2119, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_153 :
    b6rsm_04_evBoxOk 8 ⟨2119, 2151, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_154 :
    b6rsm_04_evBoxOk 8 ⟨2151, 2183, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_155 :
    b6rsm_04_evBoxOk 8 ⟨2183, 2215, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_156 :
    b6rsm_04_evBoxOk 8 ⟨2215, 2247, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_157 :
    b6rsm_04_evBoxOk 8 ⟨2247, 2279, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_158 :
    b6rsm_04_evBoxOk 8 ⟨2279, 2311, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_159 :
    b6rsm_04_evBoxOk 8 ⟨2311, 2343, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_160 :
    b6rsm_04_evBoxOk 8 ⟨2343, 2375, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_161 :
    b6rsm_04_evBoxOk 8 ⟨2375, 2407, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_162 :
    b6rsm_04_evBoxOk 8 ⟨2407, 2439, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_163 :
    b6rsm_04_evBoxOk 8 ⟨2439, 2471, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_164 :
    b6rsm_04_evBoxOk 8 ⟨2471, 2503, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_165 :
    b6rsm_04_evBoxOk 8 ⟨2503, 2535, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_166 :
    b6rsm_04_evBoxOk 8 ⟨2535, 2567, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_167 :
    b6rsm_04_evBoxOk 8 ⟨2567, 2599, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_168 :
    b6rsm_04_evBoxOk 8 ⟨2599, 2631, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_169 :
    b6rsm_04_evBoxOk 8 ⟨2631, 2663, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_170 :
    b6rsm_04_evBoxOk 8 ⟨2663, 2695, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_171 :
    b6rsm_04_evBoxOk 8 ⟨2695, 2727, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_172 :
    b6rsm_04_evBoxOk 8 ⟨2727, 2759, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_173 :
    b6rsm_04_evBoxOk 8 ⟨2759, 2791, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_174 :
    b6rsm_04_evBoxOk 8 ⟨2791, 2823, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_175 :
    b6rsm_04_evBoxOk 8 ⟨2823, 2855, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_176 :
    b6rsm_04_evBoxOk 8 ⟨2855, 2919, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_177 :
    b6rsm_04_evBoxOk 8 ⟨2919, 2983, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_178 :
    b6rsm_04_evBoxOk 8 ⟨2983, 3047, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_179 :
    b6rsm_04_evBoxOk 8 ⟨3047, 3111, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_180 :
    b6rsm_04_evBoxOk 8 ⟨3111, 3175, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_181 :
    b6rsm_04_evBoxOk 8 ⟨3175, 3239, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_182 :
    b6rsm_04_evBoxOk 8 ⟨3239, 3303, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_183 :
    b6rsm_04_evBoxOk 8 ⟨3303, 3367, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_184 :
    b6rsm_04_evBoxOk 8 ⟨3367, 3431, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_185 :
    b6rsm_04_evBoxOk 8 ⟨3431, 3495, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_186 :
    b6rsm_04_evBoxOk 8 ⟨3495, 3559, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_187 :
    b6rsm_04_evBoxOk 8 ⟨3559, 3623, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_188 :
    b6rsm_04_evBoxOk 8 ⟨3623, 3687, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_189 :
    b6rsm_04_evBoxOk 8 ⟨3687, 3751, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_190 :
    b6rsm_04_evBoxOk 8 ⟨3751, 3815, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_191 :
    b6rsm_04_evBoxOk 8 ⟨3815, 3879, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_192 :
    b6rsm_04_evBoxOk 8 ⟨3879, 3943, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_193 :
    b6rsm_04_evBoxOk 8 ⟨3943, 4007, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_194 :
    b6rsm_04_evBoxOk 8 ⟨4007, 4071, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_195 :
    b6rsm_04_evBoxOk 8 ⟨4071, 4199, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_196 :
    b6rsm_04_evBoxOk 8 ⟨4199, 4327, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_197 :
    b6rsm_04_evBoxOk 8 ⟨4327, 4455, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_198 :
    b6rsm_04_evBoxOk 8 ⟨4455, 4583, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_199 :
    b6rsm_04_evBoxOk 8 ⟨4583, 4711, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_200 :
    b6rsm_04_evBoxOk 8 ⟨4711, 4839, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_201 :
    b6rsm_04_evBoxOk 8 ⟨4839, 4967, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_202 :
    b6rsm_04_evBoxOk 8 ⟨4967, 5095, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_203 :
    b6rsm_04_evBoxOk 8 ⟨5095, 5223, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_204 :
    b6rsm_04_evBoxOk 8 ⟨5223, 5351, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_205 :
    b6rsm_04_evBoxOk 8 ⟨5351, 5479, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_206 :
    b6rsm_04_evBoxOk 8 ⟨5479, 5607, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_207 :
    b6rsm_04_evBoxOk 8 ⟨5607, 5735, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_208 :
    b6rsm_04_evBoxOk 8 ⟨5735, 5863, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_209 :
    b6rsm_04_evBoxOk 8 ⟨5863, 5991, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_210 :
    b6rsm_04_evBoxOk 8 ⟨5991, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_04_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      1355 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      9 1 (b6rsm_04_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_59 <|
  hr
private theorem b6rsm_04_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      1607 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      1355 128 (b6rsm_04_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_119 <|
  hr
private theorem b6rsm_04_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      3111 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      1607 128 (b6rsm_04_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_179 <|
  hr
private theorem b6rsm_04_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      3111 128 b6rsm_04_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_04_ev8_210 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6rsm_04_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_04_m11 b6rsm_04_m12 b6rsm_04_m22
      b6rsm_04_m11Col b6rsm_04_m12Col b6rsm_04_m22Col
      b6rsm_04_hsI b6rsm_04_hσI b6rsm_04_heI
      8 48 1
      9 1 b6rsm_04_ev8_boxes = true :=
  b6rsm_04_ev8_ok_s0 <|
  b6rsm_04_ev8_ok_s1 <|
  b6rsm_04_ev8_ok_s2 <|
  b6rsm_04_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
