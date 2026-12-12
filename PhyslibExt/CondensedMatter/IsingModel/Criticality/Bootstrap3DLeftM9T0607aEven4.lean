/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0607aCore

/-!
# Mixed Even Chunk 4 for `[0.516,0.5165]x[1.3955,1.396]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t06_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_07a_ev8_0 :
    m9t06_07a_evBoxOk 8 ⟨1152, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_1 :
    m9t06_07a_evBoxOk 8 ⟨1153, 1154, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_2 :
    m9t06_07a_evBoxOk 8 ⟨1154, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_3 :
    m9t06_07a_evBoxOk 8 ⟨1155, 1156, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_4 :
    m9t06_07a_evBoxOk 8 ⟨1156, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_5 :
    m9t06_07a_evBoxOk 8 ⟨1157, 1158, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_6 :
    m9t06_07a_evBoxOk 8 ⟨1158, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_7 :
    m9t06_07a_evBoxOk 8 ⟨1159, 1161, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_8 :
    m9t06_07a_evBoxOk 8 ⟨1161, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_9 :
    m9t06_07a_evBoxOk 8 ⟨1163, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_10 :
    m9t06_07a_evBoxOk 8 ⟨1165, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_11 :
    m9t06_07a_evBoxOk 8 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_12 :
    m9t06_07a_evBoxOk 8 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_13 :
    m9t06_07a_evBoxOk 8 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_14 :
    m9t06_07a_evBoxOk 8 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_15 :
    m9t06_07a_evBoxOk 8 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_16 :
    m9t06_07a_evBoxOk 8 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_17 :
    m9t06_07a_evBoxOk 8 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_18 :
    m9t06_07a_evBoxOk 8 ⟨1189, 1193, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_19 :
    m9t06_07a_evBoxOk 8 ⟨1193, 1197, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_20 :
    m9t06_07a_evBoxOk 8 ⟨1197, 1201, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_21 :
    m9t06_07a_evBoxOk 8 ⟨1201, 1205, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_22 :
    m9t06_07a_evBoxOk 8 ⟨1205, 1209, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_23 :
    m9t06_07a_evBoxOk 8 ⟨1209, 1213, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_24 :
    m9t06_07a_evBoxOk 8 ⟨1213, 1217, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_25 :
    m9t06_07a_evBoxOk 8 ⟨1217, 1221, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_26 :
    m9t06_07a_evBoxOk 8 ⟨1221, 1225, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_27 :
    m9t06_07a_evBoxOk 8 ⟨1225, 1229, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_28 :
    m9t06_07a_evBoxOk 8 ⟨1229, 1233, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_29 :
    m9t06_07a_evBoxOk 8 ⟨1233, 1237, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_30 :
    m9t06_07a_evBoxOk 8 ⟨1237, 1241, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_31 :
    m9t06_07a_evBoxOk 8 ⟨1241, 1245, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_32 :
    m9t06_07a_evBoxOk 8 ⟨1245, 1249, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_33 :
    m9t06_07a_evBoxOk 8 ⟨1249, 1253, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_34 :
    m9t06_07a_evBoxOk 8 ⟨1253, 1257, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_35 :
    m9t06_07a_evBoxOk 8 ⟨1257, 1261, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_36 :
    m9t06_07a_evBoxOk 8 ⟨1261, 1265, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_37 :
    m9t06_07a_evBoxOk 8 ⟨1265, 1269, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_38 :
    m9t06_07a_evBoxOk 8 ⟨1269, 1273, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_39 :
    m9t06_07a_evBoxOk 8 ⟨1273, 1277, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_40 :
    m9t06_07a_evBoxOk 8 ⟨1277, 1281, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_41 :
    m9t06_07a_evBoxOk 8 ⟨1281, 1285, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_42 :
    m9t06_07a_evBoxOk 8 ⟨1285, 1289, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_43 :
    m9t06_07a_evBoxOk 8 ⟨1289, 1293, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_44 :
    m9t06_07a_evBoxOk 8 ⟨1293, 1297, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_45 :
    m9t06_07a_evBoxOk 8 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_46 :
    m9t06_07a_evBoxOk 8 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_47 :
    m9t06_07a_evBoxOk 8 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_48 :
    m9t06_07a_evBoxOk 8 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_49 :
    m9t06_07a_evBoxOk 8 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_50 :
    m9t06_07a_evBoxOk 8 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_51 :
    m9t06_07a_evBoxOk 8 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_52 :
    m9t06_07a_evBoxOk 8 ⟨1325, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_53 :
    m9t06_07a_evBoxOk 8 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_54 :
    m9t06_07a_evBoxOk 8 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_55 :
    m9t06_07a_evBoxOk 8 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_56 :
    m9t06_07a_evBoxOk 8 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_57 :
    m9t06_07a_evBoxOk 8 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_58 :
    m9t06_07a_evBoxOk 8 ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_59 :
    m9t06_07a_evBoxOk 8 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_60 :
    m9t06_07a_evBoxOk 8 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_61 :
    m9t06_07a_evBoxOk 8 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_62 :
    m9t06_07a_evBoxOk 8 ⟨1347, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_63 :
    m9t06_07a_evBoxOk 8 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_64 :
    m9t06_07a_evBoxOk 8 ⟨1351, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_65 :
    m9t06_07a_evBoxOk 8 ⟨1353, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_66 :
    m9t06_07a_evBoxOk 8 ⟨1355, 1357, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_67 :
    m9t06_07a_evBoxOk 8 ⟨1357, 1359, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_68 :
    m9t06_07a_evBoxOk 8 ⟨1359, 1361, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_69 :
    m9t06_07a_evBoxOk 8 ⟨1361, 1362, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_70 :
    m9t06_07a_evBoxOk 8 ⟨1362, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_71 :
    m9t06_07a_evBoxOk 8 ⟨1363, 1364, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_72 :
    m9t06_07a_evBoxOk 8 ⟨1364, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_73 :
    m9t06_07a_evBoxOk 8 ⟨1365, 1366, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_74 :
    m9t06_07a_evBoxOk 8 ⟨1366, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_75 :
    m9t06_07a_evBoxOk 8 ⟨1367, 1368, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_76 :
    m9t06_07a_evBoxOk 8 ⟨1368, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_77 :
    m9t06_07a_evBoxOk 8 ⟨1369, 1370, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_78 :
    m9t06_07a_evBoxOk 8 ⟨1370, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_79 :
    m9t06_07a_evBoxOk 8 ⟨1371, 1372, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_80 :
    m9t06_07a_evBoxOk 8 ⟨1372, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_81 :
    m9t06_07a_evBoxOk 8 ⟨1373, 1374, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_82 :
    m9t06_07a_evBoxOk 8 ⟨1374, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_83 :
    m9t06_07a_evBoxOk 8 ⟨1375, 1376, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_84 :
    m9t06_07a_evBoxOk 8 ⟨1376, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_85 :
    m9t06_07a_evBoxOk 8 ⟨1377, 1378, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_86 :
    m9t06_07a_evBoxOk 8 ⟨1378, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_87 :
    m9t06_07a_evBoxOk 8 ⟨1379, 1380, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_88 :
    m9t06_07a_evBoxOk 8 ⟨1380, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_89 :
    m9t06_07a_evBoxOk 8 ⟨1381, 1382, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_90 :
    m9t06_07a_evBoxOk 8 ⟨1382, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_91 :
    m9t06_07a_evBoxOk 8 ⟨1383, 1384, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_92 :
    m9t06_07a_evBoxOk 8 ⟨1384, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_93 :
    m9t06_07a_evBoxOk 8 ⟨1385, 1386, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_94 :
    m9t06_07a_evBoxOk 8 ⟨1386, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_95 :
    m9t06_07a_evBoxOk 8 ⟨1387, 1388, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_96 :
    m9t06_07a_evBoxOk 8 ⟨1388, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_97 :
    m9t06_07a_evBoxOk 8 ⟨1389, 1390, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_98 :
    m9t06_07a_evBoxOk 8 ⟨1390, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_99 :
    m9t06_07a_evBoxOk 8 ⟨1391, 1392, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_100 :
    m9t06_07a_evBoxOk 8 ⟨1392, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_101 :
    m9t06_07a_evBoxOk 8 ⟨1393, 1394, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_102 :
    m9t06_07a_evBoxOk 8 ⟨1394, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_103 :
    m9t06_07a_evBoxOk 8 ⟨1395, 1396, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_104 :
    m9t06_07a_evBoxOk 8 ⟨1396, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_105 :
    m9t06_07a_evBoxOk 8 ⟨1397, 1398, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_106 :
    m9t06_07a_evBoxOk 8 ⟨1398, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_107 :
    m9t06_07a_evBoxOk 8 ⟨1399, 1400, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_108 :
    m9t06_07a_evBoxOk 8 ⟨700, 701, 64, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_109 :
    m9t06_07a_evBoxOk 8 ⟨701, 702, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_110 :
    m9t06_07a_evBoxOk 8 ⟨702, 703, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_111 :
    m9t06_07a_evBoxOk 8 ⟨703, 704, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_112 :
    m9t06_07a_evBoxOk 8 ⟨704, 705, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_113 :
    m9t06_07a_evBoxOk 8 ⟨705, 706, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_114 :
    m9t06_07a_evBoxOk 8 ⟨706, 707, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_115 :
    m9t06_07a_evBoxOk 8 ⟨707, 708, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_116 :
    m9t06_07a_evBoxOk 8 ⟨708, 709, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_117 :
    m9t06_07a_evBoxOk 8 ⟨709, 710, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_118 :
    m9t06_07a_evBoxOk 8 ⟨710, 711, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_119 :
    m9t06_07a_evBoxOk 8 ⟨711, 712, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_120 :
    m9t06_07a_evBoxOk 8 ⟨712, 713, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_121 :
    m9t06_07a_evBoxOk 8 ⟨713, 714, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_122 :
    m9t06_07a_evBoxOk 8 ⟨714, 715, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_123 :
    m9t06_07a_evBoxOk 8 ⟨715, 716, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_124 :
    m9t06_07a_evBoxOk 8 ⟨716, 717, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_125 :
    m9t06_07a_evBoxOk 8 ⟨717, 718, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_126 :
    m9t06_07a_evBoxOk 8 ⟨718, 719, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_127 :
    m9t06_07a_evBoxOk 8 ⟨719, 720, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_128 :
    m9t06_07a_evBoxOk 8 ⟨720, 721, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_129 :
    m9t06_07a_evBoxOk 8 ⟨721, 722, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_130 :
    m9t06_07a_evBoxOk 8 ⟨722, 723, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_131 :
    m9t06_07a_evBoxOk 8 ⟨723, 724, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_132 :
    m9t06_07a_evBoxOk 8 ⟨724, 725, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_133 :
    m9t06_07a_evBoxOk 8 ⟨725, 726, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_134 :
    m9t06_07a_evBoxOk 8 ⟨726, 727, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_135 :
    m9t06_07a_evBoxOk 8 ⟨727, 728, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_136 :
    m9t06_07a_evBoxOk 8 ⟨728, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_137 :
    m9t06_07a_evBoxOk 8 ⟨729, 730, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_138 :
    m9t06_07a_evBoxOk 8 ⟨730, 731, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_139 :
    m9t06_07a_evBoxOk 8 ⟨731, 732, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_140 :
    m9t06_07a_evBoxOk 8 ⟨732, 733, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_141 :
    m9t06_07a_evBoxOk 8 ⟨733, 734, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_142 :
    m9t06_07a_evBoxOk 8 ⟨734, 735, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_143 :
    m9t06_07a_evBoxOk 8 ⟨735, 736, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_144 :
    m9t06_07a_evBoxOk 8 ⟨736, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_145 :
    m9t06_07a_evBoxOk 8 ⟨737, 738, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_146 :
    m9t06_07a_evBoxOk 8 ⟨738, 739, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_147 :
    m9t06_07a_evBoxOk 8 ⟨739, 740, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_148 :
    m9t06_07a_evBoxOk 8 ⟨740, 741, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_149 :
    m9t06_07a_evBoxOk 8 ⟨741, 742, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_150 :
    m9t06_07a_evBoxOk 8 ⟨742, 743, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_151 :
    m9t06_07a_evBoxOk 8 ⟨743, 744, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_152 :
    m9t06_07a_evBoxOk 8 ⟨744, 745, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_153 :
    m9t06_07a_evBoxOk 8 ⟨745, 746, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_154 :
    m9t06_07a_evBoxOk 8 ⟨746, 747, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_155 :
    m9t06_07a_evBoxOk 8 ⟨747, 748, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_156 :
    m9t06_07a_evBoxOk 8 ⟨748, 749, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_157 :
    m9t06_07a_evBoxOk 8 ⟨749, 751, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_158 :
    m9t06_07a_evBoxOk 8 ⟨751, 753, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_159 :
    m9t06_07a_evBoxOk 8 ⟨753, 755, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_160 :
    m9t06_07a_evBoxOk 8 ⟨755, 757, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_161 :
    m9t06_07a_evBoxOk 8 ⟨757, 759, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_162 :
    m9t06_07a_evBoxOk 8 ⟨759, 761, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_163 :
    m9t06_07a_evBoxOk 8 ⟨761, 763, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_164 :
    m9t06_07a_evBoxOk 8 ⟨763, 765, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_165 :
    m9t06_07a_evBoxOk 8 ⟨765, 767, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_166 :
    m9t06_07a_evBoxOk 8 ⟨767, 769, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_167 :
    m9t06_07a_evBoxOk 8 ⟨769, 771, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_168 :
    m9t06_07a_evBoxOk 8 ⟨771, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_169 :
    m9t06_07a_evBoxOk 8 ⟨773, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_170 :
    m9t06_07a_evBoxOk 8 ⟨775, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_171 :
    m9t06_07a_evBoxOk 8 ⟨777, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_172 :
    m9t06_07a_evBoxOk 8 ⟨779, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_173 :
    m9t06_07a_evBoxOk 8 ⟨781, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_174 :
    m9t06_07a_evBoxOk 8 ⟨783, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_175 :
    m9t06_07a_evBoxOk 8 ⟨785, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_176 :
    m9t06_07a_evBoxOk 8 ⟨787, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_177 :
    m9t06_07a_evBoxOk 8 ⟨789, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_178 :
    m9t06_07a_evBoxOk 8 ⟨791, 795, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_179 :
    m9t06_07a_evBoxOk 8 ⟨795, 799, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_180 :
    m9t06_07a_evBoxOk 8 ⟨799, 803, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_181 :
    m9t06_07a_evBoxOk 8 ⟨803, 807, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_182 :
    m9t06_07a_evBoxOk 8 ⟨807, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_183 :
    m9t06_07a_evBoxOk 8 ⟨811, 815, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_184 :
    m9t06_07a_evBoxOk 8 ⟨815, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_185 :
    m9t06_07a_evBoxOk 8 ⟨819, 823, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_186 :
    m9t06_07a_evBoxOk 8 ⟨823, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_187 :
    m9t06_07a_evBoxOk 8 ⟨827, 831, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_188 :
    m9t06_07a_evBoxOk 8 ⟨831, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_189 :
    m9t06_07a_evBoxOk 8 ⟨835, 839, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_190 :
    m9t06_07a_evBoxOk 8 ⟨839, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_191 :
    m9t06_07a_evBoxOk 8 ⟨843, 847, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_192 :
    m9t06_07a_evBoxOk 8 ⟨847, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_193 :
    m9t06_07a_evBoxOk 8 ⟨851, 855, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_194 :
    m9t06_07a_evBoxOk 8 ⟨855, 859, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_195 :
    m9t06_07a_evBoxOk 8 ⟨859, 863, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_196 :
    m9t06_07a_evBoxOk 8 ⟨863, 867, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_197 :
    m9t06_07a_evBoxOk 8 ⟨867, 871, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_198 :
    m9t06_07a_evBoxOk 8 ⟨871, 875, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_199 :
    m9t06_07a_evBoxOk 8 ⟨875, 883, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_200 :
    m9t06_07a_evBoxOk 8 ⟨883, 891, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_201 :
    m9t06_07a_evBoxOk 8 ⟨891, 899, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_202 :
    m9t06_07a_evBoxOk 8 ⟨899, 907, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_203 :
    m9t06_07a_evBoxOk 8 ⟨907, 915, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_204 :
    m9t06_07a_evBoxOk 8 ⟨915, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_205 :
    m9t06_07a_evBoxOk 8 ⟨923, 931, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_206 :
    m9t06_07a_evBoxOk 8 ⟨931, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_207 :
    m9t06_07a_evBoxOk 8 ⟨939, 947, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_208 :
    m9t06_07a_evBoxOk 8 ⟨947, 955, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_209 :
    m9t06_07a_evBoxOk 8 ⟨955, 963, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_210 :
    m9t06_07a_evBoxOk 8 ⟨963, 971, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_211 :
    m9t06_07a_evBoxOk 8 ⟨971, 979, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_212 :
    m9t06_07a_evBoxOk 8 ⟨979, 987, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_213 :
    m9t06_07a_evBoxOk 8 ⟨987, 995, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_214 :
    m9t06_07a_evBoxOk 8 ⟨995, 1003, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_215 :
    m9t06_07a_evBoxOk 8 ⟨1003, 1011, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_216 :
    m9t06_07a_evBoxOk 8 ⟨1011, 1019, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_217 :
    m9t06_07a_evBoxOk 8 ⟨1019, 1027, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_218 :
    m9t06_07a_evBoxOk 8 ⟨1027, 1035, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_219 :
    m9t06_07a_evBoxOk 8 ⟨1035, 1043, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_220 :
    m9t06_07a_evBoxOk 8 ⟨1043, 1051, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_221 :
    m9t06_07a_evBoxOk 8 ⟨1051, 1059, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_222 :
    m9t06_07a_evBoxOk 8 ⟨1059, 1067, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_223 :
    m9t06_07a_evBoxOk 8 ⟨1067, 1075, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_224 :
    m9t06_07a_evBoxOk 8 ⟨1075, 1091, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_225 :
    m9t06_07a_evBoxOk 8 ⟨1091, 1107, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_226 :
    m9t06_07a_evBoxOk 8 ⟨1107, 1123, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_227 :
    m9t06_07a_evBoxOk 8 ⟨1123, 1139, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_228 :
    m9t06_07a_evBoxOk 8 ⟨1139, 1155, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_229 :
    m9t06_07a_evBoxOk 8 ⟨1155, 1171, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_230 :
    m9t06_07a_evBoxOk 8 ⟨1171, 1187, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_231 :
    m9t06_07a_evBoxOk 8 ⟨1187, 1203, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_232 :
    m9t06_07a_evBoxOk 8 ⟨1203, 1219, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_233 :
    m9t06_07a_evBoxOk 8 ⟨1219, 1235, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_234 :
    m9t06_07a_evBoxOk 8 ⟨1235, 1251, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_235 :
    m9t06_07a_evBoxOk 8 ⟨1251, 1267, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_236 :
    m9t06_07a_evBoxOk 8 ⟨1267, 1283, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_237 :
    m9t06_07a_evBoxOk 8 ⟨1283, 1299, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_238 :
    m9t06_07a_evBoxOk 8 ⟨1299, 1315, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_239 :
    m9t06_07a_evBoxOk 8 ⟨1315, 1331, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_240 :
    m9t06_07a_evBoxOk 8 ⟨1331, 1347, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_241 :
    m9t06_07a_evBoxOk 8 ⟨1347, 1363, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_242 :
    m9t06_07a_evBoxOk 8 ⟨1363, 1379, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_243 :
    m9t06_07a_evBoxOk 8 ⟨1379, 1411, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_244 :
    m9t06_07a_evBoxOk 8 ⟨1411, 1443, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_245 :
    m9t06_07a_evBoxOk 8 ⟨1443, 1475, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_246 :
    m9t06_07a_evBoxOk 8 ⟨1475, 1507, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_247 :
    m9t06_07a_evBoxOk 8 ⟨1507, 1539, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_248 :
    m9t06_07a_evBoxOk 8 ⟨1539, 1571, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_249 :
    m9t06_07a_evBoxOk 8 ⟨1571, 1603, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_250 :
    m9t06_07a_evBoxOk 8 ⟨1603, 1635, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_251 :
    m9t06_07a_evBoxOk 8 ⟨1635, 1667, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_252 :
    m9t06_07a_evBoxOk 8 ⟨1667, 1699, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_253 :
    m9t06_07a_evBoxOk 8 ⟨1699, 1731, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_254 :
    m9t06_07a_evBoxOk 8 ⟨1731, 1763, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_255 :
    m9t06_07a_evBoxOk 8 ⟨1763, 1795, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_256 :
    m9t06_07a_evBoxOk 8 ⟨1795, 1827, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_257 :
    m9t06_07a_evBoxOk 8 ⟨1827, 1859, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_258 :
    m9t06_07a_evBoxOk 8 ⟨1859, 1923, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_259 :
    m9t06_07a_evBoxOk 8 ⟨1923, 1987, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_260 :
    m9t06_07a_evBoxOk 8 ⟨1987, 2051, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_261 :
    m9t06_07a_evBoxOk 8 ⟨2051, 2115, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_262 :
    m9t06_07a_evBoxOk 8 ⟨2115, 2179, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_263 :
    m9t06_07a_evBoxOk 8 ⟨2179, 2243, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_264 :
    m9t06_07a_evBoxOk 8 ⟨2243, 2307, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_265 :
    m9t06_07a_evBoxOk 8 ⟨2307, 2371, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_266 :
    m9t06_07a_evBoxOk 8 ⟨2371, 2435, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_267 :
    m9t06_07a_evBoxOk 8 ⟨2435, 2499, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_268 :
    m9t06_07a_evBoxOk 8 ⟨2499, 2563, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_269 :
    m9t06_07a_evBoxOk 8 ⟨2563, 2627, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_270 :
    m9t06_07a_evBoxOk 8 ⟨2627, 2691, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_271 :
    m9t06_07a_evBoxOk 8 ⟨2691, 2755, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_272 :
    m9t06_07a_evBoxOk 8 ⟨2755, 2819, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_273 :
    m9t06_07a_evBoxOk 8 ⟨2819, 2883, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_274 :
    m9t06_07a_evBoxOk 8 ⟨2883, 2947, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_275 :
    m9t06_07a_evBoxOk 8 ⟨5894, 6019, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_276 :
    m9t06_07a_evBoxOk 8 ⟨6019, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_07a_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      1343 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      9 1 (m9t06_07a_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_59 <|
  hr
private theorem m9t06_07a_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      712 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      1343 128 (m9t06_07a_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_119 <|
  hr
private theorem m9t06_07a_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      799 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      712 64 (m9t06_07a_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_179 <|
  hr
private theorem m9t06_07a_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      1331 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      799 64 (m9t06_07a_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_239 <|
  hr
private theorem m9t06_07a_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      1331 64 m9t06_07a_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_07a_ev8_276 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t06_07a_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_07a_m11 m9t06_07a_m12 m9t06_07a_m22
      m9t06_07a_m11Col m9t06_07a_m12Col m9t06_07a_m22Col
      m9t06_07a_hsI m9t06_07a_hσI m9t06_07a_heI
      8 48 1
      9 1 m9t06_07a_ev8_boxes = true :=
  m9t06_07a_ev8_ok_s0 <|
  m9t06_07a_ev8_ok_s1 <|
  m9t06_07a_ev8_ok_s2 <|
  m9t06_07a_ev8_ok_s3 <|
  m9t06_07a_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
