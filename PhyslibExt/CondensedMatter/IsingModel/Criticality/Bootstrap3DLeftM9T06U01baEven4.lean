/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01baCore

/-!
# Mixed Even Chunk 4 for `[0.5165,0.51675]x[1.396,1.3965]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t06u_01ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01ba_ev8_0 :
    m9t06u_01ba_evBoxOk 8 ⟨1152, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_1 :
    m9t06u_01ba_evBoxOk 8 ⟨1153, 1154, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_2 :
    m9t06u_01ba_evBoxOk 8 ⟨1154, 1155, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_3 :
    m9t06u_01ba_evBoxOk 8 ⟨1155, 1156, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_4 :
    m9t06u_01ba_evBoxOk 8 ⟨1156, 1157, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_5 :
    m9t06u_01ba_evBoxOk 8 ⟨1157, 1158, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_6 :
    m9t06u_01ba_evBoxOk 8 ⟨1158, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_7 :
    m9t06u_01ba_evBoxOk 8 ⟨1159, 1161, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_8 :
    m9t06u_01ba_evBoxOk 8 ⟨1161, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_9 :
    m9t06u_01ba_evBoxOk 8 ⟨1163, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_10 :
    m9t06u_01ba_evBoxOk 8 ⟨1165, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_11 :
    m9t06u_01ba_evBoxOk 8 ⟨1167, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_12 :
    m9t06u_01ba_evBoxOk 8 ⟨1169, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_13 :
    m9t06u_01ba_evBoxOk 8 ⟨1171, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_14 :
    m9t06u_01ba_evBoxOk 8 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_15 :
    m9t06u_01ba_evBoxOk 8 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_16 :
    m9t06u_01ba_evBoxOk 8 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_17 :
    m9t06u_01ba_evBoxOk 8 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_18 :
    m9t06u_01ba_evBoxOk 8 ⟨1189, 1193, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_19 :
    m9t06u_01ba_evBoxOk 8 ⟨1193, 1197, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_20 :
    m9t06u_01ba_evBoxOk 8 ⟨1197, 1201, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_21 :
    m9t06u_01ba_evBoxOk 8 ⟨1201, 1205, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_22 :
    m9t06u_01ba_evBoxOk 8 ⟨1205, 1209, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_23 :
    m9t06u_01ba_evBoxOk 8 ⟨1209, 1213, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_24 :
    m9t06u_01ba_evBoxOk 8 ⟨1213, 1217, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_25 :
    m9t06u_01ba_evBoxOk 8 ⟨1217, 1221, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_26 :
    m9t06u_01ba_evBoxOk 8 ⟨1221, 1225, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_27 :
    m9t06u_01ba_evBoxOk 8 ⟨1225, 1229, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_28 :
    m9t06u_01ba_evBoxOk 8 ⟨1229, 1233, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_29 :
    m9t06u_01ba_evBoxOk 8 ⟨1233, 1237, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_30 :
    m9t06u_01ba_evBoxOk 8 ⟨1237, 1241, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_31 :
    m9t06u_01ba_evBoxOk 8 ⟨1241, 1245, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_32 :
    m9t06u_01ba_evBoxOk 8 ⟨1245, 1249, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_33 :
    m9t06u_01ba_evBoxOk 8 ⟨1249, 1253, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_34 :
    m9t06u_01ba_evBoxOk 8 ⟨1253, 1257, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_35 :
    m9t06u_01ba_evBoxOk 8 ⟨1257, 1261, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_36 :
    m9t06u_01ba_evBoxOk 8 ⟨1261, 1265, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_37 :
    m9t06u_01ba_evBoxOk 8 ⟨1265, 1269, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_38 :
    m9t06u_01ba_evBoxOk 8 ⟨1269, 1273, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_39 :
    m9t06u_01ba_evBoxOk 8 ⟨1273, 1277, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_40 :
    m9t06u_01ba_evBoxOk 8 ⟨1277, 1281, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_41 :
    m9t06u_01ba_evBoxOk 8 ⟨1281, 1285, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_42 :
    m9t06u_01ba_evBoxOk 8 ⟨1285, 1289, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_43 :
    m9t06u_01ba_evBoxOk 8 ⟨1289, 1293, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_44 :
    m9t06u_01ba_evBoxOk 8 ⟨1293, 1297, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_45 :
    m9t06u_01ba_evBoxOk 8 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_46 :
    m9t06u_01ba_evBoxOk 8 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_47 :
    m9t06u_01ba_evBoxOk 8 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_48 :
    m9t06u_01ba_evBoxOk 8 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_49 :
    m9t06u_01ba_evBoxOk 8 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_50 :
    m9t06u_01ba_evBoxOk 8 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_51 :
    m9t06u_01ba_evBoxOk 8 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_52 :
    m9t06u_01ba_evBoxOk 8 ⟨1325, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_53 :
    m9t06u_01ba_evBoxOk 8 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_54 :
    m9t06u_01ba_evBoxOk 8 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_55 :
    m9t06u_01ba_evBoxOk 8 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_56 :
    m9t06u_01ba_evBoxOk 8 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_57 :
    m9t06u_01ba_evBoxOk 8 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_58 :
    m9t06u_01ba_evBoxOk 8 ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_59 :
    m9t06u_01ba_evBoxOk 8 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_60 :
    m9t06u_01ba_evBoxOk 8 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_61 :
    m9t06u_01ba_evBoxOk 8 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_62 :
    m9t06u_01ba_evBoxOk 8 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_63 :
    m9t06u_01ba_evBoxOk 8 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_64 :
    m9t06u_01ba_evBoxOk 8 ⟨1351, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_65 :
    m9t06u_01ba_evBoxOk 8 ⟨1353, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_66 :
    m9t06u_01ba_evBoxOk 8 ⟨1355, 1357, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_67 :
    m9t06u_01ba_evBoxOk 8 ⟨1357, 1358, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_68 :
    m9t06u_01ba_evBoxOk 8 ⟨1358, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_69 :
    m9t06u_01ba_evBoxOk 8 ⟨1359, 1360, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_70 :
    m9t06u_01ba_evBoxOk 8 ⟨1360, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_71 :
    m9t06u_01ba_evBoxOk 8 ⟨1361, 1362, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_72 :
    m9t06u_01ba_evBoxOk 8 ⟨1362, 1363, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_73 :
    m9t06u_01ba_evBoxOk 8 ⟨1363, 1364, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_74 :
    m9t06u_01ba_evBoxOk 8 ⟨1364, 1365, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_75 :
    m9t06u_01ba_evBoxOk 8 ⟨1365, 1366, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_76 :
    m9t06u_01ba_evBoxOk 8 ⟨1366, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_77 :
    m9t06u_01ba_evBoxOk 8 ⟨1367, 1368, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_78 :
    m9t06u_01ba_evBoxOk 8 ⟨1368, 1369, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_79 :
    m9t06u_01ba_evBoxOk 8 ⟨1369, 1370, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_80 :
    m9t06u_01ba_evBoxOk 8 ⟨1370, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_81 :
    m9t06u_01ba_evBoxOk 8 ⟨1371, 1372, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_82 :
    m9t06u_01ba_evBoxOk 8 ⟨1372, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_83 :
    m9t06u_01ba_evBoxOk 8 ⟨1373, 1374, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_84 :
    m9t06u_01ba_evBoxOk 8 ⟨1374, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_85 :
    m9t06u_01ba_evBoxOk 8 ⟨1375, 1376, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_86 :
    m9t06u_01ba_evBoxOk 8 ⟨1376, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_87 :
    m9t06u_01ba_evBoxOk 8 ⟨1377, 1378, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_88 :
    m9t06u_01ba_evBoxOk 8 ⟨1378, 1379, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_89 :
    m9t06u_01ba_evBoxOk 8 ⟨1379, 1380, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_90 :
    m9t06u_01ba_evBoxOk 8 ⟨1380, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_91 :
    m9t06u_01ba_evBoxOk 8 ⟨1381, 1382, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_92 :
    m9t06u_01ba_evBoxOk 8 ⟨1382, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_93 :
    m9t06u_01ba_evBoxOk 8 ⟨1383, 1384, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_94 :
    m9t06u_01ba_evBoxOk 8 ⟨1384, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_95 :
    m9t06u_01ba_evBoxOk 8 ⟨1385, 1386, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_96 :
    m9t06u_01ba_evBoxOk 8 ⟨1386, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_97 :
    m9t06u_01ba_evBoxOk 8 ⟨1387, 1388, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_98 :
    m9t06u_01ba_evBoxOk 8 ⟨1388, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_99 :
    m9t06u_01ba_evBoxOk 8 ⟨1389, 1390, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_100 :
    m9t06u_01ba_evBoxOk 8 ⟨1390, 1391, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_101 :
    m9t06u_01ba_evBoxOk 8 ⟨1391, 1392, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_102 :
    m9t06u_01ba_evBoxOk 8 ⟨1392, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_103 :
    m9t06u_01ba_evBoxOk 8 ⟨1393, 1394, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_104 :
    m9t06u_01ba_evBoxOk 8 ⟨1394, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_105 :
    m9t06u_01ba_evBoxOk 8 ⟨1395, 1396, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_106 :
    m9t06u_01ba_evBoxOk 8 ⟨1396, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_107 :
    m9t06u_01ba_evBoxOk 8 ⟨1397, 1398, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_108 :
    m9t06u_01ba_evBoxOk 8 ⟨1398, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_109 :
    m9t06u_01ba_evBoxOk 8 ⟨1399, 1400, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_110 :
    m9t06u_01ba_evBoxOk 8 ⟨1400, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_111 :
    m9t06u_01ba_evBoxOk 8 ⟨1401, 1402, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_112 :
    m9t06u_01ba_evBoxOk 8 ⟨1402, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_113 :
    m9t06u_01ba_evBoxOk 8 ⟨1403, 1404, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_114 :
    m9t06u_01ba_evBoxOk 8 ⟨1404, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_115 :
    m9t06u_01ba_evBoxOk 8 ⟨1405, 1406, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_116 :
    m9t06u_01ba_evBoxOk 8 ⟨1406, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_117 :
    m9t06u_01ba_evBoxOk 8 ⟨1407, 1408, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_118 :
    m9t06u_01ba_evBoxOk 8 ⟨1408, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_119 :
    m9t06u_01ba_evBoxOk 8 ⟨1409, 1410, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_120 :
    m9t06u_01ba_evBoxOk 8 ⟨1410, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_121 :
    m9t06u_01ba_evBoxOk 8 ⟨1411, 1412, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_122 :
    m9t06u_01ba_evBoxOk 8 ⟨1412, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_123 :
    m9t06u_01ba_evBoxOk 8 ⟨1413, 1414, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_124 :
    m9t06u_01ba_evBoxOk 8 ⟨1414, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_125 :
    m9t06u_01ba_evBoxOk 8 ⟨1415, 1416, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_126 :
    m9t06u_01ba_evBoxOk 8 ⟨1416, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_127 :
    m9t06u_01ba_evBoxOk 8 ⟨1417, 1418, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_128 :
    m9t06u_01ba_evBoxOk 8 ⟨1418, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_129 :
    m9t06u_01ba_evBoxOk 8 ⟨1419, 1420, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_130 :
    m9t06u_01ba_evBoxOk 8 ⟨1420, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_131 :
    m9t06u_01ba_evBoxOk 8 ⟨1421, 1422, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_132 :
    m9t06u_01ba_evBoxOk 8 ⟨1422, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_133 :
    m9t06u_01ba_evBoxOk 8 ⟨1423, 1424, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_134 :
    m9t06u_01ba_evBoxOk 8 ⟨1424, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_135 :
    m9t06u_01ba_evBoxOk 8 ⟨1425, 1426, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_136 :
    m9t06u_01ba_evBoxOk 8 ⟨1426, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_137 :
    m9t06u_01ba_evBoxOk 8 ⟨1427, 1429, 128, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_138 :
    m9t06u_01ba_evBoxOk 8 ⟨1429, 1431, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_139 :
    m9t06u_01ba_evBoxOk 8 ⟨1431, 1433, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_140 :
    m9t06u_01ba_evBoxOk 8 ⟨1433, 1435, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_141 :
    m9t06u_01ba_evBoxOk 8 ⟨1435, 1437, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_142 :
    m9t06u_01ba_evBoxOk 8 ⟨1437, 1439, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_143 :
    m9t06u_01ba_evBoxOk 8 ⟨1439, 1441, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_144 :
    m9t06u_01ba_evBoxOk 8 ⟨1441, 1443, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_145 :
    m9t06u_01ba_evBoxOk 8 ⟨1443, 1445, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_146 :
    m9t06u_01ba_evBoxOk 8 ⟨1445, 1447, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_147 :
    m9t06u_01ba_evBoxOk 8 ⟨1447, 1449, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_148 :
    m9t06u_01ba_evBoxOk 8 ⟨1449, 1451, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_149 :
    m9t06u_01ba_evBoxOk 8 ⟨1451, 1453, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_150 :
    m9t06u_01ba_evBoxOk 8 ⟨1453, 1455, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_151 :
    m9t06u_01ba_evBoxOk 8 ⟨1455, 1457, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_152 :
    m9t06u_01ba_evBoxOk 8 ⟨1457, 1459, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_153 :
    m9t06u_01ba_evBoxOk 8 ⟨1459, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_154 :
    m9t06u_01ba_evBoxOk 8 ⟨1461, 1463, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_155 :
    m9t06u_01ba_evBoxOk 8 ⟨1463, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_156 :
    m9t06u_01ba_evBoxOk 8 ⟨1465, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_157 :
    m9t06u_01ba_evBoxOk 8 ⟨1467, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_158 :
    m9t06u_01ba_evBoxOk 8 ⟨1469, 1471, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_159 :
    m9t06u_01ba_evBoxOk 8 ⟨1471, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_160 :
    m9t06u_01ba_evBoxOk 8 ⟨1473, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_161 :
    m9t06u_01ba_evBoxOk 8 ⟨1475, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_162 :
    m9t06u_01ba_evBoxOk 8 ⟨1477, 1479, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_163 :
    m9t06u_01ba_evBoxOk 8 ⟨1479, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_164 :
    m9t06u_01ba_evBoxOk 8 ⟨1481, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_165 :
    m9t06u_01ba_evBoxOk 8 ⟨1483, 1485, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_166 :
    m9t06u_01ba_evBoxOk 8 ⟨1485, 1487, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_167 :
    m9t06u_01ba_evBoxOk 8 ⟨1487, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_168 :
    m9t06u_01ba_evBoxOk 8 ⟨1489, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_169 :
    m9t06u_01ba_evBoxOk 8 ⟨1491, 1493, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_170 :
    m9t06u_01ba_evBoxOk 8 ⟨1493, 1495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_171 :
    m9t06u_01ba_evBoxOk 8 ⟨1495, 1497, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_172 :
    m9t06u_01ba_evBoxOk 8 ⟨1497, 1499, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_173 :
    m9t06u_01ba_evBoxOk 8 ⟨1499, 1503, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_174 :
    m9t06u_01ba_evBoxOk 8 ⟨1503, 1507, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_175 :
    m9t06u_01ba_evBoxOk 8 ⟨1507, 1511, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_176 :
    m9t06u_01ba_evBoxOk 8 ⟨1511, 1515, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_177 :
    m9t06u_01ba_evBoxOk 8 ⟨1515, 1519, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_178 :
    m9t06u_01ba_evBoxOk 8 ⟨1519, 1523, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_179 :
    m9t06u_01ba_evBoxOk 8 ⟨1523, 1527, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_180 :
    m9t06u_01ba_evBoxOk 8 ⟨1527, 1531, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_181 :
    m9t06u_01ba_evBoxOk 8 ⟨1531, 1535, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_182 :
    m9t06u_01ba_evBoxOk 8 ⟨1535, 1539, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_183 :
    m9t06u_01ba_evBoxOk 8 ⟨1539, 1543, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_184 :
    m9t06u_01ba_evBoxOk 8 ⟨1543, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_185 :
    m9t06u_01ba_evBoxOk 8 ⟨1547, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_186 :
    m9t06u_01ba_evBoxOk 8 ⟨1551, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_187 :
    m9t06u_01ba_evBoxOk 8 ⟨1555, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_188 :
    m9t06u_01ba_evBoxOk 8 ⟨1559, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_189 :
    m9t06u_01ba_evBoxOk 8 ⟨1563, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_190 :
    m9t06u_01ba_evBoxOk 8 ⟨1567, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_191 :
    m9t06u_01ba_evBoxOk 8 ⟨1571, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_192 :
    m9t06u_01ba_evBoxOk 8 ⟨1575, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_193 :
    m9t06u_01ba_evBoxOk 8 ⟨1579, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_194 :
    m9t06u_01ba_evBoxOk 8 ⟨1583, 1591, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_195 :
    m9t06u_01ba_evBoxOk 8 ⟨1591, 1599, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_196 :
    m9t06u_01ba_evBoxOk 8 ⟨1599, 1607, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_197 :
    m9t06u_01ba_evBoxOk 8 ⟨1607, 1615, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_198 :
    m9t06u_01ba_evBoxOk 8 ⟨1615, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_199 :
    m9t06u_01ba_evBoxOk 8 ⟨1623, 1631, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_200 :
    m9t06u_01ba_evBoxOk 8 ⟨1631, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_201 :
    m9t06u_01ba_evBoxOk 8 ⟨1639, 1647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_202 :
    m9t06u_01ba_evBoxOk 8 ⟨1647, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_203 :
    m9t06u_01ba_evBoxOk 8 ⟨1655, 1663, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_204 :
    m9t06u_01ba_evBoxOk 8 ⟨1663, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_205 :
    m9t06u_01ba_evBoxOk 8 ⟨1671, 1679, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_206 :
    m9t06u_01ba_evBoxOk 8 ⟨1679, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_207 :
    m9t06u_01ba_evBoxOk 8 ⟨1687, 1695, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_208 :
    m9t06u_01ba_evBoxOk 8 ⟨1695, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_209 :
    m9t06u_01ba_evBoxOk 8 ⟨1703, 1711, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_210 :
    m9t06u_01ba_evBoxOk 8 ⟨1711, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_211 :
    m9t06u_01ba_evBoxOk 8 ⟨1719, 1727, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_212 :
    m9t06u_01ba_evBoxOk 8 ⟨1727, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_213 :
    m9t06u_01ba_evBoxOk 8 ⟨1735, 1743, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_214 :
    m9t06u_01ba_evBoxOk 8 ⟨1743, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_215 :
    m9t06u_01ba_evBoxOk 8 ⟨1751, 1767, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_216 :
    m9t06u_01ba_evBoxOk 8 ⟨1767, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_217 :
    m9t06u_01ba_evBoxOk 8 ⟨1783, 1799, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_218 :
    m9t06u_01ba_evBoxOk 8 ⟨1799, 1815, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_219 :
    m9t06u_01ba_evBoxOk 8 ⟨1815, 1831, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_220 :
    m9t06u_01ba_evBoxOk 8 ⟨1831, 1847, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_221 :
    m9t06u_01ba_evBoxOk 8 ⟨1847, 1863, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_222 :
    m9t06u_01ba_evBoxOk 8 ⟨1863, 1879, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_223 :
    m9t06u_01ba_evBoxOk 8 ⟨1879, 1895, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_224 :
    m9t06u_01ba_evBoxOk 8 ⟨1895, 1911, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_225 :
    m9t06u_01ba_evBoxOk 8 ⟨1911, 1927, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_226 :
    m9t06u_01ba_evBoxOk 8 ⟨1927, 1943, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_227 :
    m9t06u_01ba_evBoxOk 8 ⟨1943, 1959, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_228 :
    m9t06u_01ba_evBoxOk 8 ⟨1959, 1975, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_229 :
    m9t06u_01ba_evBoxOk 8 ⟨1975, 1991, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_230 :
    m9t06u_01ba_evBoxOk 8 ⟨1991, 2007, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_231 :
    m9t06u_01ba_evBoxOk 8 ⟨2007, 2023, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_232 :
    m9t06u_01ba_evBoxOk 8 ⟨2023, 2039, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_233 :
    m9t06u_01ba_evBoxOk 8 ⟨2039, 2055, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_234 :
    m9t06u_01ba_evBoxOk 8 ⟨2055, 2071, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_235 :
    m9t06u_01ba_evBoxOk 8 ⟨2071, 2087, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_236 :
    m9t06u_01ba_evBoxOk 8 ⟨2087, 2103, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_237 :
    m9t06u_01ba_evBoxOk 8 ⟨2103, 2119, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_238 :
    m9t06u_01ba_evBoxOk 8 ⟨2119, 2135, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_239 :
    m9t06u_01ba_evBoxOk 8 ⟨2135, 2151, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_240 :
    m9t06u_01ba_evBoxOk 8 ⟨2151, 2183, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_241 :
    m9t06u_01ba_evBoxOk 8 ⟨2183, 2215, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_242 :
    m9t06u_01ba_evBoxOk 8 ⟨2215, 2247, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_243 :
    m9t06u_01ba_evBoxOk 8 ⟨2247, 2279, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_244 :
    m9t06u_01ba_evBoxOk 8 ⟨2279, 2311, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_245 :
    m9t06u_01ba_evBoxOk 8 ⟨2311, 2343, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_246 :
    m9t06u_01ba_evBoxOk 8 ⟨2343, 2375, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_247 :
    m9t06u_01ba_evBoxOk 8 ⟨2375, 2407, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_248 :
    m9t06u_01ba_evBoxOk 8 ⟨2407, 2439, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_249 :
    m9t06u_01ba_evBoxOk 8 ⟨2439, 2471, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_250 :
    m9t06u_01ba_evBoxOk 8 ⟨2471, 2503, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_251 :
    m9t06u_01ba_evBoxOk 8 ⟨2503, 2535, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_252 :
    m9t06u_01ba_evBoxOk 8 ⟨2535, 2567, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_253 :
    m9t06u_01ba_evBoxOk 8 ⟨2567, 2599, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_254 :
    m9t06u_01ba_evBoxOk 8 ⟨2599, 2631, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_255 :
    m9t06u_01ba_evBoxOk 8 ⟨2631, 2663, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_256 :
    m9t06u_01ba_evBoxOk 8 ⟨2663, 2695, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_257 :
    m9t06u_01ba_evBoxOk 8 ⟨2695, 2727, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_258 :
    m9t06u_01ba_evBoxOk 8 ⟨2727, 2759, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_259 :
    m9t06u_01ba_evBoxOk 8 ⟨2759, 2823, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_260 :
    m9t06u_01ba_evBoxOk 8 ⟨2823, 2887, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_261 :
    m9t06u_01ba_evBoxOk 8 ⟨2887, 2951, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_262 :
    m9t06u_01ba_evBoxOk 8 ⟨2951, 3015, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_263 :
    m9t06u_01ba_evBoxOk 8 ⟨3015, 3079, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_264 :
    m9t06u_01ba_evBoxOk 8 ⟨3079, 3143, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_265 :
    m9t06u_01ba_evBoxOk 8 ⟨3143, 3207, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_266 :
    m9t06u_01ba_evBoxOk 8 ⟨3207, 3271, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_267 :
    m9t06u_01ba_evBoxOk 8 ⟨3271, 3335, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_268 :
    m9t06u_01ba_evBoxOk 8 ⟨3335, 3399, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_269 :
    m9t06u_01ba_evBoxOk 8 ⟨3399, 3463, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_270 :
    m9t06u_01ba_evBoxOk 8 ⟨3463, 3527, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_271 :
    m9t06u_01ba_evBoxOk 8 ⟨3527, 3591, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_272 :
    m9t06u_01ba_evBoxOk 8 ⟨3591, 3655, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_273 :
    m9t06u_01ba_evBoxOk 8 ⟨3655, 3719, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_274 :
    m9t06u_01ba_evBoxOk 8 ⟨3719, 3847, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_275 :
    m9t06u_01ba_evBoxOk 8 ⟨3847, 3975, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_276 :
    m9t06u_01ba_evBoxOk 8 ⟨3975, 4103, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_277 :
    m9t06u_01ba_evBoxOk 8 ⟨4103, 4231, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_278 :
    m9t06u_01ba_evBoxOk 8 ⟨4231, 4359, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_279 :
    m9t06u_01ba_evBoxOk 8 ⟨4359, 4487, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_280 :
    m9t06u_01ba_evBoxOk 8 ⟨4487, 4615, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_281 :
    m9t06u_01ba_evBoxOk 8 ⟨4615, 4743, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_282 :
    m9t06u_01ba_evBoxOk 8 ⟨4743, 4871, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_283 :
    m9t06u_01ba_evBoxOk 8 ⟨4871, 4999, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_284 :
    m9t06u_01ba_evBoxOk 8 ⟨4999, 5127, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_285 :
    m9t06u_01ba_evBoxOk 8 ⟨5127, 5255, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_286 :
    m9t06u_01ba_evBoxOk 8 ⟨5255, 5383, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_287 :
    m9t06u_01ba_evBoxOk 8 ⟨5383, 5511, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_288 :
    m9t06u_01ba_evBoxOk 8 ⟨5511, 5639, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_289 :
    m9t06u_01ba_evBoxOk 8 ⟨5639, 5767, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_290 :
    m9t06u_01ba_evBoxOk 8 ⟨5767, 5895, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_291 :
    m9t06u_01ba_evBoxOk 8 ⟨11790, 12039, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_292 :
    m9t06u_01ba_evBoxOk 8 ⟨12039, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      1343 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      9 1 (m9t06u_01ba_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_59 <|
  hr
private theorem m9t06u_01ba_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      1410 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      1343 128 (m9t06u_01ba_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_119 <|
  hr
private theorem m9t06u_01ba_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      1527 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      1410 128 (m9t06u_01ba_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_179 <|
  hr
private theorem m9t06u_01ba_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      2151 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      1527 128 (m9t06u_01ba_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_239 <|
  hr
private theorem m9t06u_01ba_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      2151 128 m9t06u_01ba_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_ev8_292 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t06u_01ba_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_m11 m9t06u_01ba_m12 m9t06u_01ba_m22
      m9t06u_01ba_m11Col m9t06u_01ba_m12Col m9t06u_01ba_m22Col
      m9t06u_01ba_hsI m9t06u_01ba_hσI m9t06u_01ba_heI
      8 48 1
      9 1 m9t06u_01ba_ev8_boxes = true :=
  m9t06u_01ba_ev8_ok_s0 <|
  m9t06u_01ba_ev8_ok_s1 <|
  m9t06u_01ba_ev8_ok_s2 <|
  m9t06u_01ba_ev8_ok_s3 <|
  m9t06u_01ba_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
