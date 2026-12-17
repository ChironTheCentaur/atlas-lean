/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00baCore

/-!
# Mixed Even Chunk 4 for `[0.5165,0.517]x[1.3725,1.373]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9sbb_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00ba_ev8_0 :
    m9sbb_00ba_evBoxOk 8 ⟨1152, 1153, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_1 :
    m9sbb_00ba_evBoxOk 8 ⟨1153, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_2 :
    m9sbb_00ba_evBoxOk 8 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_3 :
    m9sbb_00ba_evBoxOk 8 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_4 :
    m9sbb_00ba_evBoxOk 8 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_5 :
    m9sbb_00ba_evBoxOk 8 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_6 :
    m9sbb_00ba_evBoxOk 8 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_7 :
    m9sbb_00ba_evBoxOk 8 ⟨1175, 1179, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_8 :
    m9sbb_00ba_evBoxOk 8 ⟨1179, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_9 :
    m9sbb_00ba_evBoxOk 8 ⟨1181, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_10 :
    m9sbb_00ba_evBoxOk 8 ⟨1183, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_11 :
    m9sbb_00ba_evBoxOk 8 ⟨1185, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_12 :
    m9sbb_00ba_evBoxOk 8 ⟨1187, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_13 :
    m9sbb_00ba_evBoxOk 8 ⟨1189, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_14 :
    m9sbb_00ba_evBoxOk 8 ⟨1191, 1193, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_15 :
    m9sbb_00ba_evBoxOk 8 ⟨1193, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_16 :
    m9sbb_00ba_evBoxOk 8 ⟨1195, 1197, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_17 :
    m9sbb_00ba_evBoxOk 8 ⟨1197, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_18 :
    m9sbb_00ba_evBoxOk 8 ⟨1199, 1201, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_19 :
    m9sbb_00ba_evBoxOk 8 ⟨1201, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_20 :
    m9sbb_00ba_evBoxOk 8 ⟨1203, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_21 :
    m9sbb_00ba_evBoxOk 8 ⟨1205, 1207, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_22 :
    m9sbb_00ba_evBoxOk 8 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_23 :
    m9sbb_00ba_evBoxOk 8 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_24 :
    m9sbb_00ba_evBoxOk 8 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_25 :
    m9sbb_00ba_evBoxOk 8 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_26 :
    m9sbb_00ba_evBoxOk 8 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_27 :
    m9sbb_00ba_evBoxOk 8 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_28 :
    m9sbb_00ba_evBoxOk 8 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_29 :
    m9sbb_00ba_evBoxOk 8 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_30 :
    m9sbb_00ba_evBoxOk 8 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_31 :
    m9sbb_00ba_evBoxOk 8 ⟨1225, 1229, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_32 :
    m9sbb_00ba_evBoxOk 8 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_33 :
    m9sbb_00ba_evBoxOk 8 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_34 :
    m9sbb_00ba_evBoxOk 8 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_35 :
    m9sbb_00ba_evBoxOk 8 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_36 :
    m9sbb_00ba_evBoxOk 8 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_37 :
    m9sbb_00ba_evBoxOk 8 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_38 :
    m9sbb_00ba_evBoxOk 8 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_39 :
    m9sbb_00ba_evBoxOk 8 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_40 :
    m9sbb_00ba_evBoxOk 8 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_41 :
    m9sbb_00ba_evBoxOk 8 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_42 :
    m9sbb_00ba_evBoxOk 8 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_43 :
    m9sbb_00ba_evBoxOk 8 ⟨1273, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_44 :
    m9sbb_00ba_evBoxOk 8 ⟨1277, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_45 :
    m9sbb_00ba_evBoxOk 8 ⟨1281, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_46 :
    m9sbb_00ba_evBoxOk 8 ⟨1285, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_47 :
    m9sbb_00ba_evBoxOk 8 ⟨1289, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_48 :
    m9sbb_00ba_evBoxOk 8 ⟨1293, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_49 :
    m9sbb_00ba_evBoxOk 8 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_50 :
    m9sbb_00ba_evBoxOk 8 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_51 :
    m9sbb_00ba_evBoxOk 8 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_52 :
    m9sbb_00ba_evBoxOk 8 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_53 :
    m9sbb_00ba_evBoxOk 8 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_54 :
    m9sbb_00ba_evBoxOk 8 ⟨1317, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_55 :
    m9sbb_00ba_evBoxOk 8 ⟨1321, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_56 :
    m9sbb_00ba_evBoxOk 8 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_57 :
    m9sbb_00ba_evBoxOk 8 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_58 :
    m9sbb_00ba_evBoxOk 8 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_59 :
    m9sbb_00ba_evBoxOk 8 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_60 :
    m9sbb_00ba_evBoxOk 8 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_61 :
    m9sbb_00ba_evBoxOk 8 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_62 :
    m9sbb_00ba_evBoxOk 8 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_63 :
    m9sbb_00ba_evBoxOk 8 ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_64 :
    m9sbb_00ba_evBoxOk 8 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_65 :
    m9sbb_00ba_evBoxOk 8 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_66 :
    m9sbb_00ba_evBoxOk 8 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_67 :
    m9sbb_00ba_evBoxOk 8 ⟨1347, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_68 :
    m9sbb_00ba_evBoxOk 8 ⟨1349, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_69 :
    m9sbb_00ba_evBoxOk 8 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_70 :
    m9sbb_00ba_evBoxOk 8 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_71 :
    m9sbb_00ba_evBoxOk 8 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_72 :
    m9sbb_00ba_evBoxOk 8 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_73 :
    m9sbb_00ba_evBoxOk 8 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_74 :
    m9sbb_00ba_evBoxOk 8 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_75 :
    m9sbb_00ba_evBoxOk 8 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_76 :
    m9sbb_00ba_evBoxOk 8 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_77 :
    m9sbb_00ba_evBoxOk 8 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_78 :
    m9sbb_00ba_evBoxOk 8 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_79 :
    m9sbb_00ba_evBoxOk 8 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_80 :
    m9sbb_00ba_evBoxOk 8 ⟨1373, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_81 :
    m9sbb_00ba_evBoxOk 8 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_82 :
    m9sbb_00ba_evBoxOk 8 ⟨1377, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_83 :
    m9sbb_00ba_evBoxOk 8 ⟨1379, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_84 :
    m9sbb_00ba_evBoxOk 8 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_85 :
    m9sbb_00ba_evBoxOk 8 ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_86 :
    m9sbb_00ba_evBoxOk 8 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_87 :
    m9sbb_00ba_evBoxOk 8 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_88 :
    m9sbb_00ba_evBoxOk 8 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_89 :
    m9sbb_00ba_evBoxOk 8 ⟨1403, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_90 :
    m9sbb_00ba_evBoxOk 8 ⟨1407, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_91 :
    m9sbb_00ba_evBoxOk 8 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_92 :
    m9sbb_00ba_evBoxOk 8 ⟨1415, 1419, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_93 :
    m9sbb_00ba_evBoxOk 8 ⟨1419, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_94 :
    m9sbb_00ba_evBoxOk 8 ⟨1423, 1427, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_95 :
    m9sbb_00ba_evBoxOk 8 ⟨1427, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_96 :
    m9sbb_00ba_evBoxOk 8 ⟨1431, 1435, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_97 :
    m9sbb_00ba_evBoxOk 8 ⟨1435, 1443, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_98 :
    m9sbb_00ba_evBoxOk 8 ⟨1443, 1451, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_99 :
    m9sbb_00ba_evBoxOk 8 ⟨1451, 1459, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_100 :
    m9sbb_00ba_evBoxOk 8 ⟨1459, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_101 :
    m9sbb_00ba_evBoxOk 8 ⟨1467, 1475, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_102 :
    m9sbb_00ba_evBoxOk 8 ⟨1475, 1483, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_103 :
    m9sbb_00ba_evBoxOk 8 ⟨1483, 1491, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_104 :
    m9sbb_00ba_evBoxOk 8 ⟨1491, 1499, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_105 :
    m9sbb_00ba_evBoxOk 8 ⟨1499, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_106 :
    m9sbb_00ba_evBoxOk 8 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_107 :
    m9sbb_00ba_evBoxOk 8 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_108 :
    m9sbb_00ba_evBoxOk 8 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_109 :
    m9sbb_00ba_evBoxOk 8 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_110 :
    m9sbb_00ba_evBoxOk 8 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_111 :
    m9sbb_00ba_evBoxOk 8 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_112 :
    m9sbb_00ba_evBoxOk 8 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_113 :
    m9sbb_00ba_evBoxOk 8 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_114 :
    m9sbb_00ba_evBoxOk 8 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_115 :
    m9sbb_00ba_evBoxOk 8 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_116 :
    m9sbb_00ba_evBoxOk 8 ⟨1587, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_117 :
    m9sbb_00ba_evBoxOk 8 ⟨1595, 1611, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_118 :
    m9sbb_00ba_evBoxOk 8 ⟨1611, 1627, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_119 :
    m9sbb_00ba_evBoxOk 8 ⟨1627, 1643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_120 :
    m9sbb_00ba_evBoxOk 8 ⟨1643, 1659, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_121 :
    m9sbb_00ba_evBoxOk 8 ⟨1659, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_122 :
    m9sbb_00ba_evBoxOk 8 ⟨1675, 1691, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_123 :
    m9sbb_00ba_evBoxOk 8 ⟨1691, 1707, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_124 :
    m9sbb_00ba_evBoxOk 8 ⟨1707, 1723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_125 :
    m9sbb_00ba_evBoxOk 8 ⟨1723, 1739, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_126 :
    m9sbb_00ba_evBoxOk 8 ⟨1739, 1755, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_127 :
    m9sbb_00ba_evBoxOk 8 ⟨1755, 1771, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_128 :
    m9sbb_00ba_evBoxOk 8 ⟨1771, 1787, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_129 :
    m9sbb_00ba_evBoxOk 8 ⟨1787, 1803, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_130 :
    m9sbb_00ba_evBoxOk 8 ⟨1803, 1819, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_131 :
    m9sbb_00ba_evBoxOk 8 ⟨1819, 1835, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_132 :
    m9sbb_00ba_evBoxOk 8 ⟨1835, 1851, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_133 :
    m9sbb_00ba_evBoxOk 8 ⟨1851, 1867, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_134 :
    m9sbb_00ba_evBoxOk 8 ⟨1867, 1883, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_135 :
    m9sbb_00ba_evBoxOk 8 ⟨1883, 1899, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_136 :
    m9sbb_00ba_evBoxOk 8 ⟨1899, 1915, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_137 :
    m9sbb_00ba_evBoxOk 8 ⟨1915, 1931, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_138 :
    m9sbb_00ba_evBoxOk 8 ⟨1931, 1947, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_139 :
    m9sbb_00ba_evBoxOk 8 ⟨1947, 1963, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_140 :
    m9sbb_00ba_evBoxOk 8 ⟨1963, 1979, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_141 :
    m9sbb_00ba_evBoxOk 8 ⟨1979, 1995, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_142 :
    m9sbb_00ba_evBoxOk 8 ⟨1995, 2011, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_143 :
    m9sbb_00ba_evBoxOk 8 ⟨2011, 2027, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_144 :
    m9sbb_00ba_evBoxOk 8 ⟨2027, 2043, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_145 :
    m9sbb_00ba_evBoxOk 8 ⟨2043, 2059, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_146 :
    m9sbb_00ba_evBoxOk 8 ⟨2059, 2075, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_147 :
    m9sbb_00ba_evBoxOk 8 ⟨2075, 2091, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_148 :
    m9sbb_00ba_evBoxOk 8 ⟨2091, 2107, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_149 :
    m9sbb_00ba_evBoxOk 8 ⟨2107, 2123, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_150 :
    m9sbb_00ba_evBoxOk 8 ⟨2123, 2139, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_151 :
    m9sbb_00ba_evBoxOk 8 ⟨2139, 2155, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_152 :
    m9sbb_00ba_evBoxOk 8 ⟨2155, 2171, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_153 :
    m9sbb_00ba_evBoxOk 8 ⟨2171, 2187, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_154 :
    m9sbb_00ba_evBoxOk 8 ⟨2187, 2203, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_155 :
    m9sbb_00ba_evBoxOk 8 ⟨2203, 2219, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_156 :
    m9sbb_00ba_evBoxOk 8 ⟨2219, 2251, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_157 :
    m9sbb_00ba_evBoxOk 8 ⟨2251, 2283, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_158 :
    m9sbb_00ba_evBoxOk 8 ⟨2283, 2315, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_159 :
    m9sbb_00ba_evBoxOk 8 ⟨2315, 2347, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_160 :
    m9sbb_00ba_evBoxOk 8 ⟨2347, 2379, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_161 :
    m9sbb_00ba_evBoxOk 8 ⟨2379, 2411, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_162 :
    m9sbb_00ba_evBoxOk 8 ⟨2411, 2443, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_163 :
    m9sbb_00ba_evBoxOk 8 ⟨2443, 2475, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_164 :
    m9sbb_00ba_evBoxOk 8 ⟨2475, 2507, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_165 :
    m9sbb_00ba_evBoxOk 8 ⟨2507, 2539, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_166 :
    m9sbb_00ba_evBoxOk 8 ⟨2539, 2571, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_167 :
    m9sbb_00ba_evBoxOk 8 ⟨2571, 2603, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_168 :
    m9sbb_00ba_evBoxOk 8 ⟨2603, 2635, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_169 :
    m9sbb_00ba_evBoxOk 8 ⟨2635, 2667, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_170 :
    m9sbb_00ba_evBoxOk 8 ⟨2667, 2699, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_171 :
    m9sbb_00ba_evBoxOk 8 ⟨2699, 2731, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_172 :
    m9sbb_00ba_evBoxOk 8 ⟨2731, 2763, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_173 :
    m9sbb_00ba_evBoxOk 8 ⟨2763, 2795, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_174 :
    m9sbb_00ba_evBoxOk 8 ⟨2795, 2827, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_175 :
    m9sbb_00ba_evBoxOk 8 ⟨2827, 2859, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_176 :
    m9sbb_00ba_evBoxOk 8 ⟨2859, 2891, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_177 :
    m9sbb_00ba_evBoxOk 8 ⟨2891, 2923, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_178 :
    m9sbb_00ba_evBoxOk 8 ⟨2923, 2955, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_179 :
    m9sbb_00ba_evBoxOk 8 ⟨2955, 2987, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_180 :
    m9sbb_00ba_evBoxOk 8 ⟨2987, 3019, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_181 :
    m9sbb_00ba_evBoxOk 8 ⟨3019, 3083, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_182 :
    m9sbb_00ba_evBoxOk 8 ⟨3083, 3147, 128, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_183 :
    m9sbb_00ba_evBoxOk 8 ⟨3147, 3211, 128, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_184 :
    m9sbb_00ba_evBoxOk 8 ⟨3211, 3275, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_185 :
    m9sbb_00ba_evBoxOk 8 ⟨3275, 3339, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_186 :
    m9sbb_00ba_evBoxOk 8 ⟨3339, 3403, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_187 :
    m9sbb_00ba_evBoxOk 8 ⟨3403, 3467, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_188 :
    m9sbb_00ba_evBoxOk 8 ⟨3467, 3531, 128, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_189 :
    m9sbb_00ba_evBoxOk 8 ⟨3531, 3595, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_190 :
    m9sbb_00ba_evBoxOk 8 ⟨3595, 3659, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_191 :
    m9sbb_00ba_evBoxOk 8 ⟨3659, 3723, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_192 :
    m9sbb_00ba_evBoxOk 8 ⟨3723, 3787, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_193 :
    m9sbb_00ba_evBoxOk 8 ⟨3787, 3851, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_194 :
    m9sbb_00ba_evBoxOk 8 ⟨3851, 3915, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_195 :
    m9sbb_00ba_evBoxOk 8 ⟨3915, 3979, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_196 :
    m9sbb_00ba_evBoxOk 8 ⟨3979, 4043, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_197 :
    m9sbb_00ba_evBoxOk 8 ⟨4043, 4107, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_198 :
    m9sbb_00ba_evBoxOk 8 ⟨4107, 4171, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_199 :
    m9sbb_00ba_evBoxOk 8 ⟨4171, 4235, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_200 :
    m9sbb_00ba_evBoxOk 8 ⟨4235, 4299, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_201 :
    m9sbb_00ba_evBoxOk 8 ⟨4299, 4363, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_202 :
    m9sbb_00ba_evBoxOk 8 ⟨4363, 4491, 128, 7, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_203 :
    m9sbb_00ba_evBoxOk 8 ⟨4491, 4619, 128, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_204 :
    m9sbb_00ba_evBoxOk 8 ⟨4619, 4747, 128, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_205 :
    m9sbb_00ba_evBoxOk 8 ⟨4747, 4875, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_206 :
    m9sbb_00ba_evBoxOk 8 ⟨4875, 5003, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_207 :
    m9sbb_00ba_evBoxOk 8 ⟨5003, 5131, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_208 :
    m9sbb_00ba_evBoxOk 8 ⟨5131, 5259, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_209 :
    m9sbb_00ba_evBoxOk 8 ⟨5259, 5387, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_210 :
    m9sbb_00ba_evBoxOk 8 ⟨5387, 5515, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_211 :
    m9sbb_00ba_evBoxOk 8 ⟨5515, 5643, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_212 :
    m9sbb_00ba_evBoxOk 8 ⟨5643, 5771, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_213 :
    m9sbb_00ba_evBoxOk 8 ⟨5771, 5899, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_214 :
    m9sbb_00ba_evBoxOk 8 ⟨11798, 12043, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_215 :
    m9sbb_00ba_evBoxOk 8 ⟨12043, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      1333 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      9 1 (m9sbb_00ba_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_59 <|
  hr
private theorem m9sbb_00ba_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      1643 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      1333 128 (m9sbb_00ba_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_119 <|
  hr
private theorem m9sbb_00ba_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      2987 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      1643 128 (m9sbb_00ba_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_179 <|
  hr
private theorem m9sbb_00ba_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      2987 128 m9sbb_00ba_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_ev8_215 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sbb_00ba_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_m11 m9sbb_00ba_m12 m9sbb_00ba_m22
      m9sbb_00ba_m11Col m9sbb_00ba_m12Col m9sbb_00ba_m22Col
      m9sbb_00ba_hsI m9sbb_00ba_hσI m9sbb_00ba_heI
      8 48 1
      9 1 m9sbb_00ba_ev8_boxes = true :=
  m9sbb_00ba_ev8_ok_s0 <|
  m9sbb_00ba_ev8_ok_s1 <|
  m9sbb_00ba_ev8_ok_s2 <|
  m9sbb_00ba_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
