/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806bbCore

/-!
# Mixed Even Chunk 4 for `[0.51675,0.517]x[1.399,1.3995]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t08_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06bb_ev8_0 :
    m9t08_06bb_evBoxOk 8 ⟨2304, 2305, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_1 :
    m9t08_06bb_evBoxOk 8 ⟨2305, 2306, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_2 :
    m9t08_06bb_evBoxOk 8 ⟨2306, 2307, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_3 :
    m9t08_06bb_evBoxOk 8 ⟨2307, 2308, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_4 :
    m9t08_06bb_evBoxOk 8 ⟨2308, 2309, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_5 :
    m9t08_06bb_evBoxOk 8 ⟨2309, 2310, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_6 :
    m9t08_06bb_evBoxOk 8 ⟨2310, 2311, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_7 :
    m9t08_06bb_evBoxOk 8 ⟨2311, 2312, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_8 :
    m9t08_06bb_evBoxOk 8 ⟨1156, 1157, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_9 :
    m9t08_06bb_evBoxOk 8 ⟨1157, 1158, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_10 :
    m9t08_06bb_evBoxOk 8 ⟨1158, 1159, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_11 :
    m9t08_06bb_evBoxOk 8 ⟨1159, 1160, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_12 :
    m9t08_06bb_evBoxOk 8 ⟨1160, 1161, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_13 :
    m9t08_06bb_evBoxOk 8 ⟨1161, 1163, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_14 :
    m9t08_06bb_evBoxOk 8 ⟨1163, 1165, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_15 :
    m9t08_06bb_evBoxOk 8 ⟨1165, 1167, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_16 :
    m9t08_06bb_evBoxOk 8 ⟨1167, 1169, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_17 :
    m9t08_06bb_evBoxOk 8 ⟨1169, 1171, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_18 :
    m9t08_06bb_evBoxOk 8 ⟨1171, 1173, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_19 :
    m9t08_06bb_evBoxOk 8 ⟨1173, 1175, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_20 :
    m9t08_06bb_evBoxOk 8 ⟨1175, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_21 :
    m9t08_06bb_evBoxOk 8 ⟨1179, 1183, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_22 :
    m9t08_06bb_evBoxOk 8 ⟨1183, 1187, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_23 :
    m9t08_06bb_evBoxOk 8 ⟨1187, 1191, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_24 :
    m9t08_06bb_evBoxOk 8 ⟨1191, 1195, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_25 :
    m9t08_06bb_evBoxOk 8 ⟨1195, 1199, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_26 :
    m9t08_06bb_evBoxOk 8 ⟨1199, 1203, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_27 :
    m9t08_06bb_evBoxOk 8 ⟨1203, 1207, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_28 :
    m9t08_06bb_evBoxOk 8 ⟨1207, 1211, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_29 :
    m9t08_06bb_evBoxOk 8 ⟨1211, 1215, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_30 :
    m9t08_06bb_evBoxOk 8 ⟨1215, 1219, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_31 :
    m9t08_06bb_evBoxOk 8 ⟨1219, 1223, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_32 :
    m9t08_06bb_evBoxOk 8 ⟨1223, 1227, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_33 :
    m9t08_06bb_evBoxOk 8 ⟨1227, 1231, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_34 :
    m9t08_06bb_evBoxOk 8 ⟨1231, 1235, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_35 :
    m9t08_06bb_evBoxOk 8 ⟨1235, 1239, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_36 :
    m9t08_06bb_evBoxOk 8 ⟨1239, 1243, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_37 :
    m9t08_06bb_evBoxOk 8 ⟨1243, 1247, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_38 :
    m9t08_06bb_evBoxOk 8 ⟨1247, 1251, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_39 :
    m9t08_06bb_evBoxOk 8 ⟨1251, 1255, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_40 :
    m9t08_06bb_evBoxOk 8 ⟨1255, 1259, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_41 :
    m9t08_06bb_evBoxOk 8 ⟨1259, 1263, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_42 :
    m9t08_06bb_evBoxOk 8 ⟨1263, 1267, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_43 :
    m9t08_06bb_evBoxOk 8 ⟨1267, 1271, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_44 :
    m9t08_06bb_evBoxOk 8 ⟨1271, 1275, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_45 :
    m9t08_06bb_evBoxOk 8 ⟨1275, 1279, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_46 :
    m9t08_06bb_evBoxOk 8 ⟨1279, 1283, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_47 :
    m9t08_06bb_evBoxOk 8 ⟨1283, 1287, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_48 :
    m9t08_06bb_evBoxOk 8 ⟨1287, 1291, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_49 :
    m9t08_06bb_evBoxOk 8 ⟨1291, 1295, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_50 :
    m9t08_06bb_evBoxOk 8 ⟨1295, 1299, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_51 :
    m9t08_06bb_evBoxOk 8 ⟨1299, 1303, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_52 :
    m9t08_06bb_evBoxOk 8 ⟨1303, 1307, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_53 :
    m9t08_06bb_evBoxOk 8 ⟨1307, 1311, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_54 :
    m9t08_06bb_evBoxOk 8 ⟨1311, 1315, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_55 :
    m9t08_06bb_evBoxOk 8 ⟨1315, 1319, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_56 :
    m9t08_06bb_evBoxOk 8 ⟨1319, 1323, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_57 :
    m9t08_06bb_evBoxOk 8 ⟨1323, 1327, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_58 :
    m9t08_06bb_evBoxOk 8 ⟨1327, 1331, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_59 :
    m9t08_06bb_evBoxOk 8 ⟨1331, 1335, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_60 :
    m9t08_06bb_evBoxOk 8 ⟨1335, 1339, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_61 :
    m9t08_06bb_evBoxOk 8 ⟨1339, 1343, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_62 :
    m9t08_06bb_evBoxOk 8 ⟨1343, 1347, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_63 :
    m9t08_06bb_evBoxOk 8 ⟨1347, 1349, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_64 :
    m9t08_06bb_evBoxOk 8 ⟨1349, 1351, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_65 :
    m9t08_06bb_evBoxOk 8 ⟨1351, 1353, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_66 :
    m9t08_06bb_evBoxOk 8 ⟨1353, 1355, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_67 :
    m9t08_06bb_evBoxOk 8 ⟨1355, 1357, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_68 :
    m9t08_06bb_evBoxOk 8 ⟨1357, 1359, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_69 :
    m9t08_06bb_evBoxOk 8 ⟨1359, 1361, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_70 :
    m9t08_06bb_evBoxOk 8 ⟨1361, 1363, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_71 :
    m9t08_06bb_evBoxOk 8 ⟨1363, 1365, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_72 :
    m9t08_06bb_evBoxOk 8 ⟨1365, 1367, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_73 :
    m9t08_06bb_evBoxOk 8 ⟨1367, 1369, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_74 :
    m9t08_06bb_evBoxOk 8 ⟨1369, 1371, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_75 :
    m9t08_06bb_evBoxOk 8 ⟨1371, 1373, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_76 :
    m9t08_06bb_evBoxOk 8 ⟨1373, 1375, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_77 :
    m9t08_06bb_evBoxOk 8 ⟨1375, 1377, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_78 :
    m9t08_06bb_evBoxOk 8 ⟨1377, 1379, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_79 :
    m9t08_06bb_evBoxOk 8 ⟨1379, 1381, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_80 :
    m9t08_06bb_evBoxOk 8 ⟨1381, 1383, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_81 :
    m9t08_06bb_evBoxOk 8 ⟨1383, 1384, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_82 :
    m9t08_06bb_evBoxOk 8 ⟨1384, 1385, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_83 :
    m9t08_06bb_evBoxOk 8 ⟨1385, 1386, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_84 :
    m9t08_06bb_evBoxOk 8 ⟨1386, 1387, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_85 :
    m9t08_06bb_evBoxOk 8 ⟨1387, 1388, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_86 :
    m9t08_06bb_evBoxOk 8 ⟨1388, 1389, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_87 :
    m9t08_06bb_evBoxOk 8 ⟨1389, 1390, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_88 :
    m9t08_06bb_evBoxOk 8 ⟨1390, 1391, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_89 :
    m9t08_06bb_evBoxOk 8 ⟨1391, 1392, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_90 :
    m9t08_06bb_evBoxOk 8 ⟨1392, 1393, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_91 :
    m9t08_06bb_evBoxOk 8 ⟨1393, 1394, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_92 :
    m9t08_06bb_evBoxOk 8 ⟨1394, 1395, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_93 :
    m9t08_06bb_evBoxOk 8 ⟨1395, 1396, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_94 :
    m9t08_06bb_evBoxOk 8 ⟨1396, 1397, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_95 :
    m9t08_06bb_evBoxOk 8 ⟨1397, 1398, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_96 :
    m9t08_06bb_evBoxOk 8 ⟨1398, 1399, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_97 :
    m9t08_06bb_evBoxOk 8 ⟨1399, 1400, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_98 :
    m9t08_06bb_evBoxOk 8 ⟨700, 701, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_99 :
    m9t08_06bb_evBoxOk 8 ⟨701, 702, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_100 :
    m9t08_06bb_evBoxOk 8 ⟨702, 703, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_101 :
    m9t08_06bb_evBoxOk 8 ⟨703, 704, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_102 :
    m9t08_06bb_evBoxOk 8 ⟨704, 705, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_103 :
    m9t08_06bb_evBoxOk 8 ⟨705, 706, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_104 :
    m9t08_06bb_evBoxOk 8 ⟨706, 707, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_105 :
    m9t08_06bb_evBoxOk 8 ⟨707, 708, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_106 :
    m9t08_06bb_evBoxOk 8 ⟨708, 709, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_107 :
    m9t08_06bb_evBoxOk 8 ⟨709, 710, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_108 :
    m9t08_06bb_evBoxOk 8 ⟨710, 711, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_109 :
    m9t08_06bb_evBoxOk 8 ⟨711, 712, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_110 :
    m9t08_06bb_evBoxOk 8 ⟨712, 713, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_111 :
    m9t08_06bb_evBoxOk 8 ⟨713, 714, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_112 :
    m9t08_06bb_evBoxOk 8 ⟨714, 715, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_113 :
    m9t08_06bb_evBoxOk 8 ⟨715, 716, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_114 :
    m9t08_06bb_evBoxOk 8 ⟨716, 717, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_115 :
    m9t08_06bb_evBoxOk 8 ⟨717, 718, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_116 :
    m9t08_06bb_evBoxOk 8 ⟨718, 719, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_117 :
    m9t08_06bb_evBoxOk 8 ⟨719, 720, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_118 :
    m9t08_06bb_evBoxOk 8 ⟨720, 721, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_119 :
    m9t08_06bb_evBoxOk 8 ⟨721, 722, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_120 :
    m9t08_06bb_evBoxOk 8 ⟨722, 723, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_121 :
    m9t08_06bb_evBoxOk 8 ⟨723, 724, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_122 :
    m9t08_06bb_evBoxOk 8 ⟨724, 725, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_123 :
    m9t08_06bb_evBoxOk 8 ⟨725, 726, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_124 :
    m9t08_06bb_evBoxOk 8 ⟨363, 364, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_125 :
    m9t08_06bb_evBoxOk 8 ⟨364, 365, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_126 :
    m9t08_06bb_evBoxOk 8 ⟨365, 366, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_127 :
    m9t08_06bb_evBoxOk 8 ⟨366, 367, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_128 :
    m9t08_06bb_evBoxOk 8 ⟨367, 368, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_129 :
    m9t08_06bb_evBoxOk 8 ⟨368, 369, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_130 :
    m9t08_06bb_evBoxOk 8 ⟨369, 370, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_131 :
    m9t08_06bb_evBoxOk 8 ⟨370, 371, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_132 :
    m9t08_06bb_evBoxOk 8 ⟨371, 372, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_133 :
    m9t08_06bb_evBoxOk 8 ⟨372, 373, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_134 :
    m9t08_06bb_evBoxOk 8 ⟨373, 374, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_135 :
    m9t08_06bb_evBoxOk 8 ⟨374, 375, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_136 :
    m9t08_06bb_evBoxOk 8 ⟨375, 376, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_137 :
    m9t08_06bb_evBoxOk 8 ⟨376, 377, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_138 :
    m9t08_06bb_evBoxOk 8 ⟨377, 378, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_139 :
    m9t08_06bb_evBoxOk 8 ⟨378, 379, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_140 :
    m9t08_06bb_evBoxOk 8 ⟨379, 380, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_141 :
    m9t08_06bb_evBoxOk 8 ⟨380, 381, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_142 :
    m9t08_06bb_evBoxOk 8 ⟨381, 382, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_143 :
    m9t08_06bb_evBoxOk 8 ⟨382, 383, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_144 :
    m9t08_06bb_evBoxOk 8 ⟨383, 384, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_145 :
    m9t08_06bb_evBoxOk 8 ⟨384, 385, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_146 :
    m9t08_06bb_evBoxOk 8 ⟨385, 386, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_147 :
    m9t08_06bb_evBoxOk 8 ⟨193, 194, 16, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_148 :
    m9t08_06bb_evBoxOk 8 ⟨194, 195, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_149 :
    m9t08_06bb_evBoxOk 8 ⟨195, 196, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_150 :
    m9t08_06bb_evBoxOk 8 ⟨196, 197, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_151 :
    m9t08_06bb_evBoxOk 8 ⟨197, 198, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_152 :
    m9t08_06bb_evBoxOk 8 ⟨198, 199, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_153 :
    m9t08_06bb_evBoxOk 8 ⟨199, 200, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_154 :
    m9t08_06bb_evBoxOk 8 ⟨200, 201, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_155 :
    m9t08_06bb_evBoxOk 8 ⟨201, 202, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_156 :
    m9t08_06bb_evBoxOk 8 ⟨202, 203, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_157 :
    m9t08_06bb_evBoxOk 8 ⟨203, 204, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_158 :
    m9t08_06bb_evBoxOk 8 ⟨204, 205, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_159 :
    m9t08_06bb_evBoxOk 8 ⟨205, 206, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_160 :
    m9t08_06bb_evBoxOk 8 ⟨206, 207, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_161 :
    m9t08_06bb_evBoxOk 8 ⟨207, 208, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_162 :
    m9t08_06bb_evBoxOk 8 ⟨208, 209, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_163 :
    m9t08_06bb_evBoxOk 8 ⟨209, 210, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_164 :
    m9t08_06bb_evBoxOk 8 ⟨210, 211, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_165 :
    m9t08_06bb_evBoxOk 8 ⟨211, 212, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_166 :
    m9t08_06bb_evBoxOk 8 ⟨212, 213, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_167 :
    m9t08_06bb_evBoxOk 8 ⟨213, 214, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_168 :
    m9t08_06bb_evBoxOk 8 ⟨214, 215, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_169 :
    m9t08_06bb_evBoxOk 8 ⟨215, 216, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_170 :
    m9t08_06bb_evBoxOk 8 ⟨108, 109, 8, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_171 :
    m9t08_06bb_evBoxOk 8 ⟨109, 110, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_172 :
    m9t08_06bb_evBoxOk 8 ⟨110, 111, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_173 :
    m9t08_06bb_evBoxOk 8 ⟨111, 112, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_174 :
    m9t08_06bb_evBoxOk 8 ⟨112, 113, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_175 :
    m9t08_06bb_evBoxOk 8 ⟨113, 114, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_176 :
    m9t08_06bb_evBoxOk 8 ⟨114, 115, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_177 :
    m9t08_06bb_evBoxOk 8 ⟨115, 116, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_178 :
    m9t08_06bb_evBoxOk 8 ⟨116, 117, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_179 :
    m9t08_06bb_evBoxOk 8 ⟨117, 118, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_180 :
    m9t08_06bb_evBoxOk 8 ⟨118, 119, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_181 :
    m9t08_06bb_evBoxOk 8 ⟨119, 120, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_182 :
    m9t08_06bb_evBoxOk 8 ⟨120, 121, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_183 :
    m9t08_06bb_evBoxOk 8 ⟨121, 122, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_184 :
    m9t08_06bb_evBoxOk 8 ⟨122, 123, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_185 :
    m9t08_06bb_evBoxOk 8 ⟨123, 124, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_186 :
    m9t08_06bb_evBoxOk 8 ⟨124, 125, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_187 :
    m9t08_06bb_evBoxOk 8 ⟨125, 126, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_188 :
    m9t08_06bb_evBoxOk 8 ⟨126, 127, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_189 :
    m9t08_06bb_evBoxOk 8 ⟨127, 128, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_190 :
    m9t08_06bb_evBoxOk 8 ⟨128, 129, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_191 :
    m9t08_06bb_evBoxOk 8 ⟨129, 130, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_192 :
    m9t08_06bb_evBoxOk 8 ⟨65, 66, 4, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_193 :
    m9t08_06bb_evBoxOk 8 ⟨66, 67, 4, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_194 :
    m9t08_06bb_evBoxOk 8 ⟨67, 68, 4, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_195 :
    m9t08_06bb_evBoxOk 8 ⟨68, 69, 4, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_196 :
    m9t08_06bb_evBoxOk 8 ⟨69, 70, 4, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_197 :
    m9t08_06bb_evBoxOk 8 ⟨70, 71, 4, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_198 :
    m9t08_06bb_evBoxOk 8 ⟨71, 72, 4, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_199 :
    m9t08_06bb_evBoxOk 8 ⟨72, 73, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_200 :
    m9t08_06bb_evBoxOk 8 ⟨73, 74, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_201 :
    m9t08_06bb_evBoxOk 8 ⟨74, 75, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_202 :
    m9t08_06bb_evBoxOk 8 ⟨75, 76, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_203 :
    m9t08_06bb_evBoxOk 8 ⟨76, 77, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_204 :
    m9t08_06bb_evBoxOk 8 ⟨77, 78, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_205 :
    m9t08_06bb_evBoxOk 8 ⟨78, 79, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_206 :
    m9t08_06bb_evBoxOk 8 ⟨79, 80, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_207 :
    m9t08_06bb_evBoxOk 8 ⟨80, 81, 4, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_208 :
    m9t08_06bb_evBoxOk 8 ⟨81, 83, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_209 :
    m9t08_06bb_evBoxOk 8 ⟨83, 85, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_210 :
    m9t08_06bb_evBoxOk 8 ⟨85, 87, 4, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_211 :
    m9t08_06bb_evBoxOk 8 ⟨87, 89, 4, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_212 :
    m9t08_06bb_evBoxOk 8 ⟨89, 91, 4, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_213 :
    m9t08_06bb_evBoxOk 8 ⟨91, 93, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_214 :
    m9t08_06bb_evBoxOk 8 ⟨93, 95, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_215 :
    m9t08_06bb_evBoxOk 8 ⟨95, 97, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_216 :
    m9t08_06bb_evBoxOk 8 ⟨97, 99, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_217 :
    m9t08_06bb_evBoxOk 8 ⟨99, 101, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_218 :
    m9t08_06bb_evBoxOk 8 ⟨101, 103, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_219 :
    m9t08_06bb_evBoxOk 8 ⟨103, 105, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_220 :
    m9t08_06bb_evBoxOk 8 ⟨105, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_221 :
    m9t08_06bb_evBoxOk 8 ⟨107, 109, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_222 :
    m9t08_06bb_evBoxOk 8 ⟨109, 113, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_223 :
    m9t08_06bb_evBoxOk 8 ⟨113, 117, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_224 :
    m9t08_06bb_evBoxOk 8 ⟨117, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_225 :
    m9t08_06bb_evBoxOk 8 ⟨121, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_226 :
    m9t08_06bb_evBoxOk 8 ⟨125, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_227 :
    m9t08_06bb_evBoxOk 8 ⟨129, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_228 :
    m9t08_06bb_evBoxOk 8 ⟨133, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_229 :
    m9t08_06bb_evBoxOk 8 ⟨137, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_230 :
    m9t08_06bb_evBoxOk 8 ⟨141, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_231 :
    m9t08_06bb_evBoxOk 8 ⟨145, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_232 :
    m9t08_06bb_evBoxOk 8 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_233 :
    m9t08_06bb_evBoxOk 8 ⟨153, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_234 :
    m9t08_06bb_evBoxOk 8 ⟨157, 161, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_235 :
    m9t08_06bb_evBoxOk 8 ⟨161, 165, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_236 :
    m9t08_06bb_evBoxOk 8 ⟨165, 169, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_237 :
    m9t08_06bb_evBoxOk 8 ⟨169, 173, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_238 :
    m9t08_06bb_evBoxOk 8 ⟨173, 177, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_239 :
    m9t08_06bb_evBoxOk 8 ⟨177, 185, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_240 :
    m9t08_06bb_evBoxOk 8 ⟨185, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_241 :
    m9t08_06bb_evBoxOk 8 ⟨193, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_242 :
    m9t08_06bb_evBoxOk 8 ⟨201, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_243 :
    m9t08_06bb_evBoxOk 8 ⟨209, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_244 :
    m9t08_06bb_evBoxOk 8 ⟨217, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_245 :
    m9t08_06bb_evBoxOk 8 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_246 :
    m9t08_06bb_evBoxOk 8 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      1335 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      9 1 (m9t08_06bb_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_59 <|
  hr
private theorem m9t08_06bb_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      722 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      1335 128 (m9t08_06bb_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_119 <|
  hr
private theorem m9t08_06bb_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      118 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      722 64 (m9t08_06bb_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_179 <|
  hr
private theorem m9t08_06bb_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      185 4 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      118 8 (m9t08_06bb_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_239 <|
  hr
private theorem m9t08_06bb_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      185 4 m9t08_06bb_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_ev8_246 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_06bb_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_m11 m9t08_06bb_m12 m9t08_06bb_m22
      m9t08_06bb_m11Col m9t08_06bb_m12Col m9t08_06bb_m22Col
      m9t08_06bb_hsI m9t08_06bb_hσI m9t08_06bb_heI
      8 60 1
      9 1 m9t08_06bb_ev8_boxes = true :=
  m9t08_06bb_ev8_ok_s0 <|
  m9t08_06bb_ev8_ok_s1 <|
  m9t08_06bb_ev8_ok_s2 <|
  m9t08_06bb_ev8_ok_s3 <|
  m9t08_06bb_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
