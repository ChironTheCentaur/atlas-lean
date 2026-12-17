/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B07Core

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.399,1.3992]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r4b_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_07_od3_0 :
    b6r4b_07_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_1 :
    b6r4b_07_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_2 :
    b6r4b_07_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_3 :
    b6r4b_07_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_4 :
    b6r4b_07_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_5 :
    b6r4b_07_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_6 :
    b6r4b_07_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_7 :
    b6r4b_07_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_8 :
    b6r4b_07_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_9 :
    b6r4b_07_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_10 :
    b6r4b_07_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_11 :
    b6r4b_07_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_12 :
    b6r4b_07_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_13 :
    b6r4b_07_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_14 :
    b6r4b_07_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_15 :
    b6r4b_07_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_16 :
    b6r4b_07_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_17 :
    b6r4b_07_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_18 :
    b6r4b_07_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_19 :
    b6r4b_07_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_20 :
    b6r4b_07_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_21 :
    b6r4b_07_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_22 :
    b6r4b_07_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_23 :
    b6r4b_07_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_24 :
    b6r4b_07_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_25 :
    b6r4b_07_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_26 :
    b6r4b_07_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_27 :
    b6r4b_07_odBoxOk 3
      ⟨584, 585, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_28 :
    b6r4b_07_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_29 :
    b6r4b_07_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_30 :
    b6r4b_07_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_31 :
    b6r4b_07_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_32 :
    b6r4b_07_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_33 :
    b6r4b_07_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_34 :
    b6r4b_07_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_35 :
    b6r4b_07_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_36 :
    b6r4b_07_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_37 :
    b6r4b_07_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_38 :
    b6r4b_07_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_39 :
    b6r4b_07_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_40 :
    b6r4b_07_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_41 :
    b6r4b_07_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_42 :
    b6r4b_07_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_43 :
    b6r4b_07_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_44 :
    b6r4b_07_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_45 :
    b6r4b_07_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_46 :
    b6r4b_07_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_47 :
    b6r4b_07_odBoxOk 3
      ⟨1189, 1190, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_48 :
    b6r4b_07_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_49 :
    b6r4b_07_odBoxOk 3
      ⟨1191, 1193, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_50 :
    b6r4b_07_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_51 :
    b6r4b_07_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_52 :
    b6r4b_07_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_53 :
    b6r4b_07_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_54 :
    b6r4b_07_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_55 :
    b6r4b_07_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_56 :
    b6r4b_07_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_57 :
    b6r4b_07_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_58 :
    b6r4b_07_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_59 :
    b6r4b_07_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_60 :
    b6r4b_07_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_61 :
    b6r4b_07_odBoxOk 3
      ⟨1215, 1219, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_62 :
    b6r4b_07_odBoxOk 3
      ⟨1219, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_63 :
    b6r4b_07_odBoxOk 3
      ⟨1223, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_64 :
    b6r4b_07_odBoxOk 3
      ⟨1227, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_65 :
    b6r4b_07_odBoxOk 3
      ⟨1231, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_66 :
    b6r4b_07_odBoxOk 3
      ⟨1235, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_67 :
    b6r4b_07_odBoxOk 3
      ⟨1239, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_68 :
    b6r4b_07_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_69 :
    b6r4b_07_odBoxOk 3
      ⟨1247, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_70 :
    b6r4b_07_odBoxOk 3
      ⟨1251, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_71 :
    b6r4b_07_odBoxOk 3
      ⟨1255, 1259, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_72 :
    b6r4b_07_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_73 :
    b6r4b_07_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_74 :
    b6r4b_07_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_75 :
    b6r4b_07_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_76 :
    b6r4b_07_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_77 :
    b6r4b_07_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_78 :
    b6r4b_07_odBoxOk 3
      ⟨1283, 1287, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_79 :
    b6r4b_07_odBoxOk 3
      ⟨1287, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_80 :
    b6r4b_07_odBoxOk 3
      ⟨1291, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_81 :
    b6r4b_07_odBoxOk 3
      ⟨1295, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_82 :
    b6r4b_07_odBoxOk 3
      ⟨1299, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_83 :
    b6r4b_07_odBoxOk 3
      ⟨1303, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_84 :
    b6r4b_07_odBoxOk 3
      ⟨1307, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_85 :
    b6r4b_07_odBoxOk 3
      ⟨1311, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_86 :
    b6r4b_07_odBoxOk 3
      ⟨1315, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_87 :
    b6r4b_07_odBoxOk 3
      ⟨1319, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_88 :
    b6r4b_07_odBoxOk 3
      ⟨1323, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_89 :
    b6r4b_07_odBoxOk 3
      ⟨1327, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_90 :
    b6r4b_07_odBoxOk 3
      ⟨1331, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_91 :
    b6r4b_07_odBoxOk 3
      ⟨1335, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_92 :
    b6r4b_07_odBoxOk 3
      ⟨1339, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_93 :
    b6r4b_07_odBoxOk 3
      ⟨1343, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_94 :
    b6r4b_07_odBoxOk 3
      ⟨1347, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_95 :
    b6r4b_07_odBoxOk 3
      ⟨1351, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_96 :
    b6r4b_07_odBoxOk 3
      ⟨1355, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_97 :
    b6r4b_07_odBoxOk 3
      ⟨1359, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_98 :
    b6r4b_07_odBoxOk 3
      ⟨1363, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_99 :
    b6r4b_07_odBoxOk 3
      ⟨1367, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_100 :
    b6r4b_07_odBoxOk 3
      ⟨1371, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_101 :
    b6r4b_07_odBoxOk 3
      ⟨1375, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_102 :
    b6r4b_07_odBoxOk 3
      ⟨1379, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_103 :
    b6r4b_07_odBoxOk 3
      ⟨1383, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_104 :
    b6r4b_07_odBoxOk 3
      ⟨1387, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_105 :
    b6r4b_07_odBoxOk 3
      ⟨1391, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_106 :
    b6r4b_07_odBoxOk 3
      ⟨1395, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_107 :
    b6r4b_07_odBoxOk 3
      ⟨1399, 1403, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_108 :
    b6r4b_07_odBoxOk 3
      ⟨1403, 1407, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_109 :
    b6r4b_07_odBoxOk 3
      ⟨1407, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_110 :
    b6r4b_07_odBoxOk 3
      ⟨1411, 1415, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_111 :
    b6r4b_07_odBoxOk 3
      ⟨1415, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_112 :
    b6r4b_07_odBoxOk 3
      ⟨1419, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_113 :
    b6r4b_07_odBoxOk 3
      ⟨1423, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_114 :
    b6r4b_07_odBoxOk 3
      ⟨1427, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_115 :
    b6r4b_07_odBoxOk 3
      ⟨1431, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_116 :
    b6r4b_07_odBoxOk 3
      ⟨1435, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_117 :
    b6r4b_07_odBoxOk 3
      ⟨1439, 1443, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_118 :
    b6r4b_07_odBoxOk 3
      ⟨1443, 1447, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_119 :
    b6r4b_07_odBoxOk 3
      ⟨1447, 1451, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_120 :
    b6r4b_07_odBoxOk 3
      ⟨1451, 1455, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_121 :
    b6r4b_07_odBoxOk 3
      ⟨1455, 1459, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_122 :
    b6r4b_07_odBoxOk 3
      ⟨1459, 1463, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_123 :
    b6r4b_07_odBoxOk 3
      ⟨1463, 1467, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_124 :
    b6r4b_07_odBoxOk 3
      ⟨1467, 1475, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_125 :
    b6r4b_07_odBoxOk 3
      ⟨1475, 1483, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_126 :
    b6r4b_07_odBoxOk 3
      ⟨1483, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_127 :
    b6r4b_07_odBoxOk 3
      ⟨1491, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_128 :
    b6r4b_07_odBoxOk 3
      ⟨1499, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_129 :
    b6r4b_07_odBoxOk 3
      ⟨1507, 1515, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_130 :
    b6r4b_07_odBoxOk 3
      ⟨1515, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_131 :
    b6r4b_07_odBoxOk 3
      ⟨1523, 1531, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_132 :
    b6r4b_07_odBoxOk 3
      ⟨1531, 1539, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_133 :
    b6r4b_07_odBoxOk 3
      ⟨1539, 1547, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_134 :
    b6r4b_07_odBoxOk 3
      ⟨1547, 1555, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_135 :
    b6r4b_07_odBoxOk 3
      ⟨1555, 1563, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_136 :
    b6r4b_07_odBoxOk 3
      ⟨1563, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_137 :
    b6r4b_07_odBoxOk 3
      ⟨1579, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_138 :
    b6r4b_07_odBoxOk 3
      ⟨1595, 1611, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_139 :
    b6r4b_07_odBoxOk 3
      ⟨1611, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_140 :
    b6r4b_07_odBoxOk 3
      ⟨1627, 1643, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_141 :
    b6r4b_07_odBoxOk 3
      ⟨1643, 1659, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_142 :
    b6r4b_07_odBoxOk 3
      ⟨1659, 1675, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_143 :
    b6r4b_07_odBoxOk 3
      ⟨1675, 1691, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_144 :
    b6r4b_07_odBoxOk 3
      ⟨1691, 1707, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_145 :
    b6r4b_07_odBoxOk 3
      ⟨1707, 1723, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_146 :
    b6r4b_07_odBoxOk 3
      ⟨1723, 1739, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_147 :
    b6r4b_07_odBoxOk 3
      ⟨1739, 1755, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_148 :
    b6r4b_07_odBoxOk 3
      ⟨1755, 1771, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_149 :
    b6r4b_07_odBoxOk 3
      ⟨1771, 1803, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_150 :
    b6r4b_07_odBoxOk 3
      ⟨1803, 1835, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_151 :
    b6r4b_07_odBoxOk 3
      ⟨1835, 1867, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_152 :
    b6r4b_07_odBoxOk 3
      ⟨1867, 1899, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_153 :
    b6r4b_07_odBoxOk 3
      ⟨1899, 1931, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_154 :
    b6r4b_07_odBoxOk 3
      ⟨1931, 1963, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_155 :
    b6r4b_07_odBoxOk 3
      ⟨1963, 1995, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_156 :
    b6r4b_07_odBoxOk 3
      ⟨1995, 2027, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_157 :
    b6r4b_07_odBoxOk 3
      ⟨2027, 2059, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_158 :
    b6r4b_07_odBoxOk 3
      ⟨2059, 2091, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_159 :
    b6r4b_07_odBoxOk 3
      ⟨2091, 2123, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_160 :
    b6r4b_07_odBoxOk 3
      ⟨2123, 2155, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_161 :
    b6r4b_07_odBoxOk 3
      ⟨2155, 2187, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_162 :
    b6r4b_07_odBoxOk 3
      ⟨2187, 2219, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_163 :
    b6r4b_07_odBoxOk 3
      ⟨2219, 2251, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_164 :
    b6r4b_07_odBoxOk 3
      ⟨2251, 2283, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_165 :
    b6r4b_07_odBoxOk 3
      ⟨2283, 2315, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_166 :
    b6r4b_07_odBoxOk 3
      ⟨2315, 2379, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_167 :
    b6r4b_07_odBoxOk 3
      ⟨2379, 2443, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_168 :
    b6r4b_07_odBoxOk 3
      ⟨2443, 2507, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_169 :
    b6r4b_07_odBoxOk 3
      ⟨2507, 2571, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_170 :
    b6r4b_07_odBoxOk 3
      ⟨2571, 2635, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_171 :
    b6r4b_07_odBoxOk 3
      ⟨2635, 2699, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_172 :
    b6r4b_07_odBoxOk 3
      ⟨2699, 2763, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_173 :
    b6r4b_07_odBoxOk 3
      ⟨2763, 2827, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_174 :
    b6r4b_07_odBoxOk 3
      ⟨2827, 2891, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_175 :
    b6r4b_07_odBoxOk 3
      ⟨2891, 2955, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_176 :
    b6r4b_07_odBoxOk 3
      ⟨2955, 3019, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_177 :
    b6r4b_07_odBoxOk 3
      ⟨3019, 3083, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_178 :
    b6r4b_07_odBoxOk 3
      ⟨3083, 3147, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_179 :
    b6r4b_07_odBoxOk 3
      ⟨3147, 3211, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_180 :
    b6r4b_07_odBoxOk 3
      ⟨3211, 3275, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_181 :
    b6r4b_07_odBoxOk 3
      ⟨3275, 3339, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_182 :
    b6r4b_07_odBoxOk 3
      ⟨3339, 3403, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_183 :
    b6r4b_07_odBoxOk 3
      ⟨3403, 3467, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_184 :
    b6r4b_07_odBoxOk 3
      ⟨3467, 3531, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_185 :
    b6r4b_07_odBoxOk 3
      ⟨3531, 3659, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_186 :
    b6r4b_07_odBoxOk 3
      ⟨3659, 3787, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_187 :
    b6r4b_07_odBoxOk 3
      ⟨3787, 3915, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_188 :
    b6r4b_07_odBoxOk 3
      ⟨3915, 4043, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_189 :
    b6r4b_07_odBoxOk 3
      ⟨4043, 4171, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_190 :
    b6r4b_07_odBoxOk 3
      ⟨4171, 4299, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_191 :
    b6r4b_07_odBoxOk 3
      ⟨4299, 4427, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_192 :
    b6r4b_07_odBoxOk 3
      ⟨4427, 4555, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_193 :
    b6r4b_07_odBoxOk 3
      ⟨4555, 4683, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_194 :
    b6r4b_07_odBoxOk 3
      ⟨4683, 4811, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_195 :
    b6r4b_07_odBoxOk 3
      ⟨4811, 4939, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_196 :
    b6r4b_07_odBoxOk 3
      ⟨4939, 5067, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_197 :
    b6r4b_07_odBoxOk 3
      ⟨5067, 5323, 256, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_198 :
    b6r4b_07_odBoxOk 3
      ⟨5323, 5579, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_199 :
    b6r4b_07_odBoxOk 3
      ⟨5579, 5835, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_200 :
    b6r4b_07_odBoxOk 3
      ⟨5835, 6091, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_201 :
    b6r4b_07_odBoxOk 3
      ⟨6091, 6347, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_202 :
    b6r4b_07_odBoxOk 3
      ⟨6347, 6603, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_203 :
    b6r4b_07_odBoxOk 3
      ⟨6603, 6859, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_204 :
    b6r4b_07_odBoxOk 3
      ⟨6859, 7115, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_205 :
    b6r4b_07_odBoxOk 3
      ⟨7115, 7371, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_206 :
    b6r4b_07_odBoxOk 3
      ⟨7371, 7627, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_207 :
    b6r4b_07_odBoxOk 3
      ⟨7627, 8139, 256, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_208 :
    b6r4b_07_odBoxOk 3
      ⟨8139, 8651, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_209 :
    b6r4b_07_odBoxOk 3
      ⟨8651, 9163, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_210 :
    b6r4b_07_odBoxOk 3
      ⟨9163, 9675, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_211 :
    b6r4b_07_odBoxOk 3
      ⟨9675, 10187, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_212 :
    b6r4b_07_odBoxOk 3
      ⟨10187, 10699, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_213 :
    b6r4b_07_odBoxOk 3
      ⟨10699, 11211, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_214 :
    b6r4b_07_odBoxOk 3
      ⟨11211, 11723, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_215 :
    b6r4b_07_odBoxOk 3
      ⟨11723, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_07_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      1213 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      4 1 (b6r4b_07_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_59 <|
  hr
private theorem b6r4b_07_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      1451 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      1213 256 (b6r4b_07_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_119 <|
  hr
private theorem b6r4b_07_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      3211 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      1451 256 (b6r4b_07_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_179 <|
  hr
private theorem b6r4b_07_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      3211 256 b6r4b_07_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_07_od3_215 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_07_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_07_pPos b6r4b_07_pNeg b6r4b_07_pPosCol b6r4b_07_pNegCol
      10361 10368 27980 27984 20000 3
      48 1
      4 1 b6r4b_07_od3_boxes = true :=
  b6r4b_07_od3_ok_s0 <|
  b6r4b_07_od3_ok_s1 <|
  b6r4b_07_od3_ok_s2 <|
  b6r4b_07_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
