/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204aCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.5165]x[1.386,1.3865]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t02_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04a_od3_0 :
    m9t02_04a_odBoxOk 3
      ⟨256, 257, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_1 :
    m9t02_04a_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_2 :
    m9t02_04a_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_3 :
    m9t02_04a_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_4 :
    m9t02_04a_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_5 :
    m9t02_04a_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_6 :
    m9t02_04a_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_7 :
    m9t02_04a_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_8 :
    m9t02_04a_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_9 :
    m9t02_04a_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_10 :
    m9t02_04a_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_11 :
    m9t02_04a_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_12 :
    m9t02_04a_odBoxOk 3
      ⟨279, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_13 :
    m9t02_04a_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_14 :
    m9t02_04a_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_15 :
    m9t02_04a_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_16 :
    m9t02_04a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_17 :
    m9t02_04a_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_18 :
    m9t02_04a_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_19 :
    m9t02_04a_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_20 :
    m9t02_04a_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_21 :
    m9t02_04a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_22 :
    m9t02_04a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_23 :
    m9t02_04a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_24 :
    m9t02_04a_odBoxOk 3
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_25 :
    m9t02_04a_odBoxOk 3
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_26 :
    m9t02_04a_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_27 :
    m9t02_04a_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_28 :
    m9t02_04a_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_29 :
    m9t02_04a_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_30 :
    m9t02_04a_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_31 :
    m9t02_04a_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_32 :
    m9t02_04a_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_33 :
    m9t02_04a_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_34 :
    m9t02_04a_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_35 :
    m9t02_04a_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_36 :
    m9t02_04a_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_37 :
    m9t02_04a_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_38 :
    m9t02_04a_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_39 :
    m9t02_04a_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_40 :
    m9t02_04a_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_41 :
    m9t02_04a_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_42 :
    m9t02_04a_odBoxOk 3
      ⟨1183, 1185, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_43 :
    m9t02_04a_odBoxOk 3
      ⟨1185, 1187, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_44 :
    m9t02_04a_odBoxOk 3
      ⟨1187, 1189, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_45 :
    m9t02_04a_odBoxOk 3
      ⟨1189, 1191, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_46 :
    m9t02_04a_odBoxOk 3
      ⟨1191, 1193, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_47 :
    m9t02_04a_odBoxOk 3
      ⟨1193, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_48 :
    m9t02_04a_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_49 :
    m9t02_04a_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_50 :
    m9t02_04a_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_51 :
    m9t02_04a_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_52 :
    m9t02_04a_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_53 :
    m9t02_04a_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_54 :
    m9t02_04a_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_55 :
    m9t02_04a_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_56 :
    m9t02_04a_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_57 :
    m9t02_04a_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_58 :
    m9t02_04a_odBoxOk 3
      ⟨1215, 1219, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_59 :
    m9t02_04a_odBoxOk 3
      ⟨1219, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_60 :
    m9t02_04a_odBoxOk 3
      ⟨1223, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_61 :
    m9t02_04a_odBoxOk 3
      ⟨1227, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_62 :
    m9t02_04a_odBoxOk 3
      ⟨1231, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_63 :
    m9t02_04a_odBoxOk 3
      ⟨1235, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_64 :
    m9t02_04a_odBoxOk 3
      ⟨1239, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_65 :
    m9t02_04a_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_66 :
    m9t02_04a_odBoxOk 3
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_67 :
    m9t02_04a_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_68 :
    m9t02_04a_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_69 :
    m9t02_04a_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_70 :
    m9t02_04a_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_71 :
    m9t02_04a_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_72 :
    m9t02_04a_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_73 :
    m9t02_04a_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_74 :
    m9t02_04a_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_75 :
    m9t02_04a_odBoxOk 3
      ⟨1283, 1287, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_76 :
    m9t02_04a_odBoxOk 3
      ⟨1287, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_77 :
    m9t02_04a_odBoxOk 3
      ⟨1291, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_78 :
    m9t02_04a_odBoxOk 3
      ⟨1295, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_79 :
    m9t02_04a_odBoxOk 3
      ⟨1299, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_80 :
    m9t02_04a_odBoxOk 3
      ⟨1303, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_81 :
    m9t02_04a_odBoxOk 3
      ⟨1307, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_82 :
    m9t02_04a_odBoxOk 3
      ⟨1311, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_83 :
    m9t02_04a_odBoxOk 3
      ⟨1315, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_84 :
    m9t02_04a_odBoxOk 3
      ⟨1319, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_85 :
    m9t02_04a_odBoxOk 3
      ⟨1323, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_86 :
    m9t02_04a_odBoxOk 3
      ⟨1327, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_87 :
    m9t02_04a_odBoxOk 3
      ⟨1331, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_88 :
    m9t02_04a_odBoxOk 3
      ⟨1335, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_89 :
    m9t02_04a_odBoxOk 3
      ⟨1339, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_90 :
    m9t02_04a_odBoxOk 3
      ⟨1343, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_91 :
    m9t02_04a_odBoxOk 3
      ⟨1347, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_92 :
    m9t02_04a_odBoxOk 3
      ⟨1351, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_93 :
    m9t02_04a_odBoxOk 3
      ⟨1355, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_94 :
    m9t02_04a_odBoxOk 3
      ⟨1359, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_95 :
    m9t02_04a_odBoxOk 3
      ⟨1363, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_96 :
    m9t02_04a_odBoxOk 3
      ⟨1367, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_97 :
    m9t02_04a_odBoxOk 3
      ⟨1371, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_98 :
    m9t02_04a_odBoxOk 3
      ⟨1375, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_99 :
    m9t02_04a_odBoxOk 3
      ⟨1379, 1383, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_100 :
    m9t02_04a_odBoxOk 3
      ⟨1383, 1387, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_101 :
    m9t02_04a_odBoxOk 3
      ⟨1387, 1391, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_102 :
    m9t02_04a_odBoxOk 3
      ⟨1391, 1395, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_103 :
    m9t02_04a_odBoxOk 3
      ⟨1395, 1399, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_104 :
    m9t02_04a_odBoxOk 3
      ⟨1399, 1403, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_105 :
    m9t02_04a_odBoxOk 3
      ⟨1403, 1407, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_106 :
    m9t02_04a_odBoxOk 3
      ⟨1407, 1411, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_107 :
    m9t02_04a_odBoxOk 3
      ⟨1411, 1415, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_108 :
    m9t02_04a_odBoxOk 3
      ⟨1415, 1419, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_109 :
    m9t02_04a_odBoxOk 3
      ⟨1419, 1423, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_110 :
    m9t02_04a_odBoxOk 3
      ⟨1423, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_111 :
    m9t02_04a_odBoxOk 3
      ⟨1427, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_112 :
    m9t02_04a_odBoxOk 3
      ⟨1431, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_113 :
    m9t02_04a_odBoxOk 3
      ⟨1435, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_114 :
    m9t02_04a_odBoxOk 3
      ⟨1439, 1443, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_115 :
    m9t02_04a_odBoxOk 3
      ⟨1443, 1447, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_116 :
    m9t02_04a_odBoxOk 3
      ⟨1447, 1451, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_117 :
    m9t02_04a_odBoxOk 3
      ⟨1451, 1455, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_118 :
    m9t02_04a_odBoxOk 3
      ⟨1455, 1459, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_119 :
    m9t02_04a_odBoxOk 3
      ⟨1459, 1467, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_120 :
    m9t02_04a_odBoxOk 3
      ⟨1467, 1475, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_121 :
    m9t02_04a_odBoxOk 3
      ⟨1475, 1483, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_122 :
    m9t02_04a_odBoxOk 3
      ⟨1483, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_123 :
    m9t02_04a_odBoxOk 3
      ⟨1491, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_124 :
    m9t02_04a_odBoxOk 3
      ⟨1499, 1507, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_125 :
    m9t02_04a_odBoxOk 3
      ⟨1507, 1515, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_126 :
    m9t02_04a_odBoxOk 3
      ⟨1515, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_127 :
    m9t02_04a_odBoxOk 3
      ⟨1523, 1531, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_128 :
    m9t02_04a_odBoxOk 3
      ⟨1531, 1539, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_129 :
    m9t02_04a_odBoxOk 3
      ⟨1539, 1547, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_130 :
    m9t02_04a_odBoxOk 3
      ⟨1547, 1555, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_131 :
    m9t02_04a_odBoxOk 3
      ⟨1555, 1571, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_132 :
    m9t02_04a_odBoxOk 3
      ⟨1571, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_133 :
    m9t02_04a_odBoxOk 3
      ⟨1587, 1603, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_134 :
    m9t02_04a_odBoxOk 3
      ⟨1603, 1619, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_135 :
    m9t02_04a_odBoxOk 3
      ⟨1619, 1635, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_136 :
    m9t02_04a_odBoxOk 3
      ⟨1635, 1651, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_137 :
    m9t02_04a_odBoxOk 3
      ⟨1651, 1667, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_138 :
    m9t02_04a_odBoxOk 3
      ⟨1667, 1683, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_139 :
    m9t02_04a_odBoxOk 3
      ⟨1683, 1699, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_140 :
    m9t02_04a_odBoxOk 3
      ⟨1699, 1715, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_141 :
    m9t02_04a_odBoxOk 3
      ⟨1715, 1731, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_142 :
    m9t02_04a_odBoxOk 3
      ⟨1731, 1747, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_143 :
    m9t02_04a_odBoxOk 3
      ⟨1747, 1779, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_144 :
    m9t02_04a_odBoxOk 3
      ⟨1779, 1811, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_145 :
    m9t02_04a_odBoxOk 3
      ⟨1811, 1843, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_146 :
    m9t02_04a_odBoxOk 3
      ⟨1843, 1875, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_147 :
    m9t02_04a_odBoxOk 3
      ⟨1875, 1907, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_148 :
    m9t02_04a_odBoxOk 3
      ⟨1907, 1939, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_149 :
    m9t02_04a_odBoxOk 3
      ⟨1939, 1971, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_150 :
    m9t02_04a_odBoxOk 3
      ⟨1971, 2003, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_151 :
    m9t02_04a_odBoxOk 3
      ⟨2003, 2035, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_152 :
    m9t02_04a_odBoxOk 3
      ⟨2035, 2067, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_153 :
    m9t02_04a_odBoxOk 3
      ⟨2067, 2099, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_154 :
    m9t02_04a_odBoxOk 3
      ⟨2099, 2131, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_155 :
    m9t02_04a_odBoxOk 3
      ⟨2131, 2163, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_156 :
    m9t02_04a_odBoxOk 3
      ⟨2163, 2195, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_157 :
    m9t02_04a_odBoxOk 3
      ⟨2195, 2227, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_158 :
    m9t02_04a_odBoxOk 3
      ⟨2227, 2259, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_159 :
    m9t02_04a_odBoxOk 3
      ⟨2259, 2323, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_160 :
    m9t02_04a_odBoxOk 3
      ⟨2323, 2387, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_161 :
    m9t02_04a_odBoxOk 3
      ⟨2387, 2451, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_162 :
    m9t02_04a_odBoxOk 3
      ⟨2451, 2515, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_163 :
    m9t02_04a_odBoxOk 3
      ⟨2515, 2579, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_164 :
    m9t02_04a_odBoxOk 3
      ⟨2579, 2643, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_165 :
    m9t02_04a_odBoxOk 3
      ⟨2643, 2707, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_166 :
    m9t02_04a_odBoxOk 3
      ⟨2707, 2771, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_167 :
    m9t02_04a_odBoxOk 3
      ⟨2771, 2835, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_168 :
    m9t02_04a_odBoxOk 3
      ⟨2835, 2899, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_169 :
    m9t02_04a_odBoxOk 3
      ⟨2899, 2963, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_170 :
    m9t02_04a_odBoxOk 3
      ⟨2963, 3027, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_171 :
    m9t02_04a_odBoxOk 3
      ⟨3027, 3091, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_172 :
    m9t02_04a_odBoxOk 3
      ⟨3091, 3155, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_173 :
    m9t02_04a_odBoxOk 3
      ⟨3155, 3219, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_174 :
    m9t02_04a_odBoxOk 3
      ⟨3219, 3283, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_175 :
    m9t02_04a_odBoxOk 3
      ⟨3283, 3347, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_176 :
    m9t02_04a_odBoxOk 3
      ⟨3347, 3411, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_177 :
    m9t02_04a_odBoxOk 3
      ⟨3411, 3475, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_178 :
    m9t02_04a_odBoxOk 3
      ⟨3475, 3539, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_179 :
    m9t02_04a_odBoxOk 3
      ⟨3539, 3603, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_180 :
    m9t02_04a_odBoxOk 3
      ⟨3603, 3667, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_181 :
    m9t02_04a_odBoxOk 3
      ⟨3667, 3795, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_182 :
    m9t02_04a_odBoxOk 3
      ⟨3795, 3923, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_183 :
    m9t02_04a_odBoxOk 3
      ⟨3923, 4051, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_184 :
    m9t02_04a_odBoxOk 3
      ⟨4051, 4179, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_185 :
    m9t02_04a_odBoxOk 3
      ⟨4179, 4307, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_186 :
    m9t02_04a_odBoxOk 3
      ⟨4307, 4435, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_187 :
    m9t02_04a_odBoxOk 3
      ⟨4435, 4563, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_188 :
    m9t02_04a_odBoxOk 3
      ⟨4563, 4691, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_189 :
    m9t02_04a_odBoxOk 3
      ⟨4691, 4819, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_190 :
    m9t02_04a_odBoxOk 3
      ⟨4819, 4947, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_191 :
    m9t02_04a_odBoxOk 3
      ⟨4947, 5075, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_192 :
    m9t02_04a_odBoxOk 3
      ⟨5075, 5203, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_193 :
    m9t02_04a_odBoxOk 3
      ⟨5203, 5331, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_194 :
    m9t02_04a_odBoxOk 3
      ⟨5331, 5459, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_195 :
    m9t02_04a_odBoxOk 3
      ⟨5459, 5715, 256, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_196 :
    m9t02_04a_odBoxOk 3
      ⟨5715, 5971, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_197 :
    m9t02_04a_odBoxOk 3
      ⟨5971, 6227, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_198 :
    m9t02_04a_odBoxOk 3
      ⟨6227, 6483, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_199 :
    m9t02_04a_odBoxOk 3
      ⟨6483, 6739, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_200 :
    m9t02_04a_odBoxOk 3
      ⟨6739, 6995, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_201 :
    m9t02_04a_odBoxOk 3
      ⟨6995, 7251, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_202 :
    m9t02_04a_odBoxOk 3
      ⟨7251, 7507, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_203 :
    m9t02_04a_odBoxOk 3
      ⟨7507, 7763, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_204 :
    m9t02_04a_odBoxOk 3
      ⟨7763, 8019, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_205 :
    m9t02_04a_odBoxOk 3
      ⟨8019, 8275, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_206 :
    m9t02_04a_odBoxOk 3
      ⟨8275, 8531, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_207 :
    m9t02_04a_odBoxOk 3
      ⟨8531, 9043, 256, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_208 :
    m9t02_04a_odBoxOk 3
      ⟨9043, 9555, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_209 :
    m9t02_04a_odBoxOk 3
      ⟨9555, 10067, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_210 :
    m9t02_04a_odBoxOk 3
      ⟨10067, 10579, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_211 :
    m9t02_04a_odBoxOk 3
      ⟨10579, 11091, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_212 :
    m9t02_04a_odBoxOk 3
      ⟨11091, 11603, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_213 :
    m9t02_04a_odBoxOk 3
      ⟨11603, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      1223 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      4 1 (m9t02_04a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_59 <|
  hr
private theorem m9t02_04a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      1467 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      1223 256 (m9t02_04a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_119 <|
  hr
private theorem m9t02_04a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      3603 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      1467 256 (m9t02_04a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_179 <|
  hr
private theorem m9t02_04a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      3603 256 m9t02_04a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04a_od3_213 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04a_pPos m9t02_04a_pNeg m9t02_04a_pPosCol m9t02_04a_pNegCol
      1032 1033 2772 2773 2000 3
      48 1
      4 1 m9t02_04a_od3_boxes = true :=
  m9t02_04a_od3_ok_s0 <|
  m9t02_04a_od3_ok_s1 <|
  m9t02_04a_od3_ok_s2 <|
  m9t02_04a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
