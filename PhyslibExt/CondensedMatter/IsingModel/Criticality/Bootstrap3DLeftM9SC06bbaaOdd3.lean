/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbaaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.516875]x[1.377,1.37725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9sc_06bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbaa_od3_0 :
    m9sc_06bbaa_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_1 :
    m9sc_06bbaa_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_2 :
    m9sc_06bbaa_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_3 :
    m9sc_06bbaa_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_4 :
    m9sc_06bbaa_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_5 :
    m9sc_06bbaa_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_6 :
    m9sc_06bbaa_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_7 :
    m9sc_06bbaa_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_8 :
    m9sc_06bbaa_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_9 :
    m9sc_06bbaa_odBoxOk 3
      ⟨273, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_10 :
    m9sc_06bbaa_odBoxOk 3
      ⟨275, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_11 :
    m9sc_06bbaa_odBoxOk 3
      ⟨277, 278, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_12 :
    m9sc_06bbaa_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_13 :
    m9sc_06bbaa_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_14 :
    m9sc_06bbaa_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_15 :
    m9sc_06bbaa_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_16 :
    m9sc_06bbaa_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_17 :
    m9sc_06bbaa_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_18 :
    m9sc_06bbaa_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_19 :
    m9sc_06bbaa_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_20 :
    m9sc_06bbaa_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_21 :
    m9sc_06bbaa_odBoxOk 3
      ⟨287, 288, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_22 :
    m9sc_06bbaa_odBoxOk 3
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_23 :
    m9sc_06bbaa_odBoxOk 3
      ⟨577, 578, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_24 :
    m9sc_06bbaa_odBoxOk 3
      ⟨578, 579, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_25 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1158, 1159, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_26 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1159, 1160, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_27 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1160, 1161, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_28 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1161, 1162, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_29 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1162, 1163, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_30 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1163, 1164, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_31 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1164, 1165, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_32 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1165, 1166, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_33 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1166, 1167, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_34 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1167, 1168, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_35 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1168, 1169, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_36 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1169, 1170, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_37 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1170, 1171, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_38 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_39 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_40 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_41 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_42 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_43 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_44 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_45 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_46 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_47 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_48 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_49 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_50 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_51 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_52 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_53 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1186, 1187, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_54 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1187, 1188, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_55 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_56 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1189, 1191, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_57 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1191, 1193, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_58 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1193, 1195, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_59 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_60 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_61 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_62 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_63 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_64 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_65 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_66 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_67 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_68 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_69 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_70 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1217, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_71 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_72 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_73 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_74 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1225, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_75 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1227, 1231, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_76 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1231, 1235, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_77 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_78 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1239, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_79 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1243, 1247, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_80 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1247, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_81 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_82 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_83 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_84 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1263, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_85 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1267, 1271, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_86 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1271, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_87 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1275, 1279, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_88 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1279, 1283, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_89 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1283, 1287, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_90 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1287, 1291, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_91 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1291, 1295, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_92 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1295, 1299, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_93 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1299, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_94 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1303, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_95 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1307, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_96 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1311, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_97 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1315, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_98 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1319, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_99 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1323, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_100 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1327, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_101 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1331, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_102 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1335, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_103 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1339, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_104 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1343, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_105 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1347, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_106 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1351, 1355, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_107 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1355, 1359, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_108 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1359, 1367, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_109 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1367, 1375, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_110 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1375, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_111 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1383, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_112 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1391, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_113 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1399, 1407, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_114 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1407, 1415, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_115 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1415, 1423, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_116 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1423, 1431, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_117 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1431, 1439, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_118 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1439, 1447, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_119 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1447, 1455, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_120 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1455, 1463, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_121 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1463, 1471, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_122 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1471, 1487, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_123 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1487, 1503, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_124 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1503, 1519, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_125 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1519, 1535, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_126 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1535, 1551, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_127 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1551, 1567, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_128 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1567, 1583, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_129 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1583, 1599, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_130 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1599, 1615, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_131 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1615, 1631, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_132 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1631, 1647, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_133 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1647, 1663, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_134 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1663, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_135 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1695, 1727, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_136 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1727, 1759, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_137 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1759, 1791, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_138 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1791, 1823, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_139 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1823, 1855, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_140 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1855, 1887, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_141 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1887, 1919, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_142 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1919, 1951, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_143 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1951, 1983, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_144 :
    m9sc_06bbaa_odBoxOk 3
      ⟨1983, 2015, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_145 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2015, 2047, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_146 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2047, 2079, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_147 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2079, 2111, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_148 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2111, 2143, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_149 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2143, 2175, 256, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_150 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2175, 2207, 256, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_151 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2207, 2239, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_152 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2239, 2271, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_153 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2271, 2335, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_154 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2335, 2399, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_155 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2399, 2463, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_156 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2463, 2527, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_157 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2527, 2591, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_158 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2591, 2655, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_159 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2655, 2719, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_160 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2719, 2783, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_161 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2783, 2847, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_162 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2847, 2911, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_163 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2911, 2975, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_164 :
    m9sc_06bbaa_odBoxOk 3
      ⟨2975, 3039, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_165 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3039, 3103, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_166 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3103, 3167, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_167 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3167, 3231, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_168 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3231, 3295, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_169 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3295, 3359, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_170 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3359, 3423, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_171 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3423, 3487, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_172 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3487, 3551, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_173 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3551, 3615, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_174 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3615, 3679, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_175 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3679, 3743, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_176 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3743, 3807, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_177 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3807, 3871, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_178 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3871, 3935, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_179 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3935, 3999, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_180 :
    m9sc_06bbaa_odBoxOk 3
      ⟨3999, 4063, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_181 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4063, 4191, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_182 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4191, 4319, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_183 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4319, 4447, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_184 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4447, 4575, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_185 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4575, 4703, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_186 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4703, 4831, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_187 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4831, 4959, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_188 :
    m9sc_06bbaa_odBoxOk 3
      ⟨4959, 5087, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_189 :
    m9sc_06bbaa_odBoxOk 3
      ⟨5087, 5215, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_190 :
    m9sc_06bbaa_odBoxOk 3
      ⟨5215, 5343, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_191 :
    m9sc_06bbaa_odBoxOk 3
      ⟨5343, 5471, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_192 :
    m9sc_06bbaa_odBoxOk 3
      ⟨5471, 5599, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_193 :
    m9sc_06bbaa_odBoxOk 3
      ⟨5599, 5727, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_194 :
    m9sc_06bbaa_odBoxOk 3
      ⟨5727, 5855, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_195 :
    m9sc_06bbaa_odBoxOk 3
      ⟨5855, 6111, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_196 :
    m9sc_06bbaa_odBoxOk 3
      ⟨6111, 6367, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_197 :
    m9sc_06bbaa_odBoxOk 3
      ⟨6367, 6623, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_198 :
    m9sc_06bbaa_odBoxOk 3
      ⟨6623, 6879, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_199 :
    m9sc_06bbaa_odBoxOk 3
      ⟨6879, 7135, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_200 :
    m9sc_06bbaa_odBoxOk 3
      ⟨7135, 7391, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_201 :
    m9sc_06bbaa_odBoxOk 3
      ⟨7391, 7647, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_202 :
    m9sc_06bbaa_odBoxOk 3
      ⟨7647, 7903, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_203 :
    m9sc_06bbaa_odBoxOk 3
      ⟨7903, 8159, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_204 :
    m9sc_06bbaa_odBoxOk 3
      ⟨8159, 8415, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_205 :
    m9sc_06bbaa_odBoxOk 3
      ⟨8415, 8671, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_206 :
    m9sc_06bbaa_odBoxOk 3
      ⟨8671, 8927, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_207 :
    m9sc_06bbaa_odBoxOk 3
      ⟨8927, 9439, 256, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_208 :
    m9sc_06bbaa_odBoxOk 3
      ⟨9439, 9951, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_209 :
    m9sc_06bbaa_odBoxOk 3
      ⟨9951, 10463, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_210 :
    m9sc_06bbaa_odBoxOk 3
      ⟨10463, 10975, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_211 :
    m9sc_06bbaa_odBoxOk 3
      ⟨10975, 11487, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_212 :
    m9sc_06bbaa_odBoxOk 3
      ⟨22974, 23775, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_213 :
    m9sc_06bbaa_odBoxOk 3
      ⟨23775, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      1197 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      4 1 (m9sc_06bbaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_59 <|
  hr
private theorem m9sc_06bbaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      1455 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      1197 256 (m9sc_06bbaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_119 <|
  hr
private theorem m9sc_06bbaa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      3999 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      1455 256 (m9sc_06bbaa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_179 <|
  hr
private theorem m9sc_06bbaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      3999 256 m9sc_06bbaa_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od3_213 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 3
      48 1
      4 1 m9sc_06bbaa_od3_boxes = true :=
  m9sc_06bbaa_od3_ok_s0 <|
  m9sc_06bbaa_od3_ok_s1 <|
  m9sc_06bbaa_od3_ok_s2 <|
  m9sc_06bbaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
