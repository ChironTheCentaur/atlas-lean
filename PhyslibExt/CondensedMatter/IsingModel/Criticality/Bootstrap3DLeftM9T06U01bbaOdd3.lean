/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06u_01bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bba_od3_0 :
    m9t06u_01bba_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_1 :
    m9t06u_01bba_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_2 :
    m9t06u_01bba_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_3 :
    m9t06u_01bba_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_4 :
    m9t06u_01bba_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_5 :
    m9t06u_01bba_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_6 :
    m9t06u_01bba_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_7 :
    m9t06u_01bba_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_8 :
    m9t06u_01bba_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_9 :
    m9t06u_01bba_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_10 :
    m9t06u_01bba_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_11 :
    m9t06u_01bba_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_12 :
    m9t06u_01bba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_13 :
    m9t06u_01bba_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_14 :
    m9t06u_01bba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_15 :
    m9t06u_01bba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_16 :
    m9t06u_01bba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_17 :
    m9t06u_01bba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_18 :
    m9t06u_01bba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_19 :
    m9t06u_01bba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_20 :
    m9t06u_01bba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_21 :
    m9t06u_01bba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_22 :
    m9t06u_01bba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_23 :
    m9t06u_01bba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_24 :
    m9t06u_01bba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_25 :
    m9t06u_01bba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_26 :
    m9t06u_01bba_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_27 :
    m9t06u_01bba_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_28 :
    m9t06u_01bba_odBoxOk 3
      ⟨585, 586, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_29 :
    m9t06u_01bba_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_30 :
    m9t06u_01bba_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_31 :
    m9t06u_01bba_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_32 :
    m9t06u_01bba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_33 :
    m9t06u_01bba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_34 :
    m9t06u_01bba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_35 :
    m9t06u_01bba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_36 :
    m9t06u_01bba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_37 :
    m9t06u_01bba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_38 :
    m9t06u_01bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_39 :
    m9t06u_01bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_40 :
    m9t06u_01bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_41 :
    m9t06u_01bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_42 :
    m9t06u_01bba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_43 :
    m9t06u_01bba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_44 :
    m9t06u_01bba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_45 :
    m9t06u_01bba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_46 :
    m9t06u_01bba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_47 :
    m9t06u_01bba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_48 :
    m9t06u_01bba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_49 :
    m9t06u_01bba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_50 :
    m9t06u_01bba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_51 :
    m9t06u_01bba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_52 :
    m9t06u_01bba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_53 :
    m9t06u_01bba_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_54 :
    m9t06u_01bba_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_55 :
    m9t06u_01bba_odBoxOk 3
      ⟨1199, 1200, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_56 :
    m9t06u_01bba_odBoxOk 3
      ⟨1200, 1201, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_57 :
    m9t06u_01bba_odBoxOk 3
      ⟨1201, 1202, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_58 :
    m9t06u_01bba_odBoxOk 3
      ⟨1202, 1203, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_59 :
    m9t06u_01bba_odBoxOk 3
      ⟨1203, 1205, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_60 :
    m9t06u_01bba_odBoxOk 3
      ⟨1205, 1207, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_61 :
    m9t06u_01bba_odBoxOk 3
      ⟨1207, 1209, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_62 :
    m9t06u_01bba_odBoxOk 3
      ⟨1209, 1211, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_63 :
    m9t06u_01bba_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_64 :
    m9t06u_01bba_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_65 :
    m9t06u_01bba_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_66 :
    m9t06u_01bba_odBoxOk 3
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_67 :
    m9t06u_01bba_odBoxOk 3
      ⟨1219, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_68 :
    m9t06u_01bba_odBoxOk 3
      ⟨1221, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_69 :
    m9t06u_01bba_odBoxOk 3
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_70 :
    m9t06u_01bba_odBoxOk 3
      ⟨1225, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_71 :
    m9t06u_01bba_odBoxOk 3
      ⟨1227, 1231, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_72 :
    m9t06u_01bba_odBoxOk 3
      ⟨1231, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_73 :
    m9t06u_01bba_odBoxOk 3
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_74 :
    m9t06u_01bba_odBoxOk 3
      ⟨1239, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_75 :
    m9t06u_01bba_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_76 :
    m9t06u_01bba_odBoxOk 3
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_77 :
    m9t06u_01bba_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_78 :
    m9t06u_01bba_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_79 :
    m9t06u_01bba_odBoxOk 3
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_80 :
    m9t06u_01bba_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_81 :
    m9t06u_01bba_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_82 :
    m9t06u_01bba_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_83 :
    m9t06u_01bba_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_84 :
    m9t06u_01bba_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_85 :
    m9t06u_01bba_odBoxOk 3
      ⟨1283, 1287, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_86 :
    m9t06u_01bba_odBoxOk 3
      ⟨1287, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_87 :
    m9t06u_01bba_odBoxOk 3
      ⟨1291, 1299, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_88 :
    m9t06u_01bba_odBoxOk 3
      ⟨1299, 1307, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_89 :
    m9t06u_01bba_odBoxOk 3
      ⟨1307, 1315, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_90 :
    m9t06u_01bba_odBoxOk 3
      ⟨1315, 1323, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_91 :
    m9t06u_01bba_odBoxOk 3
      ⟨1323, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_92 :
    m9t06u_01bba_odBoxOk 3
      ⟨1331, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_93 :
    m9t06u_01bba_odBoxOk 3
      ⟨1339, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_94 :
    m9t06u_01bba_odBoxOk 3
      ⟨1347, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_95 :
    m9t06u_01bba_odBoxOk 3
      ⟨1355, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_96 :
    m9t06u_01bba_odBoxOk 3
      ⟨1363, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_97 :
    m9t06u_01bba_odBoxOk 3
      ⟨1371, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_98 :
    m9t06u_01bba_odBoxOk 3
      ⟨1379, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_99 :
    m9t06u_01bba_odBoxOk 3
      ⟨1387, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_100 :
    m9t06u_01bba_odBoxOk 3
      ⟨1395, 1403, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_101 :
    m9t06u_01bba_odBoxOk 3
      ⟨1403, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_102 :
    m9t06u_01bba_odBoxOk 3
      ⟨1411, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_103 :
    m9t06u_01bba_odBoxOk 3
      ⟨1419, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_104 :
    m9t06u_01bba_odBoxOk 3
      ⟨1427, 1435, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_105 :
    m9t06u_01bba_odBoxOk 3
      ⟨1435, 1443, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_106 :
    m9t06u_01bba_odBoxOk 3
      ⟨1443, 1451, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_107 :
    m9t06u_01bba_odBoxOk 3
      ⟨1451, 1459, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_108 :
    m9t06u_01bba_odBoxOk 3
      ⟨1459, 1467, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_109 :
    m9t06u_01bba_odBoxOk 3
      ⟨1467, 1475, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_110 :
    m9t06u_01bba_odBoxOk 3
      ⟨1475, 1483, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_111 :
    m9t06u_01bba_odBoxOk 3
      ⟨1483, 1491, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_112 :
    m9t06u_01bba_odBoxOk 3
      ⟨1491, 1499, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_113 :
    m9t06u_01bba_odBoxOk 3
      ⟨1499, 1507, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_114 :
    m9t06u_01bba_odBoxOk 3
      ⟨1507, 1515, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_115 :
    m9t06u_01bba_odBoxOk 3
      ⟨1515, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_116 :
    m9t06u_01bba_odBoxOk 3
      ⟨1523, 1531, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_117 :
    m9t06u_01bba_odBoxOk 3
      ⟨1531, 1539, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_118 :
    m9t06u_01bba_odBoxOk 3
      ⟨1539, 1547, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_119 :
    m9t06u_01bba_odBoxOk 3
      ⟨1547, 1555, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_120 :
    m9t06u_01bba_odBoxOk 3
      ⟨1555, 1563, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_121 :
    m9t06u_01bba_odBoxOk 3
      ⟨1563, 1571, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_122 :
    m9t06u_01bba_odBoxOk 3
      ⟨1571, 1579, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_123 :
    m9t06u_01bba_odBoxOk 3
      ⟨1579, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_124 :
    m9t06u_01bba_odBoxOk 3
      ⟨1587, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_125 :
    m9t06u_01bba_odBoxOk 3
      ⟨1595, 1603, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_126 :
    m9t06u_01bba_odBoxOk 3
      ⟨1603, 1611, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_127 :
    m9t06u_01bba_odBoxOk 3
      ⟨1611, 1619, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_128 :
    m9t06u_01bba_odBoxOk 3
      ⟨1619, 1627, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_129 :
    m9t06u_01bba_odBoxOk 3
      ⟨1627, 1635, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_130 :
    m9t06u_01bba_odBoxOk 3
      ⟨1635, 1643, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_131 :
    m9t06u_01bba_odBoxOk 3
      ⟨1643, 1651, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_132 :
    m9t06u_01bba_odBoxOk 3
      ⟨1651, 1659, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_133 :
    m9t06u_01bba_odBoxOk 3
      ⟨1659, 1667, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_134 :
    m9t06u_01bba_odBoxOk 3
      ⟨1667, 1675, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_135 :
    m9t06u_01bba_odBoxOk 3
      ⟨1675, 1683, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_136 :
    m9t06u_01bba_odBoxOk 3
      ⟨1683, 1691, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_137 :
    m9t06u_01bba_odBoxOk 3
      ⟨1691, 1699, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_138 :
    m9t06u_01bba_odBoxOk 3
      ⟨1699, 1707, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_139 :
    m9t06u_01bba_odBoxOk 3
      ⟨1707, 1715, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_140 :
    m9t06u_01bba_odBoxOk 3
      ⟨1715, 1723, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_141 :
    m9t06u_01bba_odBoxOk 3
      ⟨1723, 1731, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_142 :
    m9t06u_01bba_odBoxOk 3
      ⟨1731, 1739, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_143 :
    m9t06u_01bba_odBoxOk 3
      ⟨1739, 1747, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_144 :
    m9t06u_01bba_odBoxOk 3
      ⟨1747, 1755, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_145 :
    m9t06u_01bba_odBoxOk 3
      ⟨1755, 1763, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_146 :
    m9t06u_01bba_odBoxOk 3
      ⟨1763, 1771, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_147 :
    m9t06u_01bba_odBoxOk 3
      ⟨1771, 1779, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_148 :
    m9t06u_01bba_odBoxOk 3
      ⟨1779, 1787, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_149 :
    m9t06u_01bba_odBoxOk 3
      ⟨1787, 1795, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_150 :
    m9t06u_01bba_odBoxOk 3
      ⟨1795, 1803, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_151 :
    m9t06u_01bba_odBoxOk 3
      ⟨1803, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_152 :
    m9t06u_01bba_odBoxOk 3
      ⟨1811, 1819, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_153 :
    m9t06u_01bba_odBoxOk 3
      ⟨1819, 1827, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_154 :
    m9t06u_01bba_odBoxOk 3
      ⟨1827, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_155 :
    m9t06u_01bba_odBoxOk 3
      ⟨1835, 1843, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_156 :
    m9t06u_01bba_odBoxOk 3
      ⟨1843, 1851, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_157 :
    m9t06u_01bba_odBoxOk 3
      ⟨1851, 1859, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_158 :
    m9t06u_01bba_odBoxOk 3
      ⟨1859, 1867, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_159 :
    m9t06u_01bba_odBoxOk 3
      ⟨1867, 1875, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_160 :
    m9t06u_01bba_odBoxOk 3
      ⟨1875, 1883, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_161 :
    m9t06u_01bba_odBoxOk 3
      ⟨1883, 1891, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_162 :
    m9t06u_01bba_odBoxOk 3
      ⟨1891, 1899, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_163 :
    m9t06u_01bba_odBoxOk 3
      ⟨1899, 1907, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_164 :
    m9t06u_01bba_odBoxOk 3
      ⟨1907, 1915, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_165 :
    m9t06u_01bba_odBoxOk 3
      ⟨1915, 1923, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_166 :
    m9t06u_01bba_odBoxOk 3
      ⟨1923, 1931, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_167 :
    m9t06u_01bba_odBoxOk 3
      ⟨1931, 1939, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_168 :
    m9t06u_01bba_odBoxOk 3
      ⟨1939, 1947, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_169 :
    m9t06u_01bba_odBoxOk 3
      ⟨1947, 1955, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_170 :
    m9t06u_01bba_odBoxOk 3
      ⟨1955, 1963, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_171 :
    m9t06u_01bba_odBoxOk 3
      ⟨1963, 1971, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_172 :
    m9t06u_01bba_odBoxOk 3
      ⟨1971, 1979, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_173 :
    m9t06u_01bba_odBoxOk 3
      ⟨1979, 1987, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_174 :
    m9t06u_01bba_odBoxOk 3
      ⟨1987, 1995, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_175 :
    m9t06u_01bba_odBoxOk 3
      ⟨1995, 2003, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_176 :
    m9t06u_01bba_odBoxOk 3
      ⟨2003, 2011, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_177 :
    m9t06u_01bba_odBoxOk 3
      ⟨2011, 2019, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_178 :
    m9t06u_01bba_odBoxOk 3
      ⟨2019, 2027, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_179 :
    m9t06u_01bba_odBoxOk 3
      ⟨2027, 2035, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_180 :
    m9t06u_01bba_odBoxOk 3
      ⟨2035, 2043, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_181 :
    m9t06u_01bba_odBoxOk 3
      ⟨2043, 2051, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_182 :
    m9t06u_01bba_odBoxOk 3
      ⟨2051, 2059, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_183 :
    m9t06u_01bba_odBoxOk 3
      ⟨2059, 2067, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_184 :
    m9t06u_01bba_odBoxOk 3
      ⟨2067, 2075, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_185 :
    m9t06u_01bba_odBoxOk 3
      ⟨2075, 2083, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_186 :
    m9t06u_01bba_odBoxOk 3
      ⟨2083, 2091, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_187 :
    m9t06u_01bba_odBoxOk 3
      ⟨2091, 2099, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_188 :
    m9t06u_01bba_odBoxOk 3
      ⟨2099, 2107, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_189 :
    m9t06u_01bba_odBoxOk 3
      ⟨2107, 2115, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_190 :
    m9t06u_01bba_odBoxOk 3
      ⟨2115, 2123, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_191 :
    m9t06u_01bba_odBoxOk 3
      ⟨2123, 2131, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_192 :
    m9t06u_01bba_odBoxOk 3
      ⟨2131, 2139, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_193 :
    m9t06u_01bba_odBoxOk 3
      ⟨2139, 2147, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_194 :
    m9t06u_01bba_odBoxOk 3
      ⟨2147, 2155, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_195 :
    m9t06u_01bba_odBoxOk 3
      ⟨2155, 2163, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_196 :
    m9t06u_01bba_odBoxOk 3
      ⟨2163, 2171, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_197 :
    m9t06u_01bba_odBoxOk 3
      ⟨2171, 2179, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_198 :
    m9t06u_01bba_odBoxOk 3
      ⟨2179, 2187, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_199 :
    m9t06u_01bba_odBoxOk 3
      ⟨2187, 2195, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_200 :
    m9t06u_01bba_odBoxOk 3
      ⟨2195, 2203, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_201 :
    m9t06u_01bba_odBoxOk 3
      ⟨2203, 2211, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_202 :
    m9t06u_01bba_odBoxOk 3
      ⟨2211, 2219, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_203 :
    m9t06u_01bba_odBoxOk 3
      ⟨2219, 2227, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_204 :
    m9t06u_01bba_odBoxOk 3
      ⟨2227, 2235, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_205 :
    m9t06u_01bba_odBoxOk 3
      ⟨2235, 2243, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_206 :
    m9t06u_01bba_odBoxOk 3
      ⟨2243, 2251, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_207 :
    m9t06u_01bba_odBoxOk 3
      ⟨2251, 2259, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_208 :
    m9t06u_01bba_odBoxOk 3
      ⟨2259, 2267, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_209 :
    m9t06u_01bba_odBoxOk 3
      ⟨2267, 2275, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_210 :
    m9t06u_01bba_odBoxOk 3
      ⟨2275, 2283, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_211 :
    m9t06u_01bba_odBoxOk 3
      ⟨2283, 2291, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_212 :
    m9t06u_01bba_odBoxOk 3
      ⟨2291, 2299, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_213 :
    m9t06u_01bba_odBoxOk 3
      ⟨2299, 2307, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_214 :
    m9t06u_01bba_odBoxOk 3
      ⟨2307, 2315, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_215 :
    m9t06u_01bba_odBoxOk 3
      ⟨2315, 2323, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_216 :
    m9t06u_01bba_odBoxOk 3
      ⟨2323, 2331, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_217 :
    m9t06u_01bba_odBoxOk 3
      ⟨2331, 2339, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_218 :
    m9t06u_01bba_odBoxOk 3
      ⟨2339, 2355, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_219 :
    m9t06u_01bba_odBoxOk 3
      ⟨2355, 2371, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_220 :
    m9t06u_01bba_odBoxOk 3
      ⟨2371, 2387, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_221 :
    m9t06u_01bba_odBoxOk 3
      ⟨2387, 2403, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_222 :
    m9t06u_01bba_odBoxOk 3
      ⟨2403, 2419, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_223 :
    m9t06u_01bba_odBoxOk 3
      ⟨2419, 2435, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_224 :
    m9t06u_01bba_odBoxOk 3
      ⟨2435, 2451, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_225 :
    m9t06u_01bba_odBoxOk 3
      ⟨2451, 2467, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_226 :
    m9t06u_01bba_odBoxOk 3
      ⟨2467, 2483, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_227 :
    m9t06u_01bba_odBoxOk 3
      ⟨2483, 2499, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_228 :
    m9t06u_01bba_odBoxOk 3
      ⟨2499, 2515, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_229 :
    m9t06u_01bba_odBoxOk 3
      ⟨2515, 2531, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_230 :
    m9t06u_01bba_odBoxOk 3
      ⟨2531, 2547, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_231 :
    m9t06u_01bba_odBoxOk 3
      ⟨2547, 2563, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_232 :
    m9t06u_01bba_odBoxOk 3
      ⟨2563, 2579, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_233 :
    m9t06u_01bba_odBoxOk 3
      ⟨2579, 2595, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_234 :
    m9t06u_01bba_odBoxOk 3
      ⟨2595, 2611, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_235 :
    m9t06u_01bba_odBoxOk 3
      ⟨2611, 2627, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_236 :
    m9t06u_01bba_odBoxOk 3
      ⟨2627, 2643, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_237 :
    m9t06u_01bba_odBoxOk 3
      ⟨2643, 2675, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_238 :
    m9t06u_01bba_odBoxOk 3
      ⟨2675, 2707, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_239 :
    m9t06u_01bba_odBoxOk 3
      ⟨2707, 2739, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_240 :
    m9t06u_01bba_odBoxOk 3
      ⟨2739, 2771, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_241 :
    m9t06u_01bba_odBoxOk 3
      ⟨2771, 2803, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_242 :
    m9t06u_01bba_odBoxOk 3
      ⟨2803, 2835, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_243 :
    m9t06u_01bba_odBoxOk 3
      ⟨2835, 2867, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_244 :
    m9t06u_01bba_odBoxOk 3
      ⟨2867, 2899, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_245 :
    m9t06u_01bba_odBoxOk 3
      ⟨2899, 2931, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_246 :
    m9t06u_01bba_odBoxOk 3
      ⟨2931, 2963, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_247 :
    m9t06u_01bba_odBoxOk 3
      ⟨2963, 2995, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_248 :
    m9t06u_01bba_odBoxOk 3
      ⟨2995, 3027, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_249 :
    m9t06u_01bba_odBoxOk 3
      ⟨3027, 3059, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_250 :
    m9t06u_01bba_odBoxOk 3
      ⟨3059, 3091, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_251 :
    m9t06u_01bba_odBoxOk 3
      ⟨3091, 3123, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_252 :
    m9t06u_01bba_odBoxOk 3
      ⟨3123, 3155, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_253 :
    m9t06u_01bba_odBoxOk 3
      ⟨3155, 3219, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_254 :
    m9t06u_01bba_odBoxOk 3
      ⟨3219, 3283, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_255 :
    m9t06u_01bba_odBoxOk 3
      ⟨3283, 3347, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_256 :
    m9t06u_01bba_odBoxOk 3
      ⟨3347, 3411, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_257 :
    m9t06u_01bba_odBoxOk 3
      ⟨3411, 3475, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_258 :
    m9t06u_01bba_odBoxOk 3
      ⟨3475, 3539, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_259 :
    m9t06u_01bba_odBoxOk 3
      ⟨3539, 3603, 256, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_260 :
    m9t06u_01bba_odBoxOk 3
      ⟨3603, 3667, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_261 :
    m9t06u_01bba_odBoxOk 3
      ⟨3667, 3731, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_262 :
    m9t06u_01bba_odBoxOk 3
      ⟨3731, 3795, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_263 :
    m9t06u_01bba_odBoxOk 3
      ⟨3795, 3859, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_264 :
    m9t06u_01bba_odBoxOk 3
      ⟨3859, 3923, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_265 :
    m9t06u_01bba_odBoxOk 3
      ⟨3923, 3987, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_266 :
    m9t06u_01bba_odBoxOk 3
      ⟨3987, 4051, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_267 :
    m9t06u_01bba_odBoxOk 3
      ⟨4051, 4179, 256, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_268 :
    m9t06u_01bba_odBoxOk 3
      ⟨4179, 4307, 256, 32, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_269 :
    m9t06u_01bba_odBoxOk 3
      ⟨4307, 4435, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_270 :
    m9t06u_01bba_odBoxOk 3
      ⟨4435, 4563, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_271 :
    m9t06u_01bba_odBoxOk 3
      ⟨4563, 4691, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_272 :
    m9t06u_01bba_odBoxOk 3
      ⟨4691, 4819, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_273 :
    m9t06u_01bba_odBoxOk 3
      ⟨4819, 4947, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_274 :
    m9t06u_01bba_odBoxOk 3
      ⟨4947, 5075, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_275 :
    m9t06u_01bba_odBoxOk 3
      ⟨5075, 5203, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_276 :
    m9t06u_01bba_odBoxOk 3
      ⟨5203, 5331, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_277 :
    m9t06u_01bba_odBoxOk 3
      ⟨5331, 5459, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_278 :
    m9t06u_01bba_odBoxOk 3
      ⟨5459, 5587, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_279 :
    m9t06u_01bba_odBoxOk 3
      ⟨5587, 5715, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_280 :
    m9t06u_01bba_odBoxOk 3
      ⟨5715, 5843, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_281 :
    m9t06u_01bba_odBoxOk 3
      ⟨5843, 6099, 256, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_282 :
    m9t06u_01bba_odBoxOk 3
      ⟨6099, 6355, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_283 :
    m9t06u_01bba_odBoxOk 3
      ⟨6355, 6611, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_284 :
    m9t06u_01bba_odBoxOk 3
      ⟨6611, 6867, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_285 :
    m9t06u_01bba_odBoxOk 3
      ⟨6867, 7123, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_286 :
    m9t06u_01bba_odBoxOk 3
      ⟨7123, 7379, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_287 :
    m9t06u_01bba_odBoxOk 3
      ⟨7379, 7635, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_288 :
    m9t06u_01bba_odBoxOk 3
      ⟨7635, 7891, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_289 :
    m9t06u_01bba_odBoxOk 3
      ⟨7891, 8147, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_290 :
    m9t06u_01bba_odBoxOk 3
      ⟨8147, 8403, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_291 :
    m9t06u_01bba_odBoxOk 3
      ⟨8403, 8659, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_292 :
    m9t06u_01bba_odBoxOk 3
      ⟨8659, 8915, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_293 :
    m9t06u_01bba_odBoxOk 3
      ⟨8915, 9171, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_294 :
    m9t06u_01bba_odBoxOk 3
      ⟨9171, 9683, 256, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_295 :
    m9t06u_01bba_odBoxOk 3
      ⟨9683, 10195, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_296 :
    m9t06u_01bba_odBoxOk 3
      ⟨10195, 10707, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_297 :
    m9t06u_01bba_odBoxOk 3
      ⟨10707, 11219, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_298 :
    m9t06u_01bba_odBoxOk 3
      ⟨11219, 11731, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_299 :
    m9t06u_01bba_odBoxOk 3
      ⟨11731, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      1205 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      4 1 (m9t06u_01bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_59 <|
  hr
private theorem m9t06u_01bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      1555 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      1205 256 (m9t06u_01bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_119 <|
  hr
private theorem m9t06u_01bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      2035 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      1555 256 (m9t06u_01bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_179 <|
  hr
private theorem m9t06u_01bba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      2739 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      2035 256 (m9t06u_01bba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_239 <|
  hr
private theorem m9t06u_01bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      2739 256 m9t06u_01bba_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od3_299 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 3
      48 1
      4 1 m9t06u_01bba_od3_boxes = true :=
  m9t06u_01bba_od3_ok_s0 <|
  m9t06u_01bba_od3_ok_s1 <|
  m9t06u_01bba_od3_ok_s2 <|
  m9t06u_01bba_od3_ok_s3 <|
  m9t06u_01bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
