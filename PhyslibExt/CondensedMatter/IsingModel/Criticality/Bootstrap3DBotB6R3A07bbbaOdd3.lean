/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbaCore

/-!
# Mixed Odd Chunk 3 for `[0.517613,0.517656]x[1.398875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r3a_07bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07bbba_od3_0 :
    b6r3a_07bbba_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_1 :
    b6r3a_07bbba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_2 :
    b6r3a_07bbba_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_3 :
    b6r3a_07bbba_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_4 :
    b6r3a_07bbba_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_5 :
    b6r3a_07bbba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_6 :
    b6r3a_07bbba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_7 :
    b6r3a_07bbba_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_8 :
    b6r3a_07bbba_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_9 :
    b6r3a_07bbba_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_10 :
    b6r3a_07bbba_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_11 :
    b6r3a_07bbba_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_12 :
    b6r3a_07bbba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_13 :
    b6r3a_07bbba_odBoxOk 3
      ⟨281, 283, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_14 :
    b6r3a_07bbba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_15 :
    b6r3a_07bbba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_16 :
    b6r3a_07bbba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_17 :
    b6r3a_07bbba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_18 :
    b6r3a_07bbba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_19 :
    b6r3a_07bbba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_20 :
    b6r3a_07bbba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_21 :
    b6r3a_07bbba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_22 :
    b6r3a_07bbba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_23 :
    b6r3a_07bbba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_24 :
    b6r3a_07bbba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_25 :
    b6r3a_07bbba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_26 :
    b6r3a_07bbba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_27 :
    b6r3a_07bbba_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_28 :
    b6r3a_07bbba_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_29 :
    b6r3a_07bbba_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_30 :
    b6r3a_07bbba_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_31 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_32 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_33 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_34 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_35 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_36 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_37 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_38 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_39 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_40 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_41 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_42 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_43 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_44 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_45 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_46 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_47 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_48 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_49 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_50 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_51 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_52 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_53 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_54 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1199, 1200, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_55 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1200, 1201, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_56 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1201, 1203, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_57 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1203, 1205, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_58 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1205, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_59 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1207, 1209, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_60 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_61 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_62 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_63 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_64 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_65 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1219, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_66 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_67 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_68 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1225, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_69 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1227, 1231, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_70 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1231, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_71 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_72 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1239, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_73 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_74 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_75 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_76 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_77 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_78 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_79 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_80 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_81 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_82 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_83 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1283, 1287, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_84 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1287, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_85 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1291, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_86 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1295, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_87 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1299, 1307, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_88 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1307, 1315, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_89 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1315, 1323, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_90 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1323, 1331, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_91 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1331, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_92 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1339, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_93 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1347, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_94 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1355, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_95 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1363, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_96 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1371, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_97 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1379, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_98 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1387, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_99 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1395, 1403, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_100 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1403, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_101 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1411, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_102 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1419, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_103 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1427, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_104 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1435, 1443, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_105 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1443, 1451, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_106 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1451, 1459, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_107 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1459, 1467, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_108 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1467, 1475, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_109 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1475, 1483, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_110 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1483, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_111 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1491, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_112 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1499, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_113 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1507, 1515, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_114 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1515, 1523, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_115 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1523, 1531, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_116 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1531, 1539, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_117 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1539, 1547, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_118 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1547, 1555, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_119 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1555, 1563, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_120 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1563, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_121 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1571, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_122 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1579, 1587, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_123 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1587, 1595, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_124 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1595, 1599, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_125 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1599, 1603, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_126 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1603, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_127 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1607, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_128 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1611, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_129 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1615, 1619, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_130 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1619, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_131 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1623, 1627, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_132 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1627, 1631, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_133 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1631, 1635, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_134 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1635, 1639, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_135 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1639, 1643, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_136 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1643, 1647, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_137 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1647, 1651, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_138 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1651, 1655, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_139 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1655, 1659, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_140 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1659, 1663, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_141 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1663, 1667, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_142 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1667, 1671, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_143 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1671, 1675, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_144 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1675, 1679, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_145 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1679, 1683, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_146 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1683, 1687, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_147 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1687, 1691, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_148 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1691, 1695, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_149 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1695, 1699, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_150 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1699, 1703, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_151 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1703, 1707, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_152 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1707, 1711, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_153 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1711, 1715, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_154 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1715, 1719, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_155 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1719, 1723, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_156 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1723, 1727, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_157 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1727, 1731, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_158 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1731, 1735, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_159 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1735, 1739, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_160 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1739, 1743, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_161 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1743, 1747, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_162 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1747, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_163 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1751, 1755, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_164 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1755, 1759, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_165 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1759, 1763, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_166 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1763, 1767, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_167 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1767, 1771, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_168 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1771, 1775, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_169 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1775, 1779, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_170 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1779, 1783, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_171 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1783, 1787, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_172 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1787, 1791, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_173 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1791, 1795, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_174 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1795, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_175 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1799, 1803, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_176 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1803, 1807, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_177 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1807, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_178 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1811, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_179 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1815, 1819, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_180 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1819, 1823, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_181 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1823, 1827, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_182 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1827, 1831, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_183 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1831, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_184 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1835, 1839, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_185 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1839, 1843, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_186 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1843, 1847, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_187 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1847, 1851, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_188 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1851, 1855, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_189 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1855, 1859, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_190 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1859, 1863, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_191 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1863, 1867, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_192 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1867, 1871, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_193 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1871, 1875, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_194 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1875, 1879, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_195 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1879, 1883, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_196 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1883, 1887, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_197 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1887, 1891, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_198 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1891, 1895, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_199 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1895, 1899, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_200 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1899, 1903, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_201 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1903, 1907, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_202 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1907, 1911, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_203 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1911, 1915, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_204 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1915, 1919, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_205 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1919, 1923, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_206 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1923, 1927, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_207 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1927, 1931, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_208 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1931, 1935, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_209 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1935, 1939, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_210 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1939, 1943, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_211 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1943, 1947, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_212 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1947, 1951, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_213 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1951, 1955, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_214 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1955, 1959, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_215 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1959, 1963, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_216 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1963, 1967, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_217 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1967, 1971, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_218 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1971, 1975, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_219 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1975, 1979, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_220 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1979, 1983, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_221 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1983, 1987, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_222 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1987, 1991, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_223 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1991, 1995, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_224 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1995, 1999, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_225 :
    b6r3a_07bbba_odBoxOk 3
      ⟨1999, 2003, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_226 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2003, 2007, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_227 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2007, 2011, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_228 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2011, 2015, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_229 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2015, 2019, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_230 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2019, 2023, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_231 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2023, 2027, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_232 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2027, 2031, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_233 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2031, 2035, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_234 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2035, 2039, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_235 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2039, 2043, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_236 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2043, 2047, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_237 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2047, 2051, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_238 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2051, 2055, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_239 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2055, 2059, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_240 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2059, 2063, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_241 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2063, 2067, 256, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_242 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2067, 2069, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_243 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2069, 2071, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_244 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2071, 2073, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_245 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2073, 2075, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_246 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2075, 2077, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_247 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2077, 2079, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_248 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2079, 2081, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_249 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2081, 2083, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_250 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2083, 2085, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_251 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2085, 2087, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_252 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2087, 2089, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_253 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2089, 2091, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_254 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2091, 2093, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_255 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2093, 2095, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_256 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2095, 2097, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_257 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2097, 2099, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_258 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2099, 2101, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_259 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2101, 2103, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_260 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2103, 2105, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_261 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2105, 2107, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_262 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2107, 2109, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_263 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2109, 2111, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_264 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2111, 2113, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_265 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2113, 2115, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_266 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2115, 2117, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_267 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2117, 2119, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_268 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2119, 2121, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_269 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2121, 2123, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_270 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2123, 2125, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_271 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2125, 2127, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_272 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2127, 2129, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_273 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2129, 2131, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_274 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2131, 2133, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_275 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2133, 2135, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_276 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2135, 2137, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_277 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2137, 2139, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_278 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2139, 2141, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_279 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2141, 2143, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_280 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2143, 2145, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_281 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2145, 2147, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_282 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2147, 2149, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_283 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2149, 2151, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_284 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2151, 2153, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_285 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2153, 2155, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_286 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2155, 2157, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_287 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2157, 2159, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_288 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2159, 2161, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_289 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2161, 2163, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_290 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2163, 2165, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_291 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2165, 2167, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_292 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2167, 2169, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_293 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2169, 2171, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_294 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2171, 2173, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_295 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2173, 2175, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_296 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2175, 2177, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_297 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2177, 2179, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_298 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2179, 2181, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_299 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2181, 2183, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_300 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2183, 2185, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_301 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2185, 2187, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_302 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2187, 2191, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_303 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2191, 2195, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_304 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2195, 2199, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_305 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2199, 2203, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_306 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2203, 2207, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_307 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2207, 2211, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_308 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2211, 2215, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_309 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2215, 2219, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_310 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2219, 2223, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_311 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2223, 2227, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_312 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2227, 2231, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_313 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2231, 2235, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_314 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2235, 2239, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_315 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2239, 2243, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_316 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2243, 2247, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_317 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2247, 2251, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_318 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2251, 2255, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_319 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2255, 2259, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_320 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2259, 2263, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_321 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2263, 2267, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_322 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2267, 2271, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_323 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2271, 2275, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_324 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2275, 2279, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_325 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2279, 2287, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_326 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2287, 2295, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_327 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2295, 2303, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_328 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2303, 2311, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_329 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2311, 2319, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_330 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2319, 2327, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_331 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2327, 2335, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_332 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2335, 2343, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_333 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2343, 2351, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_334 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2351, 2359, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_335 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2359, 2367, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_336 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2367, 2375, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_337 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2375, 2383, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_338 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2383, 2391, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_339 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2391, 2399, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_340 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2399, 2407, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_341 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2407, 2415, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_342 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2415, 2423, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_343 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2423, 2431, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_344 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2431, 2439, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_345 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2439, 2447, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_346 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2447, 2463, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_347 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2463, 2479, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_348 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2479, 2495, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_349 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2495, 2511, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_350 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2511, 2527, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_351 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2527, 2543, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_352 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2543, 2559, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_353 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2559, 2575, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_354 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2575, 2591, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_355 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2591, 2607, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_356 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2607, 2623, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_357 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2623, 2639, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_358 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2639, 2655, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_359 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2655, 2671, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_360 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2671, 2687, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_361 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2687, 2703, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_362 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2703, 2719, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_363 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2719, 2735, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_364 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2735, 2751, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_365 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2751, 2783, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_366 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2783, 2815, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_367 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2815, 2847, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_368 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2847, 2879, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_369 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2879, 2911, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_370 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2911, 2943, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_371 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2943, 2975, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_372 :
    b6r3a_07bbba_odBoxOk 3
      ⟨2975, 3007, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_373 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3007, 3039, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_374 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3039, 3071, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_375 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3071, 3103, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_376 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3103, 3135, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_377 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3135, 3167, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_378 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3167, 3199, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_379 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3199, 3231, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_380 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3231, 3263, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_381 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3263, 3295, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_382 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3295, 3327, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_383 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3327, 3391, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_384 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3391, 3455, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_385 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3455, 3519, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_386 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3519, 3583, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_387 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3583, 3647, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_388 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3647, 3711, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_389 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3711, 3775, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_390 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3775, 3839, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_391 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3839, 3903, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_392 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3903, 3967, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_393 :
    b6r3a_07bbba_odBoxOk 3
      ⟨3967, 4031, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_394 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4031, 4095, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_395 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4095, 4159, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_396 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4159, 4223, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_397 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4223, 4287, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_398 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4287, 4351, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_399 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4351, 4415, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_400 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4415, 4543, 256, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_401 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4543, 4671, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_402 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4671, 4799, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_403 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4799, 4927, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_404 :
    b6r3a_07bbba_odBoxOk 3
      ⟨4927, 5055, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_405 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5055, 5183, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_406 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5183, 5311, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_407 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5311, 5439, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_408 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5439, 5567, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_409 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5567, 5695, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_410 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5695, 5823, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_411 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5823, 5951, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_412 :
    b6r3a_07bbba_odBoxOk 3
      ⟨5951, 6079, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_413 :
    b6r3a_07bbba_odBoxOk 3
      ⟨6079, 6207, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_414 :
    b6r3a_07bbba_odBoxOk 3
      ⟨6207, 6335, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_415 :
    b6r3a_07bbba_odBoxOk 3
      ⟨6335, 6463, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_416 :
    b6r3a_07bbba_odBoxOk 3
      ⟨6463, 6591, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_417 :
    b6r3a_07bbba_odBoxOk 3
      ⟨6591, 6847, 256, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_418 :
    b6r3a_07bbba_odBoxOk 3
      ⟨6847, 7103, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_419 :
    b6r3a_07bbba_odBoxOk 3
      ⟨7103, 7359, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_420 :
    b6r3a_07bbba_odBoxOk 3
      ⟨7359, 7615, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_421 :
    b6r3a_07bbba_odBoxOk 3
      ⟨7615, 7871, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_422 :
    b6r3a_07bbba_odBoxOk 3
      ⟨7871, 8127, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_423 :
    b6r3a_07bbba_odBoxOk 3
      ⟨8127, 8383, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_424 :
    b6r3a_07bbba_odBoxOk 3
      ⟨8383, 8639, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_425 :
    b6r3a_07bbba_odBoxOk 3
      ⟨8639, 8895, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_426 :
    b6r3a_07bbba_odBoxOk 3
      ⟨8895, 9151, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_427 :
    b6r3a_07bbba_odBoxOk 3
      ⟨9151, 9407, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_428 :
    b6r3a_07bbba_odBoxOk 3
      ⟨9407, 9663, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_429 :
    b6r3a_07bbba_odBoxOk 3
      ⟨9663, 9919, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_430 :
    b6r3a_07bbba_odBoxOk 3
      ⟨9919, 10175, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_431 :
    b6r3a_07bbba_odBoxOk 3
      ⟨10175, 10431, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_432 :
    b6r3a_07bbba_odBoxOk 3
      ⟨10431, 10687, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_433 :
    b6r3a_07bbba_odBoxOk 3
      ⟨10687, 10943, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_434 :
    b6r3a_07bbba_odBoxOk 3
      ⟨10943, 11199, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_435 :
    b6r3a_07bbba_odBoxOk 3
      ⟨11199, 11711, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_436 :
    b6r3a_07bbba_odBoxOk 3
      ⟨23422, 23999, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_437 :
    b6r3a_07bbba_odBoxOk 3
      ⟨23999, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      1209 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      4 1 (b6r3a_07bbba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_59 <|
  hr
private theorem b6r3a_07bbba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      1563 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      1209 256 (b6r3a_07bbba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_119 <|
  hr
private theorem b6r3a_07bbba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      1819 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      1563 256 (b6r3a_07bbba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_179 <|
  hr
private theorem b6r3a_07bbba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      2059 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      1819 256 (b6r3a_07bbba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_239 <|
  hr
private theorem b6r3a_07bbba_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      2183 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      2059 256 (b6r3a_07bbba_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_299 <|
  hr
private theorem b6r3a_07bbba_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      2671 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      2183 256 (b6r3a_07bbba_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_359 <|
  hr
private theorem b6r3a_07bbba_od3_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      7359 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      2671 256 (b6r3a_07bbba_od3_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_419 <|
  hr
private theorem b6r3a_07bbba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      7359 256 b6r3a_07bbba_od3_boxes_c7 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbba_od3_437 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_07bbba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbba_pPos b6r3a_07bbba_pNeg b6r3a_07bbba_pPosCol b6r3a_07bbba_pNegCol
      82818 82825 223820 223840 160000 3
      48 1
      4 1 b6r3a_07bbba_od3_boxes = true :=
  b6r3a_07bbba_od3_ok_s0 <|
  b6r3a_07bbba_od3_ok_s1 <|
  b6r3a_07bbba_od3_ok_s2 <|
  b6r3a_07bbba_od3_ok_s3 <|
  b6r3a_07bbba_od3_ok_s4 <|
  b6r3a_07bbba_od3_ok_s5 <|
  b6r3a_07bbba_od3_ok_s6 <|
  b6r3a_07bbba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
