/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbaaCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.518312]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r1_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbaa_od3_0 :
    b6r1_02bbaa_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_1 :
    b6r1_02bbaa_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_2 :
    b6r1_02bbaa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_3 :
    b6r1_02bbaa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_4 :
    b6r1_02bbaa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_5 :
    b6r1_02bbaa_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_6 :
    b6r1_02bbaa_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_7 :
    b6r1_02bbaa_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_8 :
    b6r1_02bbaa_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_9 :
    b6r1_02bbaa_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_10 :
    b6r1_02bbaa_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_11 :
    b6r1_02bbaa_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_12 :
    b6r1_02bbaa_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_13 :
    b6r1_02bbaa_odBoxOk 3
      ⟨141, 142, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_14 :
    b6r1_02bbaa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_15 :
    b6r1_02bbaa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_16 :
    b6r1_02bbaa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_17 :
    b6r1_02bbaa_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_18 :
    b6r1_02bbaa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_19 :
    b6r1_02bbaa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_20 :
    b6r1_02bbaa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_21 :
    b6r1_02bbaa_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_22 :
    b6r1_02bbaa_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_23 :
    b6r1_02bbaa_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_24 :
    b6r1_02bbaa_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_25 :
    b6r1_02bbaa_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_26 :
    b6r1_02bbaa_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_27 :
    b6r1_02bbaa_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_28 :
    b6r1_02bbaa_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_29 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_30 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_31 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_32 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_33 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_34 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_35 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_36 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_37 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_38 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_39 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_40 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1185, 1186, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_41 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_42 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2373, 2374, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_43 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2374, 2375, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_44 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2375, 2376, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_45 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_46 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_47 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_48 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_49 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2380, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_50 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_51 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1191, 1192, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_52 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1192, 1193, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_53 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_54 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_55 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1195, 1196, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_56 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_57 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_58 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_59 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1199, 1200, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_60 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1200, 1201, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_61 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1201, 1203, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_62 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1203, 1205, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_63 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1205, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_64 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_65 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_66 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_67 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_68 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_69 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_70 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_71 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_72 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1223, 1227, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_73 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1227, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_74 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1231, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_75 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_76 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1239, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_77 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_78 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_79 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1251, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_80 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1255, 1259, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_81 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_82 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_83 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_84 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_85 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_86 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_87 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1283, 1291, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_88 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1291, 1299, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_89 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1299, 1307, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_90 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1307, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_91 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1315, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_92 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1323, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_93 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1331, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_94 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1339, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_95 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1347, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_96 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1355, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_97 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1363, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_98 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1371, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_99 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1379, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_100 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1387, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_101 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1395, 1403, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_102 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1403, 1411, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_103 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1411, 1419, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_104 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1419, 1427, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_105 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1427, 1435, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_106 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1435, 1443, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_107 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1443, 1451, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_108 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1451, 1459, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_109 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1459, 1467, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_110 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1467, 1475, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_111 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1475, 1483, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_112 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1483, 1491, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_113 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1491, 1499, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_114 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1499, 1507, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_115 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1507, 1515, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_116 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1515, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_117 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1523, 1531, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_118 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1531, 1539, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_119 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1539, 1547, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_120 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1547, 1555, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_121 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1555, 1563, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_122 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1563, 1571, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_123 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1571, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_124 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1579, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_125 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1587, 1595, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_126 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1595, 1603, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_127 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1603, 1611, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_128 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1611, 1619, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_129 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1619, 1627, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_130 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1627, 1635, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_131 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1635, 1643, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_132 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1643, 1651, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_133 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1651, 1659, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_134 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1659, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_135 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1663, 1667, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_136 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1667, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_137 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1671, 1675, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_138 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1675, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_139 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1679, 1683, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_140 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1683, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_141 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1687, 1691, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_142 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1691, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_143 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1695, 1699, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_144 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1699, 1703, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_145 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1703, 1707, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_146 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1707, 1711, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_147 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1711, 1715, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_148 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1715, 1719, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_149 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1719, 1723, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_150 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1723, 1727, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_151 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1727, 1731, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_152 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1731, 1735, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_153 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1735, 1739, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_154 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1739, 1743, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_155 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1743, 1747, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_156 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1747, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_157 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1751, 1755, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_158 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1755, 1759, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_159 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1759, 1763, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_160 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1763, 1767, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_161 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1767, 1771, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_162 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1771, 1775, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_163 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1775, 1779, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_164 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1779, 1781, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_165 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1781, 1783, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_166 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1783, 1785, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_167 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1785, 1787, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_168 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1787, 1789, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_169 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1789, 1791, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_170 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1791, 1793, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_171 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1793, 1795, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_172 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1795, 1797, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_173 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_174 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1799, 1801, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_175 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1801, 1803, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_176 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1803, 1805, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_177 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1805, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_178 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1807, 1809, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_179 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1809, 1811, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_180 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1811, 1813, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_181 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1813, 1815, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_182 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1815, 1817, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_183 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1817, 1819, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_184 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1819, 1821, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_185 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1821, 1823, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_186 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1823, 1825, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_187 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1825, 1827, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_188 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1827, 1829, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_189 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1829, 1831, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_190 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1831, 1833, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_191 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1833, 1835, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_192 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1835, 1837, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_193 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1837, 1839, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_194 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1839, 1841, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_195 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1841, 1843, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_196 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1843, 1845, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_197 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1845, 1847, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_198 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1847, 1849, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_199 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1849, 1851, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_200 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1851, 1853, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_201 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1853, 1855, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_202 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1855, 1857, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_203 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1857, 1859, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_204 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1859, 1861, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_205 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1861, 1863, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_206 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1863, 1865, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_207 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1865, 1867, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_208 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1867, 1871, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_209 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1871, 1875, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_210 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1875, 1879, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_211 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1879, 1883, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_212 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1883, 1887, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_213 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1887, 1891, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_214 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1891, 1895, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_215 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1895, 1899, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_216 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1899, 1903, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_217 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1903, 1907, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_218 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1907, 1911, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_219 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1911, 1915, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_220 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1915, 1919, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_221 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1919, 1923, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_222 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1923, 1927, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_223 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1927, 1931, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_224 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1931, 1935, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_225 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1935, 1939, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_226 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1939, 1943, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_227 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1943, 1947, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_228 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1947, 1951, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_229 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1951, 1955, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_230 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1955, 1959, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_231 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1959, 1963, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_232 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1963, 1967, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_233 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1967, 1971, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_234 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1971, 1975, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_235 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1975, 1983, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_236 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1983, 1991, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_237 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1991, 1999, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_238 :
    b6r1_02bbaa_odBoxOk 3
      ⟨1999, 2007, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_239 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2007, 2015, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_240 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2015, 2023, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_241 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2023, 2031, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_242 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2031, 2039, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_243 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2039, 2047, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_244 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2047, 2055, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_245 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2055, 2063, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_246 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2063, 2071, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_247 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2071, 2079, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_248 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2079, 2087, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_249 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2087, 2095, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_250 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2095, 2103, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_251 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2103, 2111, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_252 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2111, 2119, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_253 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2119, 2127, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_254 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2127, 2135, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_255 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2135, 2143, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_256 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2143, 2151, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_257 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2151, 2159, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_258 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2159, 2167, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_259 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2167, 2175, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_260 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2175, 2183, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_261 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2183, 2191, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_262 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2191, 2199, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_263 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2199, 2215, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_264 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2215, 2231, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_265 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2231, 2247, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_266 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2247, 2263, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_267 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2263, 2279, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_268 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2279, 2295, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_269 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2295, 2311, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_270 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2311, 2327, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_271 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2327, 2343, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_272 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2343, 2359, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_273 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2359, 2375, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_274 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2375, 2391, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_275 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2391, 2407, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_276 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2407, 2423, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_277 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2423, 2439, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_278 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2439, 2455, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_279 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2455, 2471, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_280 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2471, 2487, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_281 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2487, 2503, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_282 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2503, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_283 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2519, 2535, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_284 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2535, 2551, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_285 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2551, 2567, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_286 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2567, 2599, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_287 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2599, 2631, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_288 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2631, 2663, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_289 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2663, 2695, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_290 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2695, 2727, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_291 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2727, 2759, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_292 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2759, 2791, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_293 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2791, 2823, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_294 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2823, 2855, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_295 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2855, 2887, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_296 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2887, 2919, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_297 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2919, 2951, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_298 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2951, 2983, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_299 :
    b6r1_02bbaa_odBoxOk 3
      ⟨2983, 3015, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_300 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3015, 3047, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_301 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3047, 3079, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_302 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3079, 3111, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_303 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3111, 3143, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_304 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3143, 3207, 256, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_305 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3207, 3271, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_306 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3271, 3335, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_307 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3335, 3399, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_308 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3399, 3463, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_309 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3463, 3527, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_310 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3527, 3591, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_311 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3591, 3655, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_312 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3655, 3719, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_313 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3719, 3783, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_314 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3783, 3847, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_315 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3847, 3911, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_316 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3911, 3975, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_317 :
    b6r1_02bbaa_odBoxOk 3
      ⟨3975, 4039, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_318 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4039, 4103, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_319 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4103, 4167, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_320 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4167, 4231, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_321 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4231, 4295, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_322 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4295, 4423, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_323 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4423, 4551, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_324 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4551, 4679, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_325 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4679, 4807, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_326 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4807, 4935, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_327 :
    b6r1_02bbaa_odBoxOk 3
      ⟨4935, 5063, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_328 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5063, 5191, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_329 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5191, 5319, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_330 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5319, 5447, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_331 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5447, 5575, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_332 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5575, 5703, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_333 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5703, 5831, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_334 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5831, 5959, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_335 :
    b6r1_02bbaa_odBoxOk 3
      ⟨5959, 6087, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_336 :
    b6r1_02bbaa_odBoxOk 3
      ⟨6087, 6215, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_337 :
    b6r1_02bbaa_odBoxOk 3
      ⟨6215, 6343, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_338 :
    b6r1_02bbaa_odBoxOk 3
      ⟨6343, 6471, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_339 :
    b6r1_02bbaa_odBoxOk 3
      ⟨6471, 6599, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_340 :
    b6r1_02bbaa_odBoxOk 3
      ⟨6599, 6855, 256, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_341 :
    b6r1_02bbaa_odBoxOk 3
      ⟨6855, 7111, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_342 :
    b6r1_02bbaa_odBoxOk 3
      ⟨7111, 7367, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_343 :
    b6r1_02bbaa_odBoxOk 3
      ⟨7367, 7623, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_344 :
    b6r1_02bbaa_odBoxOk 3
      ⟨7623, 7879, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_345 :
    b6r1_02bbaa_odBoxOk 3
      ⟨7879, 8135, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_346 :
    b6r1_02bbaa_odBoxOk 3
      ⟨8135, 8391, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_347 :
    b6r1_02bbaa_odBoxOk 3
      ⟨8391, 8647, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_348 :
    b6r1_02bbaa_odBoxOk 3
      ⟨8647, 8903, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_349 :
    b6r1_02bbaa_odBoxOk 3
      ⟨8903, 9159, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_350 :
    b6r1_02bbaa_odBoxOk 3
      ⟨9159, 9415, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_351 :
    b6r1_02bbaa_odBoxOk 3
      ⟨9415, 9671, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_352 :
    b6r1_02bbaa_odBoxOk 3
      ⟨9671, 9927, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_353 :
    b6r1_02bbaa_odBoxOk 3
      ⟨9927, 10183, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_354 :
    b6r1_02bbaa_odBoxOk 3
      ⟨10183, 10439, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_355 :
    b6r1_02bbaa_odBoxOk 3
      ⟨10439, 10695, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_356 :
    b6r1_02bbaa_odBoxOk 3
      ⟨10695, 10951, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_357 :
    b6r1_02bbaa_odBoxOk 3
      ⟨10951, 11207, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_358 :
    b6r1_02bbaa_odBoxOk 3
      ⟨11207, 11463, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_359 :
    b6r1_02bbaa_odBoxOk 3
      ⟨11463, 11975, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_360 :
    b6r1_02bbaa_odBoxOk 3
      ⟨11975, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      1200 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      4 1 (b6r1_02bbaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_59 <|
  hr
private theorem b6r1_02bbaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      1547 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      1200 256 (b6r1_02bbaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_119 <|
  hr
private theorem b6r1_02bbaa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      1811 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      1547 256 (b6r1_02bbaa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_179 <|
  hr
private theorem b6r1_02bbaa_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      2015 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      1811 256 (b6r1_02bbaa_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_239 <|
  hr
private theorem b6r1_02bbaa_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      3015 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      2015 256 (b6r1_02bbaa_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_299 <|
  hr
private theorem b6r1_02bbaa_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      11975 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      3015 256 (b6r1_02bbaa_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_359 <|
  hr
private theorem b6r1_02bbaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      11975 256 b6r1_02bbaa_od3_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbaa_od3_360 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbaa_pPos b6r1_02bbaa_pNeg b6r1_02bbaa_pPosCol b6r1_02bbaa_pNegCol
      41458 41465 111720 111740 80000 3
      48 1
      4 1 b6r1_02bbaa_od3_boxes = true :=
  b6r1_02bbaa_od3_ok_s0 <|
  b6r1_02bbaa_od3_ok_s1 <|
  b6r1_02bbaa_od3_ok_s2 <|
  b6r1_02bbaa_od3_ok_s3 <|
  b6r1_02bbaa_od3_ok_s4 <|
  b6r1_02bbaa_od3_ok_s5 <|
  b6r1_02bbaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
