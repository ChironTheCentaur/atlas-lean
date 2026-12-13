/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02aCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.518225]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2b_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02a_od3_0 :
    b6r2b_02a_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_1 :
    b6r2b_02a_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_2 :
    b6r2b_02a_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_3 :
    b6r2b_02a_odBoxOk 3
      ⟨519, 523, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_4 :
    b6r2b_02a_odBoxOk 3
      ⟨523, 527, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_5 :
    b6r2b_02a_odBoxOk 3
      ⟨527, 531, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_6 :
    b6r2b_02a_odBoxOk 3
      ⟨531, 535, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_7 :
    b6r2b_02a_odBoxOk 3
      ⟨535, 539, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_8 :
    b6r2b_02a_odBoxOk 3
      ⟨539, 543, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_9 :
    b6r2b_02a_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_10 :
    b6r2b_02a_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_11 :
    b6r2b_02a_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_12 :
    b6r2b_02a_odBoxOk 3
      ⟨555, 559, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_13 :
    b6r2b_02a_odBoxOk 3
      ⟨559, 561, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_14 :
    b6r2b_02a_odBoxOk 3
      ⟨561, 563, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_15 :
    b6r2b_02a_odBoxOk 3
      ⟨563, 565, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_16 :
    b6r2b_02a_odBoxOk 3
      ⟨565, 567, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_17 :
    b6r2b_02a_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_18 :
    b6r2b_02a_odBoxOk 3
      ⟨569, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_19 :
    b6r2b_02a_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_20 :
    b6r2b_02a_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_21 :
    b6r2b_02a_odBoxOk 3
      ⟨575, 577, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_22 :
    b6r2b_02a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_23 :
    b6r2b_02a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_24 :
    b6r2b_02a_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_25 :
    b6r2b_02a_odBoxOk 3
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_26 :
    b6r2b_02a_odBoxOk 3
      ⟨581, 582, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_27 :
    b6r2b_02a_odBoxOk 3
      ⟨1164, 1165, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_28 :
    b6r2b_02a_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_29 :
    b6r2b_02a_odBoxOk 3
      ⟨1166, 1167, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_30 :
    b6r2b_02a_odBoxOk 3
      ⟨1167, 1168, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_31 :
    b6r2b_02a_odBoxOk 3
      ⟨1168, 1169, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_32 :
    b6r2b_02a_odBoxOk 3
      ⟨1169, 1170, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_33 :
    b6r2b_02a_odBoxOk 3
      ⟨1170, 1171, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_34 :
    b6r2b_02a_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_35 :
    b6r2b_02a_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_36 :
    b6r2b_02a_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_37 :
    b6r2b_02a_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_38 :
    b6r2b_02a_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_39 :
    b6r2b_02a_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_40 :
    b6r2b_02a_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_41 :
    b6r2b_02a_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_42 :
    b6r2b_02a_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_43 :
    b6r2b_02a_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_44 :
    b6r2b_02a_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_45 :
    b6r2b_02a_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_46 :
    b6r2b_02a_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_47 :
    b6r2b_02a_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_48 :
    b6r2b_02a_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_49 :
    b6r2b_02a_odBoxOk 3
      ⟨1186, 1187, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_50 :
    b6r2b_02a_odBoxOk 3
      ⟨1187, 1189, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_51 :
    b6r2b_02a_odBoxOk 3
      ⟨1189, 1191, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_52 :
    b6r2b_02a_odBoxOk 3
      ⟨1191, 1193, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_53 :
    b6r2b_02a_odBoxOk 3
      ⟨1193, 1195, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_54 :
    b6r2b_02a_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_55 :
    b6r2b_02a_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_56 :
    b6r2b_02a_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_57 :
    b6r2b_02a_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_58 :
    b6r2b_02a_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_59 :
    b6r2b_02a_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_60 :
    b6r2b_02a_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_61 :
    b6r2b_02a_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_62 :
    b6r2b_02a_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_63 :
    b6r2b_02a_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_64 :
    b6r2b_02a_odBoxOk 3
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_65 :
    b6r2b_02a_odBoxOk 3
      ⟨1217, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_66 :
    b6r2b_02a_odBoxOk 3
      ⟨1219, 1223, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_67 :
    b6r2b_02a_odBoxOk 3
      ⟨1223, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_68 :
    b6r2b_02a_odBoxOk 3
      ⟨1227, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_69 :
    b6r2b_02a_odBoxOk 3
      ⟨1231, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_70 :
    b6r2b_02a_odBoxOk 3
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_71 :
    b6r2b_02a_odBoxOk 3
      ⟨1239, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_72 :
    b6r2b_02a_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_73 :
    b6r2b_02a_odBoxOk 3
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_74 :
    b6r2b_02a_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_75 :
    b6r2b_02a_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_76 :
    b6r2b_02a_odBoxOk 3
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_77 :
    b6r2b_02a_odBoxOk 3
      ⟨1263, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_78 :
    b6r2b_02a_odBoxOk 3
      ⟨1267, 1271, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_79 :
    b6r2b_02a_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_80 :
    b6r2b_02a_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_81 :
    b6r2b_02a_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_82 :
    b6r2b_02a_odBoxOk 3
      ⟨1283, 1287, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_83 :
    b6r2b_02a_odBoxOk 3
      ⟨1287, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_84 :
    b6r2b_02a_odBoxOk 3
      ⟨1291, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_85 :
    b6r2b_02a_odBoxOk 3
      ⟨1295, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_86 :
    b6r2b_02a_odBoxOk 3
      ⟨1299, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_87 :
    b6r2b_02a_odBoxOk 3
      ⟨1303, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_88 :
    b6r2b_02a_odBoxOk 3
      ⟨1307, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_89 :
    b6r2b_02a_odBoxOk 3
      ⟨1311, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_90 :
    b6r2b_02a_odBoxOk 3
      ⟨1315, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_91 :
    b6r2b_02a_odBoxOk 3
      ⟨1319, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_92 :
    b6r2b_02a_odBoxOk 3
      ⟨1323, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_93 :
    b6r2b_02a_odBoxOk 3
      ⟨1327, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_94 :
    b6r2b_02a_odBoxOk 3
      ⟨1331, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_95 :
    b6r2b_02a_odBoxOk 3
      ⟨1335, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_96 :
    b6r2b_02a_odBoxOk 3
      ⟨1339, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_97 :
    b6r2b_02a_odBoxOk 3
      ⟨1343, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_98 :
    b6r2b_02a_odBoxOk 3
      ⟨1347, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_99 :
    b6r2b_02a_odBoxOk 3
      ⟨1351, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_100 :
    b6r2b_02a_odBoxOk 3
      ⟨1355, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_101 :
    b6r2b_02a_odBoxOk 3
      ⟨1359, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_102 :
    b6r2b_02a_odBoxOk 3
      ⟨1363, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_103 :
    b6r2b_02a_odBoxOk 3
      ⟨1367, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_104 :
    b6r2b_02a_odBoxOk 3
      ⟨1371, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_105 :
    b6r2b_02a_odBoxOk 3
      ⟨1375, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_106 :
    b6r2b_02a_odBoxOk 3
      ⟨1379, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_107 :
    b6r2b_02a_odBoxOk 3
      ⟨1383, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_108 :
    b6r2b_02a_odBoxOk 3
      ⟨1387, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_109 :
    b6r2b_02a_odBoxOk 3
      ⟨1391, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_110 :
    b6r2b_02a_odBoxOk 3
      ⟨1395, 1399, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_111 :
    b6r2b_02a_odBoxOk 3
      ⟨1399, 1407, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_112 :
    b6r2b_02a_odBoxOk 3
      ⟨1407, 1415, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_113 :
    b6r2b_02a_odBoxOk 3
      ⟨1415, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_114 :
    b6r2b_02a_odBoxOk 3
      ⟨1423, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_115 :
    b6r2b_02a_odBoxOk 3
      ⟨1431, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_116 :
    b6r2b_02a_odBoxOk 3
      ⟨1439, 1447, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_117 :
    b6r2b_02a_odBoxOk 3
      ⟨1447, 1455, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_118 :
    b6r2b_02a_odBoxOk 3
      ⟨1455, 1463, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_119 :
    b6r2b_02a_odBoxOk 3
      ⟨1463, 1471, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_120 :
    b6r2b_02a_odBoxOk 3
      ⟨1471, 1479, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_121 :
    b6r2b_02a_odBoxOk 3
      ⟨1479, 1487, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_122 :
    b6r2b_02a_odBoxOk 3
      ⟨1487, 1495, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_123 :
    b6r2b_02a_odBoxOk 3
      ⟨1495, 1503, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_124 :
    b6r2b_02a_odBoxOk 3
      ⟨1503, 1519, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_125 :
    b6r2b_02a_odBoxOk 3
      ⟨1519, 1535, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_126 :
    b6r2b_02a_odBoxOk 3
      ⟨1535, 1551, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_127 :
    b6r2b_02a_odBoxOk 3
      ⟨1551, 1567, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_128 :
    b6r2b_02a_odBoxOk 3
      ⟨1567, 1583, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_129 :
    b6r2b_02a_odBoxOk 3
      ⟨1583, 1599, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_130 :
    b6r2b_02a_odBoxOk 3
      ⟨1599, 1615, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_131 :
    b6r2b_02a_odBoxOk 3
      ⟨1615, 1631, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_132 :
    b6r2b_02a_odBoxOk 3
      ⟨1631, 1647, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_133 :
    b6r2b_02a_odBoxOk 3
      ⟨1647, 1663, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_134 :
    b6r2b_02a_odBoxOk 3
      ⟨1663, 1679, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_135 :
    b6r2b_02a_odBoxOk 3
      ⟨1679, 1695, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_136 :
    b6r2b_02a_odBoxOk 3
      ⟨1695, 1727, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_137 :
    b6r2b_02a_odBoxOk 3
      ⟨1727, 1759, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_138 :
    b6r2b_02a_odBoxOk 3
      ⟨1759, 1791, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_139 :
    b6r2b_02a_odBoxOk 3
      ⟨1791, 1823, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_140 :
    b6r2b_02a_odBoxOk 3
      ⟨1823, 1855, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_141 :
    b6r2b_02a_odBoxOk 3
      ⟨1855, 1887, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_142 :
    b6r2b_02a_odBoxOk 3
      ⟨1887, 1919, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_143 :
    b6r2b_02a_odBoxOk 3
      ⟨1919, 1951, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_144 :
    b6r2b_02a_odBoxOk 3
      ⟨1951, 1983, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_145 :
    b6r2b_02a_odBoxOk 3
      ⟨1983, 2015, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_146 :
    b6r2b_02a_odBoxOk 3
      ⟨2015, 2047, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_147 :
    b6r2b_02a_odBoxOk 3
      ⟨2047, 2079, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_148 :
    b6r2b_02a_odBoxOk 3
      ⟨2079, 2111, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_149 :
    b6r2b_02a_odBoxOk 3
      ⟨2111, 2143, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_150 :
    b6r2b_02a_odBoxOk 3
      ⟨2143, 2175, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_151 :
    b6r2b_02a_odBoxOk 3
      ⟨2175, 2207, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_152 :
    b6r2b_02a_odBoxOk 3
      ⟨2207, 2239, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_153 :
    b6r2b_02a_odBoxOk 3
      ⟨2239, 2303, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_154 :
    b6r2b_02a_odBoxOk 3
      ⟨2303, 2367, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_155 :
    b6r2b_02a_odBoxOk 3
      ⟨2367, 2431, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_156 :
    b6r2b_02a_odBoxOk 3
      ⟨2431, 2495, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_157 :
    b6r2b_02a_odBoxOk 3
      ⟨2495, 2559, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_158 :
    b6r2b_02a_odBoxOk 3
      ⟨2559, 2623, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_159 :
    b6r2b_02a_odBoxOk 3
      ⟨2623, 2687, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_160 :
    b6r2b_02a_odBoxOk 3
      ⟨2687, 2751, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_161 :
    b6r2b_02a_odBoxOk 3
      ⟨2751, 2815, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_162 :
    b6r2b_02a_odBoxOk 3
      ⟨2815, 2879, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_163 :
    b6r2b_02a_odBoxOk 3
      ⟨2879, 2943, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_164 :
    b6r2b_02a_odBoxOk 3
      ⟨2943, 3007, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_165 :
    b6r2b_02a_odBoxOk 3
      ⟨3007, 3071, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_166 :
    b6r2b_02a_odBoxOk 3
      ⟨3071, 3135, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_167 :
    b6r2b_02a_odBoxOk 3
      ⟨3135, 3199, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_168 :
    b6r2b_02a_odBoxOk 3
      ⟨3199, 3263, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_169 :
    b6r2b_02a_odBoxOk 3
      ⟨3263, 3327, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_170 :
    b6r2b_02a_odBoxOk 3
      ⟨3327, 3391, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_171 :
    b6r2b_02a_odBoxOk 3
      ⟨3391, 3455, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_172 :
    b6r2b_02a_odBoxOk 3
      ⟨3455, 3519, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_173 :
    b6r2b_02a_odBoxOk 3
      ⟨3519, 3583, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_174 :
    b6r2b_02a_odBoxOk 3
      ⟨3583, 3647, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_175 :
    b6r2b_02a_odBoxOk 3
      ⟨3647, 3775, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_176 :
    b6r2b_02a_odBoxOk 3
      ⟨3775, 3903, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_177 :
    b6r2b_02a_odBoxOk 3
      ⟨3903, 4031, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_178 :
    b6r2b_02a_odBoxOk 3
      ⟨4031, 4159, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_179 :
    b6r2b_02a_odBoxOk 3
      ⟨4159, 4287, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_180 :
    b6r2b_02a_odBoxOk 3
      ⟨4287, 4415, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_181 :
    b6r2b_02a_odBoxOk 3
      ⟨4415, 4543, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_182 :
    b6r2b_02a_odBoxOk 3
      ⟨4543, 4671, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_183 :
    b6r2b_02a_odBoxOk 3
      ⟨4671, 4799, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_184 :
    b6r2b_02a_odBoxOk 3
      ⟨4799, 4927, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_185 :
    b6r2b_02a_odBoxOk 3
      ⟨4927, 5055, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_186 :
    b6r2b_02a_odBoxOk 3
      ⟨5055, 5183, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_187 :
    b6r2b_02a_odBoxOk 3
      ⟨5183, 5311, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_188 :
    b6r2b_02a_odBoxOk 3
      ⟨5311, 5567, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_189 :
    b6r2b_02a_odBoxOk 3
      ⟨5567, 5823, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_190 :
    b6r2b_02a_odBoxOk 3
      ⟨5823, 6079, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_191 :
    b6r2b_02a_odBoxOk 3
      ⟨6079, 6335, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_192 :
    b6r2b_02a_odBoxOk 3
      ⟨6335, 6591, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_193 :
    b6r2b_02a_odBoxOk 3
      ⟨6591, 6847, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_194 :
    b6r2b_02a_odBoxOk 3
      ⟨6847, 7103, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_195 :
    b6r2b_02a_odBoxOk 3
      ⟨7103, 7359, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_196 :
    b6r2b_02a_odBoxOk 3
      ⟨7359, 7615, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_197 :
    b6r2b_02a_odBoxOk 3
      ⟨7615, 7871, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_198 :
    b6r2b_02a_odBoxOk 3
      ⟨7871, 8127, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_199 :
    b6r2b_02a_odBoxOk 3
      ⟨8127, 8639, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_200 :
    b6r2b_02a_odBoxOk 3
      ⟨8639, 9151, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_201 :
    b6r2b_02a_odBoxOk 3
      ⟨9151, 9663, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_202 :
    b6r2b_02a_odBoxOk 3
      ⟨9663, 10175, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_203 :
    b6r2b_02a_odBoxOk 3
      ⟨10175, 10687, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_204 :
    b6r2b_02a_odBoxOk 3
      ⟨10687, 11199, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_205 :
    b6r2b_02a_odBoxOk 3
      ⟨11199, 11711, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_206 :
    b6r2b_02a_odBoxOk 3
      ⟨11711, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      1207 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      4 1 (b6r2b_02a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_59 <|
  hr
private theorem b6r2b_02a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      1471 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      1207 256 (b6r2b_02a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_119 <|
  hr
private theorem b6r2b_02a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      4287 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      1471 256 (b6r2b_02a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_179 <|
  hr
private theorem b6r2b_02a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      4287 256 b6r2b_02a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02a_od3_206 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3
      48 1
      4 1 b6r2b_02a_od3_boxes = true :=
  b6r2b_02a_od3_ok_s0 <|
  b6r2b_02a_od3_ok_s1 <|
  b6r2b_02a_od3_ok_s2 <|
  b6r2b_02a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
