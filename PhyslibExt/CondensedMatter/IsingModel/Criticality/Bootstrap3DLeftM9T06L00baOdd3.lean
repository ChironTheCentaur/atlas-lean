/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06L00baCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.516875]x[1.39425,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06l_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06l_00ba_od3_0 :
    m9t06l_00ba_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_1 :
    m9t06l_00ba_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_2 :
    m9t06l_00ba_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_3 :
    m9t06l_00ba_odBoxOk 3
      ⟨519, 523, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_4 :
    m9t06l_00ba_odBoxOk 3
      ⟨523, 527, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_5 :
    m9t06l_00ba_odBoxOk 3
      ⟨527, 531, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_6 :
    m9t06l_00ba_odBoxOk 3
      ⟨531, 535, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_7 :
    m9t06l_00ba_odBoxOk 3
      ⟨535, 539, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_8 :
    m9t06l_00ba_odBoxOk 3
      ⟨539, 543, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_9 :
    m9t06l_00ba_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_10 :
    m9t06l_00ba_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_11 :
    m9t06l_00ba_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_12 :
    m9t06l_00ba_odBoxOk 3
      ⟨555, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_13 :
    m9t06l_00ba_odBoxOk 3
      ⟨559, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_14 :
    m9t06l_00ba_odBoxOk 3
      ⟨563, 565, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_15 :
    m9t06l_00ba_odBoxOk 3
      ⟨565, 567, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_16 :
    m9t06l_00ba_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_17 :
    m9t06l_00ba_odBoxOk 3
      ⟨569, 571, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_18 :
    m9t06l_00ba_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_19 :
    m9t06l_00ba_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_20 :
    m9t06l_00ba_odBoxOk 3
      ⟨575, 577, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_21 :
    m9t06l_00ba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_22 :
    m9t06l_00ba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_23 :
    m9t06l_00ba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_24 :
    m9t06l_00ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_25 :
    m9t06l_00ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_26 :
    m9t06l_00ba_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_27 :
    m9t06l_00ba_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_28 :
    m9t06l_00ba_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_29 :
    m9t06l_00ba_odBoxOk 3
      ⟨585, 586, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_30 :
    m9t06l_00ba_odBoxOk 3
      ⟨586, 587, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_31 :
    m9t06l_00ba_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_32 :
    m9t06l_00ba_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_33 :
    m9t06l_00ba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_34 :
    m9t06l_00ba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_35 :
    m9t06l_00ba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_36 :
    m9t06l_00ba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_37 :
    m9t06l_00ba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_38 :
    m9t06l_00ba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_39 :
    m9t06l_00ba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_40 :
    m9t06l_00ba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_41 :
    m9t06l_00ba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_42 :
    m9t06l_00ba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_43 :
    m9t06l_00ba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_44 :
    m9t06l_00ba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_45 :
    m9t06l_00ba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_46 :
    m9t06l_00ba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_47 :
    m9t06l_00ba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_48 :
    m9t06l_00ba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_49 :
    m9t06l_00ba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_50 :
    m9t06l_00ba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_51 :
    m9t06l_00ba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_52 :
    m9t06l_00ba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_53 :
    m9t06l_00ba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_54 :
    m9t06l_00ba_odBoxOk 3
      ⟨1197, 1199, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_55 :
    m9t06l_00ba_odBoxOk 3
      ⟨1199, 1201, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_56 :
    m9t06l_00ba_odBoxOk 3
      ⟨1201, 1203, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_57 :
    m9t06l_00ba_odBoxOk 3
      ⟨1203, 1205, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_58 :
    m9t06l_00ba_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_59 :
    m9t06l_00ba_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_60 :
    m9t06l_00ba_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_61 :
    m9t06l_00ba_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_62 :
    m9t06l_00ba_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_63 :
    m9t06l_00ba_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_64 :
    m9t06l_00ba_odBoxOk 3
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_65 :
    m9t06l_00ba_odBoxOk 3
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_66 :
    m9t06l_00ba_odBoxOk 3
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_67 :
    m9t06l_00ba_odBoxOk 3
      ⟨1223, 1227, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_68 :
    m9t06l_00ba_odBoxOk 3
      ⟨1227, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_69 :
    m9t06l_00ba_odBoxOk 3
      ⟨1231, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_70 :
    m9t06l_00ba_odBoxOk 3
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_71 :
    m9t06l_00ba_odBoxOk 3
      ⟨1239, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_72 :
    m9t06l_00ba_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_73 :
    m9t06l_00ba_odBoxOk 3
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_74 :
    m9t06l_00ba_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_75 :
    m9t06l_00ba_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_76 :
    m9t06l_00ba_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_77 :
    m9t06l_00ba_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_78 :
    m9t06l_00ba_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_79 :
    m9t06l_00ba_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_80 :
    m9t06l_00ba_odBoxOk 3
      ⟨1275, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_81 :
    m9t06l_00ba_odBoxOk 3
      ⟨1279, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_82 :
    m9t06l_00ba_odBoxOk 3
      ⟨1283, 1287, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_83 :
    m9t06l_00ba_odBoxOk 3
      ⟨1287, 1295, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_84 :
    m9t06l_00ba_odBoxOk 3
      ⟨1295, 1303, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_85 :
    m9t06l_00ba_odBoxOk 3
      ⟨1303, 1311, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_86 :
    m9t06l_00ba_odBoxOk 3
      ⟨1311, 1319, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_87 :
    m9t06l_00ba_odBoxOk 3
      ⟨1319, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_88 :
    m9t06l_00ba_odBoxOk 3
      ⟨1327, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_89 :
    m9t06l_00ba_odBoxOk 3
      ⟨1335, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_90 :
    m9t06l_00ba_odBoxOk 3
      ⟨1343, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_91 :
    m9t06l_00ba_odBoxOk 3
      ⟨1351, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_92 :
    m9t06l_00ba_odBoxOk 3
      ⟨1359, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_93 :
    m9t06l_00ba_odBoxOk 3
      ⟨1367, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_94 :
    m9t06l_00ba_odBoxOk 3
      ⟨1375, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_95 :
    m9t06l_00ba_odBoxOk 3
      ⟨1383, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_96 :
    m9t06l_00ba_odBoxOk 3
      ⟨1391, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_97 :
    m9t06l_00ba_odBoxOk 3
      ⟨1399, 1407, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_98 :
    m9t06l_00ba_odBoxOk 3
      ⟨1407, 1415, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_99 :
    m9t06l_00ba_odBoxOk 3
      ⟨1415, 1423, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_100 :
    m9t06l_00ba_odBoxOk 3
      ⟨1423, 1431, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_101 :
    m9t06l_00ba_odBoxOk 3
      ⟨1431, 1439, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_102 :
    m9t06l_00ba_odBoxOk 3
      ⟨1439, 1447, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_103 :
    m9t06l_00ba_odBoxOk 3
      ⟨1447, 1455, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_104 :
    m9t06l_00ba_odBoxOk 3
      ⟨1455, 1463, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_105 :
    m9t06l_00ba_odBoxOk 3
      ⟨1463, 1471, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_106 :
    m9t06l_00ba_odBoxOk 3
      ⟨1471, 1479, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_107 :
    m9t06l_00ba_odBoxOk 3
      ⟨1479, 1487, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_108 :
    m9t06l_00ba_odBoxOk 3
      ⟨1487, 1495, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_109 :
    m9t06l_00ba_odBoxOk 3
      ⟨1495, 1503, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_110 :
    m9t06l_00ba_odBoxOk 3
      ⟨1503, 1511, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_111 :
    m9t06l_00ba_odBoxOk 3
      ⟨1511, 1519, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_112 :
    m9t06l_00ba_odBoxOk 3
      ⟨1519, 1527, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_113 :
    m9t06l_00ba_odBoxOk 3
      ⟨1527, 1535, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_114 :
    m9t06l_00ba_odBoxOk 3
      ⟨1535, 1543, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_115 :
    m9t06l_00ba_odBoxOk 3
      ⟨1543, 1551, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_116 :
    m9t06l_00ba_odBoxOk 3
      ⟨1551, 1559, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_117 :
    m9t06l_00ba_odBoxOk 3
      ⟨1559, 1567, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_118 :
    m9t06l_00ba_odBoxOk 3
      ⟨1567, 1575, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_119 :
    m9t06l_00ba_odBoxOk 3
      ⟨1575, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_120 :
    m9t06l_00ba_odBoxOk 3
      ⟨1583, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_121 :
    m9t06l_00ba_odBoxOk 3
      ⟨1591, 1599, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_122 :
    m9t06l_00ba_odBoxOk 3
      ⟨1599, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_123 :
    m9t06l_00ba_odBoxOk 3
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_124 :
    m9t06l_00ba_odBoxOk 3
      ⟨1615, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_125 :
    m9t06l_00ba_odBoxOk 3
      ⟨1623, 1631, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_126 :
    m9t06l_00ba_odBoxOk 3
      ⟨1631, 1639, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_127 :
    m9t06l_00ba_odBoxOk 3
      ⟨1639, 1647, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_128 :
    m9t06l_00ba_odBoxOk 3
      ⟨1647, 1655, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_129 :
    m9t06l_00ba_odBoxOk 3
      ⟨1655, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_130 :
    m9t06l_00ba_odBoxOk 3
      ⟨1663, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_131 :
    m9t06l_00ba_odBoxOk 3
      ⟨1671, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_132 :
    m9t06l_00ba_odBoxOk 3
      ⟨1679, 1687, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_133 :
    m9t06l_00ba_odBoxOk 3
      ⟨1687, 1695, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_134 :
    m9t06l_00ba_odBoxOk 3
      ⟨1695, 1703, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_135 :
    m9t06l_00ba_odBoxOk 3
      ⟨1703, 1711, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_136 :
    m9t06l_00ba_odBoxOk 3
      ⟨1711, 1719, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_137 :
    m9t06l_00ba_odBoxOk 3
      ⟨1719, 1727, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_138 :
    m9t06l_00ba_odBoxOk 3
      ⟨1727, 1735, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_139 :
    m9t06l_00ba_odBoxOk 3
      ⟨1735, 1743, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_140 :
    m9t06l_00ba_odBoxOk 3
      ⟨1743, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_141 :
    m9t06l_00ba_odBoxOk 3
      ⟨1751, 1759, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_142 :
    m9t06l_00ba_odBoxOk 3
      ⟨1759, 1767, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_143 :
    m9t06l_00ba_odBoxOk 3
      ⟨1767, 1775, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_144 :
    m9t06l_00ba_odBoxOk 3
      ⟨1775, 1783, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_145 :
    m9t06l_00ba_odBoxOk 3
      ⟨1783, 1791, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_146 :
    m9t06l_00ba_odBoxOk 3
      ⟨1791, 1799, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_147 :
    m9t06l_00ba_odBoxOk 3
      ⟨1799, 1807, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_148 :
    m9t06l_00ba_odBoxOk 3
      ⟨1807, 1815, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_149 :
    m9t06l_00ba_odBoxOk 3
      ⟨1815, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_150 :
    m9t06l_00ba_odBoxOk 3
      ⟨1823, 1831, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_151 :
    m9t06l_00ba_odBoxOk 3
      ⟨1831, 1839, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_152 :
    m9t06l_00ba_odBoxOk 3
      ⟨1839, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_153 :
    m9t06l_00ba_odBoxOk 3
      ⟨1847, 1855, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_154 :
    m9t06l_00ba_odBoxOk 3
      ⟨1855, 1863, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_155 :
    m9t06l_00ba_odBoxOk 3
      ⟨1863, 1871, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_156 :
    m9t06l_00ba_odBoxOk 3
      ⟨1871, 1879, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_157 :
    m9t06l_00ba_odBoxOk 3
      ⟨1879, 1887, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_158 :
    m9t06l_00ba_odBoxOk 3
      ⟨1887, 1895, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_159 :
    m9t06l_00ba_odBoxOk 3
      ⟨1895, 1903, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_160 :
    m9t06l_00ba_odBoxOk 3
      ⟨1903, 1911, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_161 :
    m9t06l_00ba_odBoxOk 3
      ⟨1911, 1919, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_162 :
    m9t06l_00ba_odBoxOk 3
      ⟨1919, 1927, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_163 :
    m9t06l_00ba_odBoxOk 3
      ⟨1927, 1935, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_164 :
    m9t06l_00ba_odBoxOk 3
      ⟨1935, 1943, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_165 :
    m9t06l_00ba_odBoxOk 3
      ⟨1943, 1951, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_166 :
    m9t06l_00ba_odBoxOk 3
      ⟨1951, 1959, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_167 :
    m9t06l_00ba_odBoxOk 3
      ⟨1959, 1967, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_168 :
    m9t06l_00ba_odBoxOk 3
      ⟨1967, 1975, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_169 :
    m9t06l_00ba_odBoxOk 3
      ⟨1975, 1983, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_170 :
    m9t06l_00ba_odBoxOk 3
      ⟨1983, 1991, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_171 :
    m9t06l_00ba_odBoxOk 3
      ⟨1991, 1999, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_172 :
    m9t06l_00ba_odBoxOk 3
      ⟨1999, 2007, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_173 :
    m9t06l_00ba_odBoxOk 3
      ⟨2007, 2015, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_174 :
    m9t06l_00ba_odBoxOk 3
      ⟨2015, 2023, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_175 :
    m9t06l_00ba_odBoxOk 3
      ⟨2023, 2031, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_176 :
    m9t06l_00ba_odBoxOk 3
      ⟨2031, 2039, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_177 :
    m9t06l_00ba_odBoxOk 3
      ⟨2039, 2047, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_178 :
    m9t06l_00ba_odBoxOk 3
      ⟨2047, 2055, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_179 :
    m9t06l_00ba_odBoxOk 3
      ⟨2055, 2063, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_180 :
    m9t06l_00ba_odBoxOk 3
      ⟨2063, 2071, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_181 :
    m9t06l_00ba_odBoxOk 3
      ⟨2071, 2079, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_182 :
    m9t06l_00ba_odBoxOk 3
      ⟨2079, 2087, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_183 :
    m9t06l_00ba_odBoxOk 3
      ⟨2087, 2095, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_184 :
    m9t06l_00ba_odBoxOk 3
      ⟨2095, 2103, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_185 :
    m9t06l_00ba_odBoxOk 3
      ⟨2103, 2111, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_186 :
    m9t06l_00ba_odBoxOk 3
      ⟨2111, 2119, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_187 :
    m9t06l_00ba_odBoxOk 3
      ⟨2119, 2127, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_188 :
    m9t06l_00ba_odBoxOk 3
      ⟨2127, 2135, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_189 :
    m9t06l_00ba_odBoxOk 3
      ⟨2135, 2143, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_190 :
    m9t06l_00ba_odBoxOk 3
      ⟨2143, 2151, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_191 :
    m9t06l_00ba_odBoxOk 3
      ⟨2151, 2159, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_192 :
    m9t06l_00ba_odBoxOk 3
      ⟨2159, 2167, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_193 :
    m9t06l_00ba_odBoxOk 3
      ⟨2167, 2175, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_194 :
    m9t06l_00ba_odBoxOk 3
      ⟨2175, 2183, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_195 :
    m9t06l_00ba_odBoxOk 3
      ⟨2183, 2191, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_196 :
    m9t06l_00ba_odBoxOk 3
      ⟨2191, 2199, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_197 :
    m9t06l_00ba_odBoxOk 3
      ⟨2199, 2207, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_198 :
    m9t06l_00ba_odBoxOk 3
      ⟨2207, 2215, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_199 :
    m9t06l_00ba_odBoxOk 3
      ⟨2215, 2223, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_200 :
    m9t06l_00ba_odBoxOk 3
      ⟨2223, 2231, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_201 :
    m9t06l_00ba_odBoxOk 3
      ⟨2231, 2239, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_202 :
    m9t06l_00ba_odBoxOk 3
      ⟨2239, 2247, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_203 :
    m9t06l_00ba_odBoxOk 3
      ⟨2247, 2255, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_204 :
    m9t06l_00ba_odBoxOk 3
      ⟨2255, 2263, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_205 :
    m9t06l_00ba_odBoxOk 3
      ⟨2263, 2271, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_206 :
    m9t06l_00ba_odBoxOk 3
      ⟨2271, 2279, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_207 :
    m9t06l_00ba_odBoxOk 3
      ⟨2279, 2287, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_208 :
    m9t06l_00ba_odBoxOk 3
      ⟨2287, 2295, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_209 :
    m9t06l_00ba_odBoxOk 3
      ⟨2295, 2303, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_210 :
    m9t06l_00ba_odBoxOk 3
      ⟨2303, 2311, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_211 :
    m9t06l_00ba_odBoxOk 3
      ⟨2311, 2319, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_212 :
    m9t06l_00ba_odBoxOk 3
      ⟨2319, 2327, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_213 :
    m9t06l_00ba_odBoxOk 3
      ⟨2327, 2343, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_214 :
    m9t06l_00ba_odBoxOk 3
      ⟨2343, 2359, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_215 :
    m9t06l_00ba_odBoxOk 3
      ⟨2359, 2375, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_216 :
    m9t06l_00ba_odBoxOk 3
      ⟨2375, 2391, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_217 :
    m9t06l_00ba_odBoxOk 3
      ⟨2391, 2407, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_218 :
    m9t06l_00ba_odBoxOk 3
      ⟨2407, 2423, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_219 :
    m9t06l_00ba_odBoxOk 3
      ⟨2423, 2439, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_220 :
    m9t06l_00ba_odBoxOk 3
      ⟨2439, 2455, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_221 :
    m9t06l_00ba_odBoxOk 3
      ⟨2455, 2471, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_222 :
    m9t06l_00ba_odBoxOk 3
      ⟨2471, 2487, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_223 :
    m9t06l_00ba_odBoxOk 3
      ⟨2487, 2503, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_224 :
    m9t06l_00ba_odBoxOk 3
      ⟨2503, 2519, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_225 :
    m9t06l_00ba_odBoxOk 3
      ⟨2519, 2535, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_226 :
    m9t06l_00ba_odBoxOk 3
      ⟨2535, 2551, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_227 :
    m9t06l_00ba_odBoxOk 3
      ⟨2551, 2567, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_228 :
    m9t06l_00ba_odBoxOk 3
      ⟨2567, 2583, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_229 :
    m9t06l_00ba_odBoxOk 3
      ⟨2583, 2599, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_230 :
    m9t06l_00ba_odBoxOk 3
      ⟨2599, 2615, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_231 :
    m9t06l_00ba_odBoxOk 3
      ⟨2615, 2631, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_232 :
    m9t06l_00ba_odBoxOk 3
      ⟨2631, 2647, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_233 :
    m9t06l_00ba_odBoxOk 3
      ⟨2647, 2679, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_234 :
    m9t06l_00ba_odBoxOk 3
      ⟨2679, 2711, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_235 :
    m9t06l_00ba_odBoxOk 3
      ⟨2711, 2743, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_236 :
    m9t06l_00ba_odBoxOk 3
      ⟨2743, 2775, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_237 :
    m9t06l_00ba_odBoxOk 3
      ⟨2775, 2807, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_238 :
    m9t06l_00ba_odBoxOk 3
      ⟨2807, 2839, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_239 :
    m9t06l_00ba_odBoxOk 3
      ⟨2839, 2871, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_240 :
    m9t06l_00ba_odBoxOk 3
      ⟨2871, 2903, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_241 :
    m9t06l_00ba_odBoxOk 3
      ⟨2903, 2935, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_242 :
    m9t06l_00ba_odBoxOk 3
      ⟨2935, 2967, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_243 :
    m9t06l_00ba_odBoxOk 3
      ⟨2967, 2999, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_244 :
    m9t06l_00ba_odBoxOk 3
      ⟨2999, 3031, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_245 :
    m9t06l_00ba_odBoxOk 3
      ⟨3031, 3063, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_246 :
    m9t06l_00ba_odBoxOk 3
      ⟨3063, 3095, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_247 :
    m9t06l_00ba_odBoxOk 3
      ⟨3095, 3127, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_248 :
    m9t06l_00ba_odBoxOk 3
      ⟨3127, 3159, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_249 :
    m9t06l_00ba_odBoxOk 3
      ⟨3159, 3223, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_250 :
    m9t06l_00ba_odBoxOk 3
      ⟨3223, 3287, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_251 :
    m9t06l_00ba_odBoxOk 3
      ⟨3287, 3351, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_252 :
    m9t06l_00ba_odBoxOk 3
      ⟨3351, 3415, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_253 :
    m9t06l_00ba_odBoxOk 3
      ⟨3415, 3479, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_254 :
    m9t06l_00ba_odBoxOk 3
      ⟨3479, 3543, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_255 :
    m9t06l_00ba_odBoxOk 3
      ⟨3543, 3607, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_256 :
    m9t06l_00ba_odBoxOk 3
      ⟨3607, 3671, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_257 :
    m9t06l_00ba_odBoxOk 3
      ⟨3671, 3735, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_258 :
    m9t06l_00ba_odBoxOk 3
      ⟨3735, 3799, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_259 :
    m9t06l_00ba_odBoxOk 3
      ⟨3799, 3863, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_260 :
    m9t06l_00ba_odBoxOk 3
      ⟨3863, 3927, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_261 :
    m9t06l_00ba_odBoxOk 3
      ⟨3927, 3991, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_262 :
    m9t06l_00ba_odBoxOk 3
      ⟨3991, 4055, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_263 :
    m9t06l_00ba_odBoxOk 3
      ⟨4055, 4183, 256, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_264 :
    m9t06l_00ba_odBoxOk 3
      ⟨4183, 4311, 256, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_265 :
    m9t06l_00ba_odBoxOk 3
      ⟨4311, 4439, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_266 :
    m9t06l_00ba_odBoxOk 3
      ⟨4439, 4567, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_267 :
    m9t06l_00ba_odBoxOk 3
      ⟨4567, 4695, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_268 :
    m9t06l_00ba_odBoxOk 3
      ⟨4695, 4823, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_269 :
    m9t06l_00ba_odBoxOk 3
      ⟨4823, 4951, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_270 :
    m9t06l_00ba_odBoxOk 3
      ⟨4951, 5079, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_271 :
    m9t06l_00ba_odBoxOk 3
      ⟨5079, 5207, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_272 :
    m9t06l_00ba_odBoxOk 3
      ⟨5207, 5335, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_273 :
    m9t06l_00ba_odBoxOk 3
      ⟨5335, 5463, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_274 :
    m9t06l_00ba_odBoxOk 3
      ⟨5463, 5591, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_275 :
    m9t06l_00ba_odBoxOk 3
      ⟨5591, 5719, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_276 :
    m9t06l_00ba_odBoxOk 3
      ⟨5719, 5847, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_277 :
    m9t06l_00ba_odBoxOk 3
      ⟨5847, 6103, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_278 :
    m9t06l_00ba_odBoxOk 3
      ⟨6103, 6359, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_279 :
    m9t06l_00ba_odBoxOk 3
      ⟨6359, 6615, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_280 :
    m9t06l_00ba_odBoxOk 3
      ⟨6615, 6871, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_281 :
    m9t06l_00ba_odBoxOk 3
      ⟨6871, 7127, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_282 :
    m9t06l_00ba_odBoxOk 3
      ⟨7127, 7383, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_283 :
    m9t06l_00ba_odBoxOk 3
      ⟨7383, 7639, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_284 :
    m9t06l_00ba_odBoxOk 3
      ⟨7639, 7895, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_285 :
    m9t06l_00ba_odBoxOk 3
      ⟨7895, 8151, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_286 :
    m9t06l_00ba_odBoxOk 3
      ⟨8151, 8407, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_287 :
    m9t06l_00ba_odBoxOk 3
      ⟨8407, 8663, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_288 :
    m9t06l_00ba_odBoxOk 3
      ⟨8663, 8919, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_289 :
    m9t06l_00ba_odBoxOk 3
      ⟨8919, 9175, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_290 :
    m9t06l_00ba_odBoxOk 3
      ⟨9175, 9687, 256, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_291 :
    m9t06l_00ba_odBoxOk 3
      ⟨9687, 10199, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_292 :
    m9t06l_00ba_odBoxOk 3
      ⟨10199, 10711, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_293 :
    m9t06l_00ba_odBoxOk 3
      ⟨10711, 11223, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_294 :
    m9t06l_00ba_odBoxOk 3
      ⟨11223, 11735, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_295 :
    m9t06l_00ba_odBoxOk 3
      ⟨11735, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      1209 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      4 1 (m9t06l_00ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_59 <|
  hr
private theorem m9t06l_00ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      1583 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      1209 256 (m9t06l_00ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_119 <|
  hr
private theorem m9t06l_00ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      2063 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      1583 256 (m9t06l_00ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_179 <|
  hr
private theorem m9t06l_00ba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      2871 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      2063 256 (m9t06l_00ba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_239 <|
  hr
private theorem m9t06l_00ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      2871 256 m9t06l_00ba_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od3_295 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06l_00ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 3
      48 1
      4 1 m9t06l_00ba_od3_boxes = true :=
  m9t06l_00ba_od3_ok_s0 <|
  m9t06l_00ba_od3_ok_s1 <|
  m9t06l_00ba_od3_ok_s2 <|
  m9t06l_00ba_od3_ok_s3 <|
  m9t06l_00ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
