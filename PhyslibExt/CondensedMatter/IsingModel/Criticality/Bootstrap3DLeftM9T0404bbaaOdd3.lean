/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbaaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.516875]x[1.39,1.39025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t04_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbaa_od3_0 :
    m9t04_04bbaa_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_1 :
    m9t04_04bbaa_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_2 :
    m9t04_04bbaa_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_3 :
    m9t04_04bbaa_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_4 :
    m9t04_04bbaa_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_5 :
    m9t04_04bbaa_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_6 :
    m9t04_04bbaa_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_7 :
    m9t04_04bbaa_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_8 :
    m9t04_04bbaa_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_9 :
    m9t04_04bbaa_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_10 :
    m9t04_04bbaa_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_11 :
    m9t04_04bbaa_odBoxOk 3
      ⟨277, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_12 :
    m9t04_04bbaa_odBoxOk 3
      ⟨279, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_13 :
    m9t04_04bbaa_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_14 :
    m9t04_04bbaa_odBoxOk 3
      ⟨283, 285, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_15 :
    m9t04_04bbaa_odBoxOk 3
      ⟨285, 286, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_16 :
    m9t04_04bbaa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_17 :
    m9t04_04bbaa_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_18 :
    m9t04_04bbaa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_19 :
    m9t04_04bbaa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_20 :
    m9t04_04bbaa_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_21 :
    m9t04_04bbaa_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_22 :
    m9t04_04bbaa_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_23 :
    m9t04_04bbaa_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_24 :
    m9t04_04bbaa_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_25 :
    m9t04_04bbaa_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_26 :
    m9t04_04bbaa_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_27 :
    m9t04_04bbaa_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_28 :
    m9t04_04bbaa_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_29 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_30 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_31 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_32 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_33 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_34 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_35 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_36 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_37 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_38 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_39 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_40 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_41 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_42 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_43 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_44 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_45 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_46 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1191, 1192, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_47 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1192, 1193, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_48 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_49 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_50 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_51 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_52 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_53 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_54 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_55 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_56 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_57 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1211, 1215, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_58 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1215, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_59 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1219, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_60 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1223, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_61 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1227, 1231, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_62 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1231, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_63 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1235, 1239, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_64 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1239, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_65 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1243, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_66 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1247, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_67 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1251, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_68 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1255, 1259, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_69 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_70 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1263, 1271, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_71 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1271, 1279, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_72 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1279, 1287, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_73 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1287, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_74 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1295, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_75 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1303, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_76 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1311, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_77 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1319, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_78 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1327, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_79 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1335, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_80 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1343, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_81 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1351, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_82 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1359, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_83 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1367, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_84 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1375, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_85 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1383, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_86 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1391, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_87 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1399, 1407, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_88 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1407, 1415, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_89 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1415, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_90 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1423, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_91 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1431, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_92 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1439, 1447, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_93 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1447, 1455, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_94 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1455, 1463, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_95 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1463, 1471, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_96 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1471, 1479, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_97 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1479, 1487, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_98 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1487, 1491, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_99 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1491, 1495, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_100 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1495, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_101 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1499, 1503, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_102 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1503, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_103 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1507, 1511, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_104 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1511, 1515, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_105 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1515, 1519, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_106 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1519, 1523, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_107 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1523, 1527, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_108 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1527, 1531, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_109 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1531, 1535, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_110 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1535, 1539, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_111 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1539, 1543, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_112 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1543, 1547, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_113 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1547, 1551, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_114 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1551, 1555, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_115 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1555, 1559, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_116 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1559, 1563, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_117 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1563, 1567, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_118 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1567, 1571, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_119 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1571, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_120 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1575, 1579, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_121 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1579, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_122 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1583, 1591, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_123 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1591, 1599, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_124 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1599, 1607, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_125 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1607, 1615, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_126 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1615, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_127 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1623, 1631, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_128 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1631, 1639, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_129 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1639, 1647, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_130 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1647, 1655, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_131 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1655, 1663, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_132 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1663, 1671, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_133 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1671, 1679, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_134 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1679, 1695, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_135 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1695, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_136 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1711, 1727, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_137 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1727, 1743, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_138 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1743, 1759, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_139 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1759, 1775, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_140 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1775, 1791, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_141 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1791, 1807, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_142 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1807, 1823, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_143 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1823, 1839, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_144 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1839, 1855, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_145 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1855, 1871, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_146 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1871, 1903, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_147 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1903, 1935, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_148 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1935, 1967, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_149 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1967, 1999, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_150 :
    m9t04_04bbaa_odBoxOk 3
      ⟨1999, 2031, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_151 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2031, 2063, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_152 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2063, 2095, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_153 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2095, 2127, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_154 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2127, 2159, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_155 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2159, 2191, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_156 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2191, 2223, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_157 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2223, 2255, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_158 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2255, 2287, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_159 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2287, 2319, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_160 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2319, 2351, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_161 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2351, 2415, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_162 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2415, 2479, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_163 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2479, 2543, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_164 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2543, 2607, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_165 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2607, 2671, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_166 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2671, 2735, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_167 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2735, 2799, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_168 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2799, 2863, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_169 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2863, 2927, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_170 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2927, 2991, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_171 :
    m9t04_04bbaa_odBoxOk 3
      ⟨2991, 3055, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_172 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3055, 3119, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_173 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3119, 3183, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_174 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3183, 3247, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_175 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3247, 3311, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_176 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3311, 3375, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_177 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3375, 3439, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_178 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3439, 3567, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_179 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3567, 3695, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_180 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3695, 3823, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_181 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3823, 3951, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_182 :
    m9t04_04bbaa_odBoxOk 3
      ⟨3951, 4079, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_183 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4079, 4207, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_184 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4207, 4335, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_185 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4335, 4463, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_186 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4463, 4591, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_187 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4591, 4719, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_188 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4719, 4847, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_189 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4847, 4975, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_190 :
    m9t04_04bbaa_odBoxOk 3
      ⟨4975, 5103, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_191 :
    m9t04_04bbaa_odBoxOk 3
      ⟨5103, 5231, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_192 :
    m9t04_04bbaa_odBoxOk 3
      ⟨5231, 5359, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_193 :
    m9t04_04bbaa_odBoxOk 3
      ⟨5359, 5615, 256, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_194 :
    m9t04_04bbaa_odBoxOk 3
      ⟨5615, 5871, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_195 :
    m9t04_04bbaa_odBoxOk 3
      ⟨5871, 6127, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_196 :
    m9t04_04bbaa_odBoxOk 3
      ⟨6127, 6383, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_197 :
    m9t04_04bbaa_odBoxOk 3
      ⟨6383, 6639, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_198 :
    m9t04_04bbaa_odBoxOk 3
      ⟨6639, 6895, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_199 :
    m9t04_04bbaa_odBoxOk 3
      ⟨6895, 7151, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_200 :
    m9t04_04bbaa_odBoxOk 3
      ⟨7151, 7407, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_201 :
    m9t04_04bbaa_odBoxOk 3
      ⟨7407, 7663, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_202 :
    m9t04_04bbaa_odBoxOk 3
      ⟨7663, 7919, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_203 :
    m9t04_04bbaa_odBoxOk 3
      ⟨7919, 8175, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_204 :
    m9t04_04bbaa_odBoxOk 3
      ⟨8175, 8431, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_205 :
    m9t04_04bbaa_odBoxOk 3
      ⟨8431, 8687, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_206 :
    m9t04_04bbaa_odBoxOk 3
      ⟨8687, 9199, 256, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_207 :
    m9t04_04bbaa_odBoxOk 3
      ⟨9199, 9711, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_208 :
    m9t04_04bbaa_odBoxOk 3
      ⟨9711, 10223, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_209 :
    m9t04_04bbaa_odBoxOk 3
      ⟨10223, 10735, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_210 :
    m9t04_04bbaa_odBoxOk 3
      ⟨10735, 11247, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_211 :
    m9t04_04bbaa_odBoxOk 3
      ⟨11247, 11759, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_212 :
    m9t04_04bbaa_odBoxOk 3
      ⟨11759, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      1223 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      4 1 (m9t04_04bbaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_59 <|
  hr
private theorem m9t04_04bbaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      1575 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      1223 256 (m9t04_04bbaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_119 <|
  hr
private theorem m9t04_04bbaa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      3695 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      1575 256 (m9t04_04bbaa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_179 <|
  hr
private theorem m9t04_04bbaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      3695 256 m9t04_04bbaa_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbaa_od3_212 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbaa_pPos m9t04_04bbaa_pNeg m9t04_04bbaa_pPosCol m9t04_04bbaa_pNegCol
      4134 4135 11120 11122 8000 3
      48 1
      4 1 m9t04_04bbaa_od3_boxes = true :=
  m9t04_04bbaa_od3_ok_s0 <|
  m9t04_04bbaa_od3_ok_s1 <|
  m9t04_04bbaa_od3_ok_s2 <|
  m9t04_04bbaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
