/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbaaCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.518312]x[1.3935,1.39375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6p1d_00bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbaa_od3_0 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_1 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_2 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_3 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_4 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_5 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_6 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_7 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_8 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_9 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_10 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_11 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_12 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_13 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_14 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_15 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_16 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_17 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_18 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_19 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_20 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_21 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_22 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_23 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_24 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_25 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_26 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_27 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_28 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_29 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_30 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_31 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_32 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_33 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_34 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_35 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_36 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_37 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_38 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_39 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_40 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_41 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_42 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_43 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_44 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_45 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_46 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_47 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1189, 1190, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_48 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_49 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1191, 1193, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_50 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1193, 1195, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_51 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_52 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_53 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_54 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_55 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_56 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_57 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_58 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_59 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1211, 1215, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_60 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1215, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_61 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1219, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_62 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1223, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_63 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1227, 1231, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_64 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1231, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_65 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1235, 1239, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_66 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1239, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_67 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1243, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_68 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1247, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_69 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1251, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_70 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1255, 1259, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_71 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_72 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_73 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_74 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1271, 1279, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_75 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1279, 1287, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_76 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1287, 1295, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_77 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1295, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_78 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1303, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_79 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1311, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_80 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1319, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_81 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1327, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_82 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1335, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_83 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1343, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_84 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1351, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_85 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1359, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_86 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1367, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_87 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1375, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_88 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1383, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_89 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1391, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_90 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1399, 1407, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_91 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1407, 1415, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_92 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1415, 1423, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_93 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1423, 1431, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_94 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1431, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_95 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1435, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_96 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1439, 1443, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_97 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1443, 1447, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_98 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1447, 1451, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_99 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1451, 1455, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_100 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1455, 1459, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_101 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1459, 1463, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_102 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1463, 1467, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_103 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1467, 1471, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_104 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1471, 1475, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_105 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1475, 1479, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_106 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1479, 1483, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_107 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1483, 1487, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_108 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1487, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_109 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1491, 1495, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_110 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1495, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_111 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1499, 1503, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_112 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1503, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_113 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1507, 1511, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_114 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1511, 1515, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_115 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1515, 1519, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_116 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1519, 1523, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_117 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1523, 1527, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_118 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1527, 1531, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_119 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1531, 1535, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_120 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1535, 1539, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_121 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1539, 1543, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_122 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1543, 1551, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_123 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1551, 1559, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_124 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1559, 1567, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_125 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1567, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_126 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1575, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_127 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1583, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_128 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1591, 1599, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_129 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1599, 1607, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_130 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1607, 1615, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_131 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1615, 1623, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_132 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1623, 1631, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_133 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1631, 1639, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_134 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1639, 1655, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_135 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1655, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_136 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1671, 1687, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_137 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1687, 1703, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_138 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1703, 1719, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_139 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1719, 1735, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_140 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1735, 1751, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_141 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1751, 1767, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_142 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1767, 1783, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_143 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1783, 1799, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_144 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1799, 1815, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_145 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1815, 1831, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_146 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1831, 1847, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_147 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1847, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_148 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1879, 1911, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_149 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1911, 1943, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_150 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1943, 1975, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_151 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨1975, 2007, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_152 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2007, 2039, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_153 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2039, 2071, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_154 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2071, 2103, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_155 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2103, 2135, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_156 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2135, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_157 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2167, 2199, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_158 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2199, 2231, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_159 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2231, 2263, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_160 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2263, 2295, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_161 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2295, 2327, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_162 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2327, 2359, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_163 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2359, 2423, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_164 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2423, 2487, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_165 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2487, 2551, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_166 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2551, 2615, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_167 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2615, 2679, 256, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_168 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2679, 2743, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_169 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2743, 2807, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_170 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2807, 2871, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_171 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2871, 2935, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_172 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2935, 2999, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_173 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨2999, 3063, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_174 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3063, 3127, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_175 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3127, 3191, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_176 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3191, 3255, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_177 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3255, 3319, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_178 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3319, 3383, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_179 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3383, 3511, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_180 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3511, 3639, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_181 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3639, 3767, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_182 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3767, 3895, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_183 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨3895, 4023, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_184 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4023, 4151, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_185 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4151, 4279, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_186 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4279, 4407, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_187 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4407, 4535, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_188 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4535, 4663, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_189 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4663, 4791, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_190 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4791, 4919, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_191 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨4919, 5175, 256, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_192 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨5175, 5431, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_193 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨5431, 5687, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_194 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨5687, 5943, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_195 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨5943, 6199, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_196 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨6199, 6455, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_197 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨6455, 6711, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_198 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨6711, 6967, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_199 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨6967, 7223, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_200 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨7223, 7479, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_201 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨7479, 7991, 256, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_202 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨7991, 8503, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_203 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨8503, 9015, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_204 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨9015, 9527, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_205 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨9527, 10039, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_206 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨10039, 10551, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_207 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨10551, 11063, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_208 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨11063, 11575, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_209 :
    b6p1d_00bbaa_odBoxOk 3
      ⟨11575, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      1215 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      4 1 (b6p1d_00bbaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_59 <|
  hr
private theorem b6p1d_00bbaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      1535 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      1215 256 (b6p1d_00bbaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_119 <|
  hr
private theorem b6p1d_00bbaa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      3511 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      1535 256 (b6p1d_00bbaa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_179 <|
  hr
private theorem b6p1d_00bbaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      3511 256 b6p1d_00bbaa_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbaa_od3_209 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbaa_pPos b6p1d_00bbaa_pNeg b6p1d_00bbaa_pPosCol b6p1d_00bbaa_pNegCol
      41458 41465 111480 111500 80000 3
      48 1
      4 1 b6p1d_00bbaa_od3_boxes = true :=
  b6p1d_00bbaa_od3_ok_s0 <|
  b6p1d_00bbaa_od3_ok_s1 <|
  b6p1d_00bbaa_od3_ok_s2 <|
  b6p1d_00bbaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
