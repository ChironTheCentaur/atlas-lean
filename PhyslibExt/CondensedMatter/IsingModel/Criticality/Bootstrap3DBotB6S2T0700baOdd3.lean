/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.518225]x[1.3955,1.396]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6s2t7_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00ba_od3_0 :
    b6s2t7_00ba_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_1 :
    b6s2t7_00ba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_2 :
    b6s2t7_00ba_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_3 :
    b6s2t7_00ba_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_4 :
    b6s2t7_00ba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_5 :
    b6s2t7_00ba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_6 :
    b6s2t7_00ba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_7 :
    b6s2t7_00ba_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_8 :
    b6s2t7_00ba_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_9 :
    b6s2t7_00ba_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_10 :
    b6s2t7_00ba_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_11 :
    b6s2t7_00ba_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_12 :
    b6s2t7_00ba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_13 :
    b6s2t7_00ba_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_14 :
    b6s2t7_00ba_odBoxOk 3
      ⟨283, 285, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_15 :
    b6s2t7_00ba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_16 :
    b6s2t7_00ba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_17 :
    b6s2t7_00ba_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_18 :
    b6s2t7_00ba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_19 :
    b6s2t7_00ba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_20 :
    b6s2t7_00ba_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_21 :
    b6s2t7_00ba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_22 :
    b6s2t7_00ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_23 :
    b6s2t7_00ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_24 :
    b6s2t7_00ba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_25 :
    b6s2t7_00ba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_26 :
    b6s2t7_00ba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_27 :
    b6s2t7_00ba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_28 :
    b6s2t7_00ba_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_29 :
    b6s2t7_00ba_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_30 :
    b6s2t7_00ba_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_31 :
    b6s2t7_00ba_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_32 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_33 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_34 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_35 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_36 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_37 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_38 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_39 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_40 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_41 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1189, 1191, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_42 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1191, 1193, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_43 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_44 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_45 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_46 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_47 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_48 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_49 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_50 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_51 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_52 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_53 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_54 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1215, 1219, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_55 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1219, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_56 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1223, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_57 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1227, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_58 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1231, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_59 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1235, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_60 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1239, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_61 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1243, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_62 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1247, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_63 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1251, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_64 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1255, 1259, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_65 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_66 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_67 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_68 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_69 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1275, 1283, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_70 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1283, 1291, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_71 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1291, 1299, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_72 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1299, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_73 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1307, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_74 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1315, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_75 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1323, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_76 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1331, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_77 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1339, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_78 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1347, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_79 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1355, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_80 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1363, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_81 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1371, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_82 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1379, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_83 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1387, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_84 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1395, 1403, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_85 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1403, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_86 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1411, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_87 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1419, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_88 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1427, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_89 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1435, 1443, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_90 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1443, 1451, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_91 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1451, 1459, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_92 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1459, 1467, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_93 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1467, 1471, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_94 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1471, 1475, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_95 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1475, 1479, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_96 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1479, 1483, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_97 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1483, 1487, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_98 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1487, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_99 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1491, 1495, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_100 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1495, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_101 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1499, 1503, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_102 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1503, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_103 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1507, 1511, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_104 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1511, 1515, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_105 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1515, 1519, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_106 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1519, 1523, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_107 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1523, 1527, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_108 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1527, 1531, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_109 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1531, 1535, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_110 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1535, 1539, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_111 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1539, 1543, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_112 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1543, 1547, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_113 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1547, 1551, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_114 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1551, 1555, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_115 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1555, 1559, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_116 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1559, 1563, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_117 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1563, 1567, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_118 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1567, 1571, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_119 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1571, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_120 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1575, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_121 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1579, 1583, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_122 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1583, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_123 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1587, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_124 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1591, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_125 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1595, 1603, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_126 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1603, 1611, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_127 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1611, 1619, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_128 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1619, 1627, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_129 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1627, 1635, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_130 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1635, 1643, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_131 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1643, 1651, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_132 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1651, 1659, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_133 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1659, 1667, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_134 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1667, 1675, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_135 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1675, 1683, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_136 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1683, 1691, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_137 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1691, 1707, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_138 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1707, 1723, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_139 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1723, 1739, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_140 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1739, 1755, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_141 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1755, 1771, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_142 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1771, 1787, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_143 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1787, 1803, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_144 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1803, 1819, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_145 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1819, 1835, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_146 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1835, 1851, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_147 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1851, 1867, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_148 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1867, 1883, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_149 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1883, 1899, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_150 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1899, 1915, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_151 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1915, 1947, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_152 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1947, 1979, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_153 :
    b6s2t7_00ba_odBoxOk 3
      ⟨1979, 2011, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_154 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2011, 2043, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_155 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2043, 2075, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_156 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2075, 2107, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_157 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2107, 2139, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_158 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2139, 2171, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_159 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2171, 2203, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_160 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2203, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_161 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2235, 2267, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_162 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2267, 2299, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_163 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2299, 2331, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_164 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2331, 2363, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_165 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2363, 2395, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_166 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2395, 2427, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_167 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2427, 2491, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_168 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2491, 2555, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_169 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2555, 2619, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_170 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2619, 2683, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_171 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2683, 2747, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_172 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2747, 2811, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_173 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2811, 2875, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_174 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2875, 2939, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_175 :
    b6s2t7_00ba_odBoxOk 3
      ⟨2939, 3003, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_176 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3003, 3067, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_177 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3067, 3131, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_178 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3131, 3195, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_179 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3195, 3259, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_180 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3259, 3323, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_181 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3323, 3387, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_182 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3387, 3451, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_183 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3451, 3579, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_184 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3579, 3707, 256, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_185 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3707, 3835, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_186 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3835, 3963, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_187 :
    b6s2t7_00ba_odBoxOk 3
      ⟨3963, 4091, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_188 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4091, 4219, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_189 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4219, 4347, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_190 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4347, 4475, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_191 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4475, 4603, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_192 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4603, 4731, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_193 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4731, 4859, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_194 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4859, 4987, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_195 :
    b6s2t7_00ba_odBoxOk 3
      ⟨4987, 5115, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_196 :
    b6s2t7_00ba_odBoxOk 3
      ⟨5115, 5243, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_197 :
    b6s2t7_00ba_odBoxOk 3
      ⟨5243, 5499, 256, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_198 :
    b6s2t7_00ba_odBoxOk 3
      ⟨5499, 5755, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_199 :
    b6s2t7_00ba_odBoxOk 3
      ⟨5755, 6011, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_200 :
    b6s2t7_00ba_odBoxOk 3
      ⟨6011, 6267, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_201 :
    b6s2t7_00ba_odBoxOk 3
      ⟨6267, 6523, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_202 :
    b6s2t7_00ba_odBoxOk 3
      ⟨6523, 6779, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_203 :
    b6s2t7_00ba_odBoxOk 3
      ⟨6779, 7035, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_204 :
    b6s2t7_00ba_odBoxOk 3
      ⟨7035, 7291, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_205 :
    b6s2t7_00ba_odBoxOk 3
      ⟨7291, 7547, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_206 :
    b6s2t7_00ba_odBoxOk 3
      ⟨7547, 7803, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_207 :
    b6s2t7_00ba_odBoxOk 3
      ⟨7803, 8059, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_208 :
    b6s2t7_00ba_odBoxOk 3
      ⟨8059, 8315, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_209 :
    b6s2t7_00ba_odBoxOk 3
      ⟨8315, 8571, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_210 :
    b6s2t7_00ba_odBoxOk 3
      ⟨8571, 9083, 256, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_211 :
    b6s2t7_00ba_odBoxOk 3
      ⟨9083, 9595, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_212 :
    b6s2t7_00ba_odBoxOk 3
      ⟨9595, 10107, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_213 :
    b6s2t7_00ba_odBoxOk 3
      ⟨10107, 10619, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_214 :
    b6s2t7_00ba_odBoxOk 3
      ⟨10619, 11131, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_215 :
    b6s2t7_00ba_odBoxOk 3
      ⟨11131, 11643, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_216 :
    b6s2t7_00ba_odBoxOk 3
      ⟨11643, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      1239 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      4 1 (b6s2t7_00ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_59 <|
  hr
private theorem b6s2t7_00ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      1575 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      1239 256 (b6s2t7_00ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_119 <|
  hr
private theorem b6s2t7_00ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      3259 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      1575 256 (b6s2t7_00ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_179 <|
  hr
private theorem b6s2t7_00ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      3259 256 b6s2t7_00ba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od3_216 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 3
      48 1
      4 1 b6s2t7_00ba_od3_boxes = true :=
  b6s2t7_00ba_od3_ok_s0 <|
  b6s2t7_00ba_od3_ok_s1 <|
  b6s2t7_00ba_od3_ok_s2 <|
  b6s2t7_00ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
