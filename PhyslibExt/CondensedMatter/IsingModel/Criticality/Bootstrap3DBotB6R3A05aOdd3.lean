/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05aCore

/-!
# Mixed Odd Chunk 3 for `[0.51735,0.517525]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r3a_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_05a_od3_0 :
    b6r3a_05a_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_1 :
    b6r3a_05a_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_2 :
    b6r3a_05a_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_3 :
    b6r3a_05a_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_4 :
    b6r3a_05a_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_5 :
    b6r3a_05a_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_6 :
    b6r3a_05a_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_7 :
    b6r3a_05a_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_8 :
    b6r3a_05a_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_9 :
    b6r3a_05a_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_10 :
    b6r3a_05a_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_11 :
    b6r3a_05a_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_12 :
    b6r3a_05a_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_13 :
    b6r3a_05a_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_14 :
    b6r3a_05a_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_15 :
    b6r3a_05a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_16 :
    b6r3a_05a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_17 :
    b6r3a_05a_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_18 :
    b6r3a_05a_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_19 :
    b6r3a_05a_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_20 :
    b6r3a_05a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_21 :
    b6r3a_05a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_22 :
    b6r3a_05a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_23 :
    b6r3a_05a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_24 :
    b6r3a_05a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_25 :
    b6r3a_05a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_26 :
    b6r3a_05a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_27 :
    b6r3a_05a_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_28 :
    b6r3a_05a_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_29 :
    b6r3a_05a_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_30 :
    b6r3a_05a_odBoxOk 3
      ⟨587, 588, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_31 :
    b6r3a_05a_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_32 :
    b6r3a_05a_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_33 :
    b6r3a_05a_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_34 :
    b6r3a_05a_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_35 :
    b6r3a_05a_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_36 :
    b6r3a_05a_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_37 :
    b6r3a_05a_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_38 :
    b6r3a_05a_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_39 :
    b6r3a_05a_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_40 :
    b6r3a_05a_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_41 :
    b6r3a_05a_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_42 :
    b6r3a_05a_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_43 :
    b6r3a_05a_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_44 :
    b6r3a_05a_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_45 :
    b6r3a_05a_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_46 :
    b6r3a_05a_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_47 :
    b6r3a_05a_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_48 :
    b6r3a_05a_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_49 :
    b6r3a_05a_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_50 :
    b6r3a_05a_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_51 :
    b6r3a_05a_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_52 :
    b6r3a_05a_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_53 :
    b6r3a_05a_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_54 :
    b6r3a_05a_odBoxOk 3
      ⟨1199, 1200, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_55 :
    b6r3a_05a_odBoxOk 3
      ⟨1200, 1201, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_56 :
    b6r3a_05a_odBoxOk 3
      ⟨1201, 1203, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_57 :
    b6r3a_05a_odBoxOk 3
      ⟨1203, 1205, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_58 :
    b6r3a_05a_odBoxOk 3
      ⟨1205, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_59 :
    b6r3a_05a_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_60 :
    b6r3a_05a_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_61 :
    b6r3a_05a_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_62 :
    b6r3a_05a_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_63 :
    b6r3a_05a_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_64 :
    b6r3a_05a_odBoxOk 3
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_65 :
    b6r3a_05a_odBoxOk 3
      ⟨1219, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_66 :
    b6r3a_05a_odBoxOk 3
      ⟨1221, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_67 :
    b6r3a_05a_odBoxOk 3
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_68 :
    b6r3a_05a_odBoxOk 3
      ⟨1225, 1229, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_69 :
    b6r3a_05a_odBoxOk 3
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_70 :
    b6r3a_05a_odBoxOk 3
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_71 :
    b6r3a_05a_odBoxOk 3
      ⟨1237, 1241, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_72 :
    b6r3a_05a_odBoxOk 3
      ⟨1241, 1245, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_73 :
    b6r3a_05a_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_74 :
    b6r3a_05a_odBoxOk 3
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_75 :
    b6r3a_05a_odBoxOk 3
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_76 :
    b6r3a_05a_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_77 :
    b6r3a_05a_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_78 :
    b6r3a_05a_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_79 :
    b6r3a_05a_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_80 :
    b6r3a_05a_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_81 :
    b6r3a_05a_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_82 :
    b6r3a_05a_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_83 :
    b6r3a_05a_odBoxOk 3
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_84 :
    b6r3a_05a_odBoxOk 3
      ⟨1289, 1293, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_85 :
    b6r3a_05a_odBoxOk 3
      ⟨1293, 1297, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_86 :
    b6r3a_05a_odBoxOk 3
      ⟨1297, 1305, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_87 :
    b6r3a_05a_odBoxOk 3
      ⟨1305, 1313, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_88 :
    b6r3a_05a_odBoxOk 3
      ⟨1313, 1321, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_89 :
    b6r3a_05a_odBoxOk 3
      ⟨1321, 1329, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_90 :
    b6r3a_05a_odBoxOk 3
      ⟨1329, 1337, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_91 :
    b6r3a_05a_odBoxOk 3
      ⟨1337, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_92 :
    b6r3a_05a_odBoxOk 3
      ⟨1345, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_93 :
    b6r3a_05a_odBoxOk 3
      ⟨1353, 1361, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_94 :
    b6r3a_05a_odBoxOk 3
      ⟨1361, 1369, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_95 :
    b6r3a_05a_odBoxOk 3
      ⟨1369, 1377, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_96 :
    b6r3a_05a_odBoxOk 3
      ⟨1377, 1385, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_97 :
    b6r3a_05a_odBoxOk 3
      ⟨1385, 1393, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_98 :
    b6r3a_05a_odBoxOk 3
      ⟨1393, 1401, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_99 :
    b6r3a_05a_odBoxOk 3
      ⟨1401, 1409, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_100 :
    b6r3a_05a_odBoxOk 3
      ⟨1409, 1417, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_101 :
    b6r3a_05a_odBoxOk 3
      ⟨1417, 1425, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_102 :
    b6r3a_05a_odBoxOk 3
      ⟨1425, 1433, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_103 :
    b6r3a_05a_odBoxOk 3
      ⟨1433, 1441, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_104 :
    b6r3a_05a_odBoxOk 3
      ⟨1441, 1449, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_105 :
    b6r3a_05a_odBoxOk 3
      ⟨1449, 1457, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_106 :
    b6r3a_05a_odBoxOk 3
      ⟨1457, 1465, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_107 :
    b6r3a_05a_odBoxOk 3
      ⟨1465, 1473, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_108 :
    b6r3a_05a_odBoxOk 3
      ⟨1473, 1481, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_109 :
    b6r3a_05a_odBoxOk 3
      ⟨1481, 1489, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_110 :
    b6r3a_05a_odBoxOk 3
      ⟨1489, 1497, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_111 :
    b6r3a_05a_odBoxOk 3
      ⟨1497, 1505, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_112 :
    b6r3a_05a_odBoxOk 3
      ⟨1505, 1513, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_113 :
    b6r3a_05a_odBoxOk 3
      ⟨1513, 1521, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_114 :
    b6r3a_05a_odBoxOk 3
      ⟨1521, 1529, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_115 :
    b6r3a_05a_odBoxOk 3
      ⟨1529, 1537, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_116 :
    b6r3a_05a_odBoxOk 3
      ⟨1537, 1545, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_117 :
    b6r3a_05a_odBoxOk 3
      ⟨1545, 1553, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_118 :
    b6r3a_05a_odBoxOk 3
      ⟨1553, 1561, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_119 :
    b6r3a_05a_odBoxOk 3
      ⟨1561, 1569, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_120 :
    b6r3a_05a_odBoxOk 3
      ⟨1569, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_121 :
    b6r3a_05a_odBoxOk 3
      ⟨1577, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_122 :
    b6r3a_05a_odBoxOk 3
      ⟨1585, 1593, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_123 :
    b6r3a_05a_odBoxOk 3
      ⟨1593, 1601, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_124 :
    b6r3a_05a_odBoxOk 3
      ⟨1601, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_125 :
    b6r3a_05a_odBoxOk 3
      ⟨1605, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_126 :
    b6r3a_05a_odBoxOk 3
      ⟨1609, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_127 :
    b6r3a_05a_odBoxOk 3
      ⟨1613, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_128 :
    b6r3a_05a_odBoxOk 3
      ⟨1617, 1621, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_129 :
    b6r3a_05a_odBoxOk 3
      ⟨1621, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_130 :
    b6r3a_05a_odBoxOk 3
      ⟨1625, 1629, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_131 :
    b6r3a_05a_odBoxOk 3
      ⟨1629, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_132 :
    b6r3a_05a_odBoxOk 3
      ⟨1633, 1637, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_133 :
    b6r3a_05a_odBoxOk 3
      ⟨1637, 1641, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_134 :
    b6r3a_05a_odBoxOk 3
      ⟨1641, 1645, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_135 :
    b6r3a_05a_odBoxOk 3
      ⟨1645, 1649, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_136 :
    b6r3a_05a_odBoxOk 3
      ⟨1649, 1653, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_137 :
    b6r3a_05a_odBoxOk 3
      ⟨1653, 1657, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_138 :
    b6r3a_05a_odBoxOk 3
      ⟨1657, 1661, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_139 :
    b6r3a_05a_odBoxOk 3
      ⟨1661, 1665, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_140 :
    b6r3a_05a_odBoxOk 3
      ⟨1665, 1669, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_141 :
    b6r3a_05a_odBoxOk 3
      ⟨1669, 1673, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_142 :
    b6r3a_05a_odBoxOk 3
      ⟨1673, 1677, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_143 :
    b6r3a_05a_odBoxOk 3
      ⟨1677, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_144 :
    b6r3a_05a_odBoxOk 3
      ⟨1681, 1685, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_145 :
    b6r3a_05a_odBoxOk 3
      ⟨1685, 1689, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_146 :
    b6r3a_05a_odBoxOk 3
      ⟨1689, 1693, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_147 :
    b6r3a_05a_odBoxOk 3
      ⟨1693, 1697, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_148 :
    b6r3a_05a_odBoxOk 3
      ⟨1697, 1701, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_149 :
    b6r3a_05a_odBoxOk 3
      ⟨1701, 1705, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_150 :
    b6r3a_05a_odBoxOk 3
      ⟨1705, 1709, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_151 :
    b6r3a_05a_odBoxOk 3
      ⟨1709, 1713, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_152 :
    b6r3a_05a_odBoxOk 3
      ⟨1713, 1717, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_153 :
    b6r3a_05a_odBoxOk 3
      ⟨1717, 1721, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_154 :
    b6r3a_05a_odBoxOk 3
      ⟨1721, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_155 :
    b6r3a_05a_odBoxOk 3
      ⟨1725, 1729, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_156 :
    b6r3a_05a_odBoxOk 3
      ⟨1729, 1733, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_157 :
    b6r3a_05a_odBoxOk 3
      ⟨1733, 1737, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_158 :
    b6r3a_05a_odBoxOk 3
      ⟨1737, 1741, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_159 :
    b6r3a_05a_odBoxOk 3
      ⟨1741, 1745, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_160 :
    b6r3a_05a_odBoxOk 3
      ⟨1745, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_161 :
    b6r3a_05a_odBoxOk 3
      ⟨1749, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_162 :
    b6r3a_05a_odBoxOk 3
      ⟨1753, 1757, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_163 :
    b6r3a_05a_odBoxOk 3
      ⟨1757, 1761, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_164 :
    b6r3a_05a_odBoxOk 3
      ⟨1761, 1765, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_165 :
    b6r3a_05a_odBoxOk 3
      ⟨1765, 1769, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_166 :
    b6r3a_05a_odBoxOk 3
      ⟨1769, 1773, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_167 :
    b6r3a_05a_odBoxOk 3
      ⟨1773, 1777, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_168 :
    b6r3a_05a_odBoxOk 3
      ⟨1777, 1781, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_169 :
    b6r3a_05a_odBoxOk 3
      ⟨1781, 1785, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_170 :
    b6r3a_05a_odBoxOk 3
      ⟨1785, 1789, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_171 :
    b6r3a_05a_odBoxOk 3
      ⟨1789, 1793, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_172 :
    b6r3a_05a_odBoxOk 3
      ⟨1793, 1797, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_173 :
    b6r3a_05a_odBoxOk 3
      ⟨1797, 1801, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_174 :
    b6r3a_05a_odBoxOk 3
      ⟨1801, 1805, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_175 :
    b6r3a_05a_odBoxOk 3
      ⟨1805, 1809, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_176 :
    b6r3a_05a_odBoxOk 3
      ⟨1809, 1813, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_177 :
    b6r3a_05a_odBoxOk 3
      ⟨1813, 1817, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_178 :
    b6r3a_05a_odBoxOk 3
      ⟨1817, 1821, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_179 :
    b6r3a_05a_odBoxOk 3
      ⟨1821, 1825, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_180 :
    b6r3a_05a_odBoxOk 3
      ⟨1825, 1829, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_181 :
    b6r3a_05a_odBoxOk 3
      ⟨1829, 1833, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_182 :
    b6r3a_05a_odBoxOk 3
      ⟨1833, 1837, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_183 :
    b6r3a_05a_odBoxOk 3
      ⟨1837, 1841, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_184 :
    b6r3a_05a_odBoxOk 3
      ⟨1841, 1845, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_185 :
    b6r3a_05a_odBoxOk 3
      ⟨1845, 1849, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_186 :
    b6r3a_05a_odBoxOk 3
      ⟨1849, 1853, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_187 :
    b6r3a_05a_odBoxOk 3
      ⟨1853, 1857, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_188 :
    b6r3a_05a_odBoxOk 3
      ⟨1857, 1861, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_189 :
    b6r3a_05a_odBoxOk 3
      ⟨1861, 1865, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_190 :
    b6r3a_05a_odBoxOk 3
      ⟨1865, 1869, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_191 :
    b6r3a_05a_odBoxOk 3
      ⟨1869, 1873, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_192 :
    b6r3a_05a_odBoxOk 3
      ⟨1873, 1877, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_193 :
    b6r3a_05a_odBoxOk 3
      ⟨1877, 1881, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_194 :
    b6r3a_05a_odBoxOk 3
      ⟨1881, 1885, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_195 :
    b6r3a_05a_odBoxOk 3
      ⟨1885, 1889, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_196 :
    b6r3a_05a_odBoxOk 3
      ⟨1889, 1893, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_197 :
    b6r3a_05a_odBoxOk 3
      ⟨1893, 1897, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_198 :
    b6r3a_05a_odBoxOk 3
      ⟨1897, 1901, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_199 :
    b6r3a_05a_odBoxOk 3
      ⟨1901, 1905, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_200 :
    b6r3a_05a_odBoxOk 3
      ⟨1905, 1909, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_201 :
    b6r3a_05a_odBoxOk 3
      ⟨1909, 1913, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_202 :
    b6r3a_05a_odBoxOk 3
      ⟨1913, 1917, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_203 :
    b6r3a_05a_odBoxOk 3
      ⟨1917, 1921, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_204 :
    b6r3a_05a_odBoxOk 3
      ⟨1921, 1925, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_205 :
    b6r3a_05a_odBoxOk 3
      ⟨1925, 1929, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_206 :
    b6r3a_05a_odBoxOk 3
      ⟨1929, 1933, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_207 :
    b6r3a_05a_odBoxOk 3
      ⟨1933, 1937, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_208 :
    b6r3a_05a_odBoxOk 3
      ⟨1937, 1941, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_209 :
    b6r3a_05a_odBoxOk 3
      ⟨1941, 1945, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_210 :
    b6r3a_05a_odBoxOk 3
      ⟨1945, 1949, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_211 :
    b6r3a_05a_odBoxOk 3
      ⟨1949, 1953, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_212 :
    b6r3a_05a_odBoxOk 3
      ⟨1953, 1957, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_213 :
    b6r3a_05a_odBoxOk 3
      ⟨1957, 1961, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_214 :
    b6r3a_05a_odBoxOk 3
      ⟨1961, 1965, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_215 :
    b6r3a_05a_odBoxOk 3
      ⟨1965, 1969, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_216 :
    b6r3a_05a_odBoxOk 3
      ⟨1969, 1973, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_217 :
    b6r3a_05a_odBoxOk 3
      ⟨1973, 1977, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_218 :
    b6r3a_05a_odBoxOk 3
      ⟨1977, 1981, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_219 :
    b6r3a_05a_odBoxOk 3
      ⟨1981, 1985, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_220 :
    b6r3a_05a_odBoxOk 3
      ⟨1985, 1989, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_221 :
    b6r3a_05a_odBoxOk 3
      ⟨1989, 1993, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_222 :
    b6r3a_05a_odBoxOk 3
      ⟨1993, 1997, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_223 :
    b6r3a_05a_odBoxOk 3
      ⟨1997, 2001, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_224 :
    b6r3a_05a_odBoxOk 3
      ⟨2001, 2005, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_225 :
    b6r3a_05a_odBoxOk 3
      ⟨2005, 2009, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_226 :
    b6r3a_05a_odBoxOk 3
      ⟨2009, 2013, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_227 :
    b6r3a_05a_odBoxOk 3
      ⟨2013, 2017, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_228 :
    b6r3a_05a_odBoxOk 3
      ⟨2017, 2021, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_229 :
    b6r3a_05a_odBoxOk 3
      ⟨2021, 2025, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_230 :
    b6r3a_05a_odBoxOk 3
      ⟨2025, 2029, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_231 :
    b6r3a_05a_odBoxOk 3
      ⟨2029, 2033, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_232 :
    b6r3a_05a_odBoxOk 3
      ⟨2033, 2037, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_233 :
    b6r3a_05a_odBoxOk 3
      ⟨2037, 2041, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_234 :
    b6r3a_05a_odBoxOk 3
      ⟨2041, 2045, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_235 :
    b6r3a_05a_odBoxOk 3
      ⟨2045, 2049, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_236 :
    b6r3a_05a_odBoxOk 3
      ⟨2049, 2053, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_237 :
    b6r3a_05a_odBoxOk 3
      ⟨2053, 2057, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_238 :
    b6r3a_05a_odBoxOk 3
      ⟨2057, 2061, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_239 :
    b6r3a_05a_odBoxOk 3
      ⟨2061, 2065, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_240 :
    b6r3a_05a_odBoxOk 3
      ⟨2065, 2069, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_241 :
    b6r3a_05a_odBoxOk 3
      ⟨2069, 2073, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_242 :
    b6r3a_05a_odBoxOk 3
      ⟨2073, 2077, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_243 :
    b6r3a_05a_odBoxOk 3
      ⟨2077, 2081, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_244 :
    b6r3a_05a_odBoxOk 3
      ⟨2081, 2085, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_245 :
    b6r3a_05a_odBoxOk 3
      ⟨2085, 2089, 256, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_246 :
    b6r3a_05a_odBoxOk 3
      ⟨2089, 2091, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_247 :
    b6r3a_05a_odBoxOk 3
      ⟨2091, 2093, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_248 :
    b6r3a_05a_odBoxOk 3
      ⟨2093, 2095, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_249 :
    b6r3a_05a_odBoxOk 3
      ⟨2095, 2097, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_250 :
    b6r3a_05a_odBoxOk 3
      ⟨2097, 2099, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_251 :
    b6r3a_05a_odBoxOk 3
      ⟨2099, 2101, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_252 :
    b6r3a_05a_odBoxOk 3
      ⟨2101, 2103, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_253 :
    b6r3a_05a_odBoxOk 3
      ⟨2103, 2105, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_254 :
    b6r3a_05a_odBoxOk 3
      ⟨2105, 2107, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_255 :
    b6r3a_05a_odBoxOk 3
      ⟨2107, 2109, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_256 :
    b6r3a_05a_odBoxOk 3
      ⟨2109, 2111, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_257 :
    b6r3a_05a_odBoxOk 3
      ⟨2111, 2113, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_258 :
    b6r3a_05a_odBoxOk 3
      ⟨2113, 2115, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_259 :
    b6r3a_05a_odBoxOk 3
      ⟨2115, 2117, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_260 :
    b6r3a_05a_odBoxOk 3
      ⟨2117, 2119, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_261 :
    b6r3a_05a_odBoxOk 3
      ⟨2119, 2121, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_262 :
    b6r3a_05a_odBoxOk 3
      ⟨2121, 2123, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_263 :
    b6r3a_05a_odBoxOk 3
      ⟨2123, 2125, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_264 :
    b6r3a_05a_odBoxOk 3
      ⟨2125, 2127, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_265 :
    b6r3a_05a_odBoxOk 3
      ⟨2127, 2129, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_266 :
    b6r3a_05a_odBoxOk 3
      ⟨2129, 2131, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_267 :
    b6r3a_05a_odBoxOk 3
      ⟨2131, 2133, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_268 :
    b6r3a_05a_odBoxOk 3
      ⟨2133, 2135, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_269 :
    b6r3a_05a_odBoxOk 3
      ⟨2135, 2137, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_270 :
    b6r3a_05a_odBoxOk 3
      ⟨2137, 2139, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_271 :
    b6r3a_05a_odBoxOk 3
      ⟨2139, 2141, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_272 :
    b6r3a_05a_odBoxOk 3
      ⟨2141, 2143, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_273 :
    b6r3a_05a_odBoxOk 3
      ⟨2143, 2145, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_274 :
    b6r3a_05a_odBoxOk 3
      ⟨2145, 2147, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_275 :
    b6r3a_05a_odBoxOk 3
      ⟨2147, 2149, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_276 :
    b6r3a_05a_odBoxOk 3
      ⟨2149, 2151, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_277 :
    b6r3a_05a_odBoxOk 3
      ⟨2151, 2153, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_278 :
    b6r3a_05a_odBoxOk 3
      ⟨2153, 2155, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_279 :
    b6r3a_05a_odBoxOk 3
      ⟨2155, 2157, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_280 :
    b6r3a_05a_odBoxOk 3
      ⟨2157, 2159, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_281 :
    b6r3a_05a_odBoxOk 3
      ⟨2159, 2161, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_282 :
    b6r3a_05a_odBoxOk 3
      ⟨2161, 2163, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_283 :
    b6r3a_05a_odBoxOk 3
      ⟨2163, 2165, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_284 :
    b6r3a_05a_odBoxOk 3
      ⟨2165, 2167, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_285 :
    b6r3a_05a_odBoxOk 3
      ⟨2167, 2169, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_286 :
    b6r3a_05a_odBoxOk 3
      ⟨2169, 2171, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_287 :
    b6r3a_05a_odBoxOk 3
      ⟨2171, 2173, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_288 :
    b6r3a_05a_odBoxOk 3
      ⟨2173, 2177, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_289 :
    b6r3a_05a_odBoxOk 3
      ⟨2177, 2181, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_290 :
    b6r3a_05a_odBoxOk 3
      ⟨2181, 2185, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_291 :
    b6r3a_05a_odBoxOk 3
      ⟨2185, 2189, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_292 :
    b6r3a_05a_odBoxOk 3
      ⟨2189, 2193, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_293 :
    b6r3a_05a_odBoxOk 3
      ⟨2193, 2197, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_294 :
    b6r3a_05a_odBoxOk 3
      ⟨2197, 2201, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_295 :
    b6r3a_05a_odBoxOk 3
      ⟨2201, 2205, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_296 :
    b6r3a_05a_odBoxOk 3
      ⟨2205, 2209, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_297 :
    b6r3a_05a_odBoxOk 3
      ⟨2209, 2213, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_298 :
    b6r3a_05a_odBoxOk 3
      ⟨2213, 2217, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_299 :
    b6r3a_05a_odBoxOk 3
      ⟨2217, 2221, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_300 :
    b6r3a_05a_odBoxOk 3
      ⟨2221, 2225, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_301 :
    b6r3a_05a_odBoxOk 3
      ⟨2225, 2229, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_302 :
    b6r3a_05a_odBoxOk 3
      ⟨2229, 2233, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_303 :
    b6r3a_05a_odBoxOk 3
      ⟨2233, 2237, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_304 :
    b6r3a_05a_odBoxOk 3
      ⟨2237, 2241, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_305 :
    b6r3a_05a_odBoxOk 3
      ⟨2241, 2245, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_306 :
    b6r3a_05a_odBoxOk 3
      ⟨2245, 2249, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_307 :
    b6r3a_05a_odBoxOk 3
      ⟨2249, 2253, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_308 :
    b6r3a_05a_odBoxOk 3
      ⟨2253, 2257, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_309 :
    b6r3a_05a_odBoxOk 3
      ⟨2257, 2261, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_310 :
    b6r3a_05a_odBoxOk 3
      ⟨2261, 2265, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_311 :
    b6r3a_05a_odBoxOk 3
      ⟨2265, 2269, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_312 :
    b6r3a_05a_odBoxOk 3
      ⟨2269, 2273, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_313 :
    b6r3a_05a_odBoxOk 3
      ⟨2273, 2277, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_314 :
    b6r3a_05a_odBoxOk 3
      ⟨2277, 2285, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_315 :
    b6r3a_05a_odBoxOk 3
      ⟨2285, 2293, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_316 :
    b6r3a_05a_odBoxOk 3
      ⟨2293, 2301, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_317 :
    b6r3a_05a_odBoxOk 3
      ⟨2301, 2309, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_318 :
    b6r3a_05a_odBoxOk 3
      ⟨2309, 2317, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_319 :
    b6r3a_05a_odBoxOk 3
      ⟨2317, 2325, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_320 :
    b6r3a_05a_odBoxOk 3
      ⟨2325, 2333, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_321 :
    b6r3a_05a_odBoxOk 3
      ⟨2333, 2341, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_322 :
    b6r3a_05a_odBoxOk 3
      ⟨2341, 2349, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_323 :
    b6r3a_05a_odBoxOk 3
      ⟨2349, 2357, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_324 :
    b6r3a_05a_odBoxOk 3
      ⟨2357, 2365, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_325 :
    b6r3a_05a_odBoxOk 3
      ⟨2365, 2373, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_326 :
    b6r3a_05a_odBoxOk 3
      ⟨2373, 2381, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_327 :
    b6r3a_05a_odBoxOk 3
      ⟨2381, 2389, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_328 :
    b6r3a_05a_odBoxOk 3
      ⟨2389, 2397, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_329 :
    b6r3a_05a_odBoxOk 3
      ⟨2397, 2405, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_330 :
    b6r3a_05a_odBoxOk 3
      ⟨2405, 2413, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_331 :
    b6r3a_05a_odBoxOk 3
      ⟨2413, 2421, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_332 :
    b6r3a_05a_odBoxOk 3
      ⟨2421, 2429, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_333 :
    b6r3a_05a_odBoxOk 3
      ⟨2429, 2437, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_334 :
    b6r3a_05a_odBoxOk 3
      ⟨2437, 2445, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_335 :
    b6r3a_05a_odBoxOk 3
      ⟨2445, 2461, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_336 :
    b6r3a_05a_odBoxOk 3
      ⟨2461, 2477, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_337 :
    b6r3a_05a_odBoxOk 3
      ⟨2477, 2493, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_338 :
    b6r3a_05a_odBoxOk 3
      ⟨2493, 2509, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_339 :
    b6r3a_05a_odBoxOk 3
      ⟨2509, 2525, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_340 :
    b6r3a_05a_odBoxOk 3
      ⟨2525, 2541, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_341 :
    b6r3a_05a_odBoxOk 3
      ⟨2541, 2557, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_342 :
    b6r3a_05a_odBoxOk 3
      ⟨2557, 2573, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_343 :
    b6r3a_05a_odBoxOk 3
      ⟨2573, 2589, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_344 :
    b6r3a_05a_odBoxOk 3
      ⟨2589, 2605, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_345 :
    b6r3a_05a_odBoxOk 3
      ⟨2605, 2621, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_346 :
    b6r3a_05a_odBoxOk 3
      ⟨2621, 2637, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_347 :
    b6r3a_05a_odBoxOk 3
      ⟨2637, 2653, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_348 :
    b6r3a_05a_odBoxOk 3
      ⟨2653, 2669, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_349 :
    b6r3a_05a_odBoxOk 3
      ⟨2669, 2685, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_350 :
    b6r3a_05a_odBoxOk 3
      ⟨2685, 2701, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_351 :
    b6r3a_05a_odBoxOk 3
      ⟨2701, 2717, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_352 :
    b6r3a_05a_odBoxOk 3
      ⟨2717, 2733, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_353 :
    b6r3a_05a_odBoxOk 3
      ⟨2733, 2749, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_354 :
    b6r3a_05a_odBoxOk 3
      ⟨2749, 2781, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_355 :
    b6r3a_05a_odBoxOk 3
      ⟨2781, 2813, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_356 :
    b6r3a_05a_odBoxOk 3
      ⟨2813, 2845, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_357 :
    b6r3a_05a_odBoxOk 3
      ⟨2845, 2877, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_358 :
    b6r3a_05a_odBoxOk 3
      ⟨2877, 2909, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_359 :
    b6r3a_05a_odBoxOk 3
      ⟨2909, 2941, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_360 :
    b6r3a_05a_odBoxOk 3
      ⟨2941, 2973, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_361 :
    b6r3a_05a_odBoxOk 3
      ⟨2973, 3005, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_362 :
    b6r3a_05a_odBoxOk 3
      ⟨3005, 3037, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_363 :
    b6r3a_05a_odBoxOk 3
      ⟨3037, 3069, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_364 :
    b6r3a_05a_odBoxOk 3
      ⟨3069, 3101, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_365 :
    b6r3a_05a_odBoxOk 3
      ⟨3101, 3133, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_366 :
    b6r3a_05a_odBoxOk 3
      ⟨3133, 3165, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_367 :
    b6r3a_05a_odBoxOk 3
      ⟨3165, 3197, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_368 :
    b6r3a_05a_odBoxOk 3
      ⟨3197, 3229, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_369 :
    b6r3a_05a_odBoxOk 3
      ⟨3229, 3261, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_370 :
    b6r3a_05a_odBoxOk 3
      ⟨3261, 3293, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_371 :
    b6r3a_05a_odBoxOk 3
      ⟨3293, 3325, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_372 :
    b6r3a_05a_odBoxOk 3
      ⟨3325, 3389, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_373 :
    b6r3a_05a_odBoxOk 3
      ⟨3389, 3453, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_374 :
    b6r3a_05a_odBoxOk 3
      ⟨3453, 3517, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_375 :
    b6r3a_05a_odBoxOk 3
      ⟨3517, 3581, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_376 :
    b6r3a_05a_odBoxOk 3
      ⟨3581, 3645, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_377 :
    b6r3a_05a_odBoxOk 3
      ⟨3645, 3709, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_378 :
    b6r3a_05a_odBoxOk 3
      ⟨3709, 3773, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_379 :
    b6r3a_05a_odBoxOk 3
      ⟨3773, 3837, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_380 :
    b6r3a_05a_odBoxOk 3
      ⟨3837, 3901, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_381 :
    b6r3a_05a_odBoxOk 3
      ⟨3901, 3965, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_382 :
    b6r3a_05a_odBoxOk 3
      ⟨3965, 4029, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_383 :
    b6r3a_05a_odBoxOk 3
      ⟨4029, 4093, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_384 :
    b6r3a_05a_odBoxOk 3
      ⟨4093, 4157, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_385 :
    b6r3a_05a_odBoxOk 3
      ⟨4157, 4221, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_386 :
    b6r3a_05a_odBoxOk 3
      ⟨4221, 4285, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_387 :
    b6r3a_05a_odBoxOk 3
      ⟨4285, 4349, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_388 :
    b6r3a_05a_odBoxOk 3
      ⟨4349, 4413, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_389 :
    b6r3a_05a_odBoxOk 3
      ⟨4413, 4541, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_390 :
    b6r3a_05a_odBoxOk 3
      ⟨4541, 4669, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_391 :
    b6r3a_05a_odBoxOk 3
      ⟨4669, 4797, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_392 :
    b6r3a_05a_odBoxOk 3
      ⟨4797, 4925, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_393 :
    b6r3a_05a_odBoxOk 3
      ⟨4925, 5053, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_394 :
    b6r3a_05a_odBoxOk 3
      ⟨5053, 5181, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_395 :
    b6r3a_05a_odBoxOk 3
      ⟨5181, 5309, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_396 :
    b6r3a_05a_odBoxOk 3
      ⟨5309, 5437, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_397 :
    b6r3a_05a_odBoxOk 3
      ⟨5437, 5565, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_398 :
    b6r3a_05a_odBoxOk 3
      ⟨5565, 5693, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_399 :
    b6r3a_05a_odBoxOk 3
      ⟨5693, 5821, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_400 :
    b6r3a_05a_odBoxOk 3
      ⟨5821, 5949, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_401 :
    b6r3a_05a_odBoxOk 3
      ⟨5949, 6077, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_402 :
    b6r3a_05a_odBoxOk 3
      ⟨6077, 6205, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_403 :
    b6r3a_05a_odBoxOk 3
      ⟨6205, 6333, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_404 :
    b6r3a_05a_odBoxOk 3
      ⟨6333, 6461, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_405 :
    b6r3a_05a_odBoxOk 3
      ⟨6461, 6589, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_406 :
    b6r3a_05a_odBoxOk 3
      ⟨6589, 6845, 256, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_407 :
    b6r3a_05a_odBoxOk 3
      ⟨6845, 7101, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_408 :
    b6r3a_05a_odBoxOk 3
      ⟨7101, 7357, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_409 :
    b6r3a_05a_odBoxOk 3
      ⟨7357, 7613, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_410 :
    b6r3a_05a_odBoxOk 3
      ⟨7613, 7869, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_411 :
    b6r3a_05a_odBoxOk 3
      ⟨7869, 8125, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_412 :
    b6r3a_05a_odBoxOk 3
      ⟨8125, 8381, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_413 :
    b6r3a_05a_odBoxOk 3
      ⟨8381, 8637, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_414 :
    b6r3a_05a_odBoxOk 3
      ⟨8637, 8893, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_415 :
    b6r3a_05a_odBoxOk 3
      ⟨8893, 9149, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_416 :
    b6r3a_05a_odBoxOk 3
      ⟨9149, 9405, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_417 :
    b6r3a_05a_odBoxOk 3
      ⟨9405, 9661, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_418 :
    b6r3a_05a_odBoxOk 3
      ⟨9661, 9917, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_419 :
    b6r3a_05a_odBoxOk 3
      ⟨9917, 10173, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_420 :
    b6r3a_05a_odBoxOk 3
      ⟨10173, 10429, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_421 :
    b6r3a_05a_odBoxOk 3
      ⟨10429, 10685, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_422 :
    b6r3a_05a_odBoxOk 3
      ⟨10685, 10941, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_423 :
    b6r3a_05a_odBoxOk 3
      ⟨10941, 11197, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_424 :
    b6r3a_05a_odBoxOk 3
      ⟨11197, 11709, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_425 :
    b6r3a_05a_odBoxOk 3
      ⟨23418, 23997, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_426 :
    b6r3a_05a_odBoxOk 3
      ⟨23997, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_05a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      1209 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      4 1 (b6r3a_05a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_59 <|
  hr
private theorem b6r3a_05a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      1569 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      1209 256 (b6r3a_05a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_119 <|
  hr
private theorem b6r3a_05a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      1825 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      1569 256 (b6r3a_05a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_179 <|
  hr
private theorem b6r3a_05a_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      2065 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      1825 256 (b6r3a_05a_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_239 <|
  hr
private theorem b6r3a_05a_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      2221 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      2065 256 (b6r3a_05a_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_299 <|
  hr
private theorem b6r3a_05a_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      2941 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      2221 256 (b6r3a_05a_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_359 <|
  hr
private theorem b6r3a_05a_od3_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      10173 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      2941 256 (b6r3a_05a_od3_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_419 <|
  hr
private theorem b6r3a_05a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      10173 256 b6r3a_05a_od3_boxes_c7 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_05a_od3_426 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_05a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_05a_pPos b6r3a_05a_pNeg b6r3a_05a_pPosCol b6r3a_05a_pNegCol
      20694 20701 55930 55940 40000 3
      48 1
      4 1 b6r3a_05a_od3_boxes = true :=
  b6r3a_05a_od3_ok_s0 <|
  b6r3a_05a_od3_ok_s1 <|
  b6r3a_05a_od3_ok_s2 <|
  b6r3a_05a_od3_ok_s3 <|
  b6r3a_05a_od3_ok_s4 <|
  b6r3a_05a_od3_ok_s5 <|
  b6r3a_05a_od3_ok_s6 <|
  b6r3a_05a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
