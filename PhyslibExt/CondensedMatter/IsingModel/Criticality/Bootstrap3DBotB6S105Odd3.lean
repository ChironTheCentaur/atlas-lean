/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S105Core

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.5184]x[1.3925,1.393]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6s1_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_05_od3_0 :
    b6s1_05_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_1 :
    b6s1_05_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_2 :
    b6s1_05_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_3 :
    b6s1_05_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_4 :
    b6s1_05_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_5 :
    b6s1_05_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_6 :
    b6s1_05_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_7 :
    b6s1_05_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_8 :
    b6s1_05_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_9 :
    b6s1_05_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_10 :
    b6s1_05_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_11 :
    b6s1_05_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_12 :
    b6s1_05_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_13 :
    b6s1_05_odBoxOk 3
      ⟨281, 283, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_14 :
    b6s1_05_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_15 :
    b6s1_05_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_16 :
    b6s1_05_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_17 :
    b6s1_05_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_18 :
    b6s1_05_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_19 :
    b6s1_05_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_20 :
    b6s1_05_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_21 :
    b6s1_05_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_22 :
    b6s1_05_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_23 :
    b6s1_05_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_24 :
    b6s1_05_odBoxOk 3
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_25 :
    b6s1_05_odBoxOk 3
      ⟨582, 583, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_26 :
    b6s1_05_odBoxOk 3
      ⟨583, 584, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_27 :
    b6s1_05_odBoxOk 3
      ⟨1168, 1169, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_28 :
    b6s1_05_odBoxOk 3
      ⟨1169, 1170, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_29 :
    b6s1_05_odBoxOk 3
      ⟨1170, 1171, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_30 :
    b6s1_05_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_31 :
    b6s1_05_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_32 :
    b6s1_05_odBoxOk 3
      ⟨1173, 1174, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_33 :
    b6s1_05_odBoxOk 3
      ⟨1174, 1175, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_34 :
    b6s1_05_odBoxOk 3
      ⟨1175, 1176, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_35 :
    b6s1_05_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_36 :
    b6s1_05_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_37 :
    b6s1_05_odBoxOk 3
      ⟨1178, 1179, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_38 :
    b6s1_05_odBoxOk 3
      ⟨1179, 1180, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_39 :
    b6s1_05_odBoxOk 3
      ⟨1180, 1181, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_40 :
    b6s1_05_odBoxOk 3
      ⟨1181, 1182, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_41 :
    b6s1_05_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_42 :
    b6s1_05_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_43 :
    b6s1_05_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_44 :
    b6s1_05_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_45 :
    b6s1_05_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_46 :
    b6s1_05_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_47 :
    b6s1_05_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_48 :
    b6s1_05_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_49 :
    b6s1_05_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_50 :
    b6s1_05_odBoxOk 3
      ⟨1191, 1193, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_51 :
    b6s1_05_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_52 :
    b6s1_05_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_53 :
    b6s1_05_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_54 :
    b6s1_05_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_55 :
    b6s1_05_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_56 :
    b6s1_05_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_57 :
    b6s1_05_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_58 :
    b6s1_05_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_59 :
    b6s1_05_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_60 :
    b6s1_05_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_61 :
    b6s1_05_odBoxOk 3
      ⟨1213, 1217, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_62 :
    b6s1_05_odBoxOk 3
      ⟨1217, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_63 :
    b6s1_05_odBoxOk 3
      ⟨1221, 1225, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_64 :
    b6s1_05_odBoxOk 3
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_65 :
    b6s1_05_odBoxOk 3
      ⟨1229, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_66 :
    b6s1_05_odBoxOk 3
      ⟨1233, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_67 :
    b6s1_05_odBoxOk 3
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_68 :
    b6s1_05_odBoxOk 3
      ⟨1241, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_69 :
    b6s1_05_odBoxOk 3
      ⟨1245, 1249, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_70 :
    b6s1_05_odBoxOk 3
      ⟨1249, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_71 :
    b6s1_05_odBoxOk 3
      ⟨1253, 1257, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_72 :
    b6s1_05_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_73 :
    b6s1_05_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_74 :
    b6s1_05_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_75 :
    b6s1_05_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_76 :
    b6s1_05_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_77 :
    b6s1_05_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_78 :
    b6s1_05_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_79 :
    b6s1_05_odBoxOk 3
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_80 :
    b6s1_05_odBoxOk 3
      ⟨1289, 1297, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_81 :
    b6s1_05_odBoxOk 3
      ⟨1297, 1305, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_82 :
    b6s1_05_odBoxOk 3
      ⟨1305, 1313, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_83 :
    b6s1_05_odBoxOk 3
      ⟨1313, 1321, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_84 :
    b6s1_05_odBoxOk 3
      ⟨1321, 1329, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_85 :
    b6s1_05_odBoxOk 3
      ⟨1329, 1337, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_86 :
    b6s1_05_odBoxOk 3
      ⟨1337, 1345, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_87 :
    b6s1_05_odBoxOk 3
      ⟨1345, 1353, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_88 :
    b6s1_05_odBoxOk 3
      ⟨1353, 1361, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_89 :
    b6s1_05_odBoxOk 3
      ⟨1361, 1369, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_90 :
    b6s1_05_odBoxOk 3
      ⟨1369, 1373, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_91 :
    b6s1_05_odBoxOk 3
      ⟨1373, 1377, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_92 :
    b6s1_05_odBoxOk 3
      ⟨1377, 1381, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_93 :
    b6s1_05_odBoxOk 3
      ⟨1381, 1385, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_94 :
    b6s1_05_odBoxOk 3
      ⟨1385, 1389, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_95 :
    b6s1_05_odBoxOk 3
      ⟨1389, 1393, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_96 :
    b6s1_05_odBoxOk 3
      ⟨1393, 1397, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_97 :
    b6s1_05_odBoxOk 3
      ⟨1397, 1401, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_98 :
    b6s1_05_odBoxOk 3
      ⟨1401, 1405, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_99 :
    b6s1_05_odBoxOk 3
      ⟨1405, 1409, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_100 :
    b6s1_05_odBoxOk 3
      ⟨1409, 1413, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_101 :
    b6s1_05_odBoxOk 3
      ⟨1413, 1417, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_102 :
    b6s1_05_odBoxOk 3
      ⟨1417, 1421, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_103 :
    b6s1_05_odBoxOk 3
      ⟨1421, 1425, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_104 :
    b6s1_05_odBoxOk 3
      ⟨1425, 1429, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_105 :
    b6s1_05_odBoxOk 3
      ⟨1429, 1433, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_106 :
    b6s1_05_odBoxOk 3
      ⟨1433, 1437, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_107 :
    b6s1_05_odBoxOk 3
      ⟨1437, 1441, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_108 :
    b6s1_05_odBoxOk 3
      ⟨1441, 1445, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_109 :
    b6s1_05_odBoxOk 3
      ⟨1445, 1449, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_110 :
    b6s1_05_odBoxOk 3
      ⟨1449, 1453, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_111 :
    b6s1_05_odBoxOk 3
      ⟨1453, 1457, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_112 :
    b6s1_05_odBoxOk 3
      ⟨1457, 1461, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_113 :
    b6s1_05_odBoxOk 3
      ⟨1461, 1465, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_114 :
    b6s1_05_odBoxOk 3
      ⟨1465, 1469, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_115 :
    b6s1_05_odBoxOk 3
      ⟨1469, 1473, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_116 :
    b6s1_05_odBoxOk 3
      ⟨1473, 1477, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_117 :
    b6s1_05_odBoxOk 3
      ⟨1477, 1481, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_118 :
    b6s1_05_odBoxOk 3
      ⟨1481, 1485, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_119 :
    b6s1_05_odBoxOk 3
      ⟨1485, 1489, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_120 :
    b6s1_05_odBoxOk 3
      ⟨1489, 1493, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_121 :
    b6s1_05_odBoxOk 3
      ⟨1493, 1497, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_122 :
    b6s1_05_odBoxOk 3
      ⟨1497, 1501, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_123 :
    b6s1_05_odBoxOk 3
      ⟨1501, 1505, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_124 :
    b6s1_05_odBoxOk 3
      ⟨1505, 1509, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_125 :
    b6s1_05_odBoxOk 3
      ⟨1509, 1517, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_126 :
    b6s1_05_odBoxOk 3
      ⟨1517, 1525, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_127 :
    b6s1_05_odBoxOk 3
      ⟨1525, 1533, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_128 :
    b6s1_05_odBoxOk 3
      ⟨1533, 1541, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_129 :
    b6s1_05_odBoxOk 3
      ⟨1541, 1549, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_130 :
    b6s1_05_odBoxOk 3
      ⟨1549, 1557, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_131 :
    b6s1_05_odBoxOk 3
      ⟨1557, 1565, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_132 :
    b6s1_05_odBoxOk 3
      ⟨1565, 1573, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_133 :
    b6s1_05_odBoxOk 3
      ⟨1573, 1581, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_134 :
    b6s1_05_odBoxOk 3
      ⟨1581, 1589, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_135 :
    b6s1_05_odBoxOk 3
      ⟨1589, 1597, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_136 :
    b6s1_05_odBoxOk 3
      ⟨1597, 1605, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_137 :
    b6s1_05_odBoxOk 3
      ⟨1605, 1621, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_138 :
    b6s1_05_odBoxOk 3
      ⟨1621, 1637, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_139 :
    b6s1_05_odBoxOk 3
      ⟨1637, 1653, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_140 :
    b6s1_05_odBoxOk 3
      ⟨1653, 1669, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_141 :
    b6s1_05_odBoxOk 3
      ⟨1669, 1685, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_142 :
    b6s1_05_odBoxOk 3
      ⟨1685, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_143 :
    b6s1_05_odBoxOk 3
      ⟨1701, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_144 :
    b6s1_05_odBoxOk 3
      ⟨1717, 1733, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_145 :
    b6s1_05_odBoxOk 3
      ⟨1733, 1749, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_146 :
    b6s1_05_odBoxOk 3
      ⟨1749, 1765, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_147 :
    b6s1_05_odBoxOk 3
      ⟨1765, 1781, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_148 :
    b6s1_05_odBoxOk 3
      ⟨1781, 1797, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_149 :
    b6s1_05_odBoxOk 3
      ⟨1797, 1813, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_150 :
    b6s1_05_odBoxOk 3
      ⟨1813, 1845, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_151 :
    b6s1_05_odBoxOk 3
      ⟨1845, 1877, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_152 :
    b6s1_05_odBoxOk 3
      ⟨1877, 1909, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_153 :
    b6s1_05_odBoxOk 3
      ⟨1909, 1941, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_154 :
    b6s1_05_odBoxOk 3
      ⟨1941, 1973, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_155 :
    b6s1_05_odBoxOk 3
      ⟨1973, 2005, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_156 :
    b6s1_05_odBoxOk 3
      ⟨2005, 2037, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_157 :
    b6s1_05_odBoxOk 3
      ⟨2037, 2069, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_158 :
    b6s1_05_odBoxOk 3
      ⟨2069, 2101, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_159 :
    b6s1_05_odBoxOk 3
      ⟨2101, 2133, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_160 :
    b6s1_05_odBoxOk 3
      ⟨2133, 2165, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_161 :
    b6s1_05_odBoxOk 3
      ⟨2165, 2197, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_162 :
    b6s1_05_odBoxOk 3
      ⟨2197, 2229, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_163 :
    b6s1_05_odBoxOk 3
      ⟨2229, 2261, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_164 :
    b6s1_05_odBoxOk 3
      ⟨2261, 2293, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_165 :
    b6s1_05_odBoxOk 3
      ⟨2293, 2325, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_166 :
    b6s1_05_odBoxOk 3
      ⟨2325, 2389, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_167 :
    b6s1_05_odBoxOk 3
      ⟨2389, 2453, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_168 :
    b6s1_05_odBoxOk 3
      ⟨2453, 2517, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_169 :
    b6s1_05_odBoxOk 3
      ⟨2517, 2581, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_170 :
    b6s1_05_odBoxOk 3
      ⟨2581, 2645, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_171 :
    b6s1_05_odBoxOk 3
      ⟨2645, 2709, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_172 :
    b6s1_05_odBoxOk 3
      ⟨2709, 2773, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_173 :
    b6s1_05_odBoxOk 3
      ⟨2773, 2837, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_174 :
    b6s1_05_odBoxOk 3
      ⟨2837, 2901, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_175 :
    b6s1_05_odBoxOk 3
      ⟨2901, 2965, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_176 :
    b6s1_05_odBoxOk 3
      ⟨2965, 3029, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_177 :
    b6s1_05_odBoxOk 3
      ⟨3029, 3093, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_178 :
    b6s1_05_odBoxOk 3
      ⟨3093, 3157, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_179 :
    b6s1_05_odBoxOk 3
      ⟨3157, 3221, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_180 :
    b6s1_05_odBoxOk 3
      ⟨3221, 3285, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_181 :
    b6s1_05_odBoxOk 3
      ⟨3285, 3349, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_182 :
    b6s1_05_odBoxOk 3
      ⟨3349, 3413, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_183 :
    b6s1_05_odBoxOk 3
      ⟨3413, 3541, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_184 :
    b6s1_05_odBoxOk 3
      ⟨3541, 3669, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_185 :
    b6s1_05_odBoxOk 3
      ⟨3669, 3797, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_186 :
    b6s1_05_odBoxOk 3
      ⟨3797, 3925, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_187 :
    b6s1_05_odBoxOk 3
      ⟨3925, 4053, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_188 :
    b6s1_05_odBoxOk 3
      ⟨4053, 4181, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_189 :
    b6s1_05_odBoxOk 3
      ⟨4181, 4309, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_190 :
    b6s1_05_odBoxOk 3
      ⟨4309, 4437, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_191 :
    b6s1_05_odBoxOk 3
      ⟨4437, 4565, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_192 :
    b6s1_05_odBoxOk 3
      ⟨4565, 4693, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_193 :
    b6s1_05_odBoxOk 3
      ⟨4693, 4821, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_194 :
    b6s1_05_odBoxOk 3
      ⟨4821, 4949, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_195 :
    b6s1_05_odBoxOk 3
      ⟨4949, 5205, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_196 :
    b6s1_05_odBoxOk 3
      ⟨5205, 5461, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_197 :
    b6s1_05_odBoxOk 3
      ⟨5461, 5717, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_198 :
    b6s1_05_odBoxOk 3
      ⟨5717, 5973, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_199 :
    b6s1_05_odBoxOk 3
      ⟨5973, 6229, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_200 :
    b6s1_05_odBoxOk 3
      ⟨6229, 6485, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_201 :
    b6s1_05_odBoxOk 3
      ⟨6485, 6741, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_202 :
    b6s1_05_odBoxOk 3
      ⟨6741, 6997, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_203 :
    b6s1_05_odBoxOk 3
      ⟨6997, 7253, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_204 :
    b6s1_05_odBoxOk 3
      ⟨7253, 7509, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_205 :
    b6s1_05_odBoxOk 3
      ⟨7509, 8021, 256, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_206 :
    b6s1_05_odBoxOk 3
      ⟨8021, 8533, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_207 :
    b6s1_05_odBoxOk 3
      ⟨8533, 9045, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_208 :
    b6s1_05_odBoxOk 3
      ⟨9045, 9557, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_209 :
    b6s1_05_odBoxOk 3
      ⟨9557, 10069, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_210 :
    b6s1_05_odBoxOk 3
      ⟨10069, 10581, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_211 :
    b6s1_05_odBoxOk 3
      ⟨10581, 11093, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_212 :
    b6s1_05_odBoxOk 3
      ⟨11093, 11605, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_213 :
    b6s1_05_odBoxOk 3
      ⟨11605, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_05_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      1211 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      4 1 (b6s1_05_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_59 <|
  hr
private theorem b6s1_05_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      1489 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      1211 256 (b6s1_05_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_119 <|
  hr
private theorem b6s1_05_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      3221 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      1489 256 (b6s1_05_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_179 <|
  hr
private theorem b6s1_05_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      3221 256 b6s1_05_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_05_od3_213 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_05_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_05_pPos b6s1_05_pNeg b6s1_05_pPosCol b6s1_05_pNegCol
      5177 5184 13925 13930 10000 3
      48 1
      4 1 b6s1_05_od3_boxes = true :=
  b6s1_05_od3_ok_s0 <|
  b6s1_05_od3_ok_s1 <|
  b6s1_05_od3_ok_s2 <|
  b6s1_05_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
