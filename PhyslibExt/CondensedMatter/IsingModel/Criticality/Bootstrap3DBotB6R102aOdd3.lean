/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102aCore

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.51805]x[1.3965,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r1_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02a_od3_0 :
    b6r1_02a_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_1 :
    b6r1_02a_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_2 :
    b6r1_02a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_3 :
    b6r1_02a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_4 :
    b6r1_02a_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_5 :
    b6r1_02a_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_6 :
    b6r1_02a_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_7 :
    b6r1_02a_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_8 :
    b6r1_02a_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_9 :
    b6r1_02a_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_10 :
    b6r1_02a_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_11 :
    b6r1_02a_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_12 :
    b6r1_02a_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_13 :
    b6r1_02a_odBoxOk 3
      ⟨141, 142, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_14 :
    b6r1_02a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_15 :
    b6r1_02a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_16 :
    b6r1_02a_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_17 :
    b6r1_02a_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_18 :
    b6r1_02a_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_19 :
    b6r1_02a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_20 :
    b6r1_02a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_21 :
    b6r1_02a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_22 :
    b6r1_02a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_23 :
    b6r1_02a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_24 :
    b6r1_02a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_25 :
    b6r1_02a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_26 :
    b6r1_02a_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_27 :
    b6r1_02a_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_28 :
    b6r1_02a_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_29 :
    b6r1_02a_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_30 :
    b6r1_02a_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_31 :
    b6r1_02a_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_32 :
    b6r1_02a_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_33 :
    b6r1_02a_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_34 :
    b6r1_02a_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_35 :
    b6r1_02a_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_36 :
    b6r1_02a_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_37 :
    b6r1_02a_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_38 :
    b6r1_02a_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_39 :
    b6r1_02a_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_40 :
    b6r1_02a_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_41 :
    b6r1_02a_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_42 :
    b6r1_02a_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_43 :
    b6r1_02a_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_44 :
    b6r1_02a_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_45 :
    b6r1_02a_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_46 :
    b6r1_02a_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_47 :
    b6r1_02a_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_48 :
    b6r1_02a_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_49 :
    b6r1_02a_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_50 :
    b6r1_02a_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_51 :
    b6r1_02a_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_52 :
    b6r1_02a_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_53 :
    b6r1_02a_odBoxOk 3
      ⟨1199, 1201, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_54 :
    b6r1_02a_odBoxOk 3
      ⟨1201, 1203, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_55 :
    b6r1_02a_odBoxOk 3
      ⟨1203, 1205, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_56 :
    b6r1_02a_odBoxOk 3
      ⟨1205, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_57 :
    b6r1_02a_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_58 :
    b6r1_02a_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_59 :
    b6r1_02a_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_60 :
    b6r1_02a_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_61 :
    b6r1_02a_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_62 :
    b6r1_02a_odBoxOk 3
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_63 :
    b6r1_02a_odBoxOk 3
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_64 :
    b6r1_02a_odBoxOk 3
      ⟨1221, 1225, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_65 :
    b6r1_02a_odBoxOk 3
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_66 :
    b6r1_02a_odBoxOk 3
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_67 :
    b6r1_02a_odBoxOk 3
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_68 :
    b6r1_02a_odBoxOk 3
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_69 :
    b6r1_02a_odBoxOk 3
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_70 :
    b6r1_02a_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_71 :
    b6r1_02a_odBoxOk 3
      ⟨1249, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_72 :
    b6r1_02a_odBoxOk 3
      ⟨1253, 1257, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_73 :
    b6r1_02a_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_74 :
    b6r1_02a_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_75 :
    b6r1_02a_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_76 :
    b6r1_02a_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_77 :
    b6r1_02a_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_78 :
    b6r1_02a_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_79 :
    b6r1_02a_odBoxOk 3
      ⟨1281, 1289, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_80 :
    b6r1_02a_odBoxOk 3
      ⟨1289, 1297, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_81 :
    b6r1_02a_odBoxOk 3
      ⟨1297, 1305, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_82 :
    b6r1_02a_odBoxOk 3
      ⟨1305, 1313, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_83 :
    b6r1_02a_odBoxOk 3
      ⟨1313, 1321, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_84 :
    b6r1_02a_odBoxOk 3
      ⟨1321, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_85 :
    b6r1_02a_odBoxOk 3
      ⟨1329, 1337, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_86 :
    b6r1_02a_odBoxOk 3
      ⟨1337, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_87 :
    b6r1_02a_odBoxOk 3
      ⟨1345, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_88 :
    b6r1_02a_odBoxOk 3
      ⟨1353, 1361, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_89 :
    b6r1_02a_odBoxOk 3
      ⟨1361, 1369, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_90 :
    b6r1_02a_odBoxOk 3
      ⟨1369, 1377, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_91 :
    b6r1_02a_odBoxOk 3
      ⟨1377, 1385, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_92 :
    b6r1_02a_odBoxOk 3
      ⟨1385, 1393, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_93 :
    b6r1_02a_odBoxOk 3
      ⟨1393, 1401, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_94 :
    b6r1_02a_odBoxOk 3
      ⟨1401, 1409, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_95 :
    b6r1_02a_odBoxOk 3
      ⟨1409, 1417, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_96 :
    b6r1_02a_odBoxOk 3
      ⟨1417, 1425, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_97 :
    b6r1_02a_odBoxOk 3
      ⟨1425, 1433, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_98 :
    b6r1_02a_odBoxOk 3
      ⟨1433, 1441, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_99 :
    b6r1_02a_odBoxOk 3
      ⟨1441, 1449, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_100 :
    b6r1_02a_odBoxOk 3
      ⟨1449, 1457, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_101 :
    b6r1_02a_odBoxOk 3
      ⟨1457, 1465, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_102 :
    b6r1_02a_odBoxOk 3
      ⟨1465, 1473, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_103 :
    b6r1_02a_odBoxOk 3
      ⟨1473, 1481, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_104 :
    b6r1_02a_odBoxOk 3
      ⟨1481, 1489, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_105 :
    b6r1_02a_odBoxOk 3
      ⟨1489, 1497, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_106 :
    b6r1_02a_odBoxOk 3
      ⟨1497, 1505, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_107 :
    b6r1_02a_odBoxOk 3
      ⟨1505, 1513, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_108 :
    b6r1_02a_odBoxOk 3
      ⟨1513, 1521, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_109 :
    b6r1_02a_odBoxOk 3
      ⟨1521, 1529, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_110 :
    b6r1_02a_odBoxOk 3
      ⟨1529, 1537, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_111 :
    b6r1_02a_odBoxOk 3
      ⟨1537, 1545, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_112 :
    b6r1_02a_odBoxOk 3
      ⟨1545, 1553, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_113 :
    b6r1_02a_odBoxOk 3
      ⟨1553, 1561, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_114 :
    b6r1_02a_odBoxOk 3
      ⟨1561, 1569, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_115 :
    b6r1_02a_odBoxOk 3
      ⟨1569, 1577, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_116 :
    b6r1_02a_odBoxOk 3
      ⟨1577, 1585, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_117 :
    b6r1_02a_odBoxOk 3
      ⟨1585, 1593, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_118 :
    b6r1_02a_odBoxOk 3
      ⟨1593, 1601, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_119 :
    b6r1_02a_odBoxOk 3
      ⟨1601, 1609, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_120 :
    b6r1_02a_odBoxOk 3
      ⟨1609, 1617, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_121 :
    b6r1_02a_odBoxOk 3
      ⟨1617, 1625, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_122 :
    b6r1_02a_odBoxOk 3
      ⟨1625, 1633, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_123 :
    b6r1_02a_odBoxOk 3
      ⟨1633, 1641, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_124 :
    b6r1_02a_odBoxOk 3
      ⟨1641, 1649, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_125 :
    b6r1_02a_odBoxOk 3
      ⟨1649, 1657, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_126 :
    b6r1_02a_odBoxOk 3
      ⟨1657, 1665, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_127 :
    b6r1_02a_odBoxOk 3
      ⟨1665, 1669, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_128 :
    b6r1_02a_odBoxOk 3
      ⟨1669, 1673, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_129 :
    b6r1_02a_odBoxOk 3
      ⟨1673, 1677, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_130 :
    b6r1_02a_odBoxOk 3
      ⟨1677, 1681, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_131 :
    b6r1_02a_odBoxOk 3
      ⟨1681, 1685, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_132 :
    b6r1_02a_odBoxOk 3
      ⟨1685, 1689, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_133 :
    b6r1_02a_odBoxOk 3
      ⟨1689, 1693, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_134 :
    b6r1_02a_odBoxOk 3
      ⟨1693, 1697, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_135 :
    b6r1_02a_odBoxOk 3
      ⟨1697, 1701, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_136 :
    b6r1_02a_odBoxOk 3
      ⟨1701, 1705, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_137 :
    b6r1_02a_odBoxOk 3
      ⟨1705, 1709, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_138 :
    b6r1_02a_odBoxOk 3
      ⟨1709, 1713, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_139 :
    b6r1_02a_odBoxOk 3
      ⟨1713, 1717, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_140 :
    b6r1_02a_odBoxOk 3
      ⟨1717, 1721, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_141 :
    b6r1_02a_odBoxOk 3
      ⟨1721, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_142 :
    b6r1_02a_odBoxOk 3
      ⟨1725, 1729, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_143 :
    b6r1_02a_odBoxOk 3
      ⟨1729, 1733, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_144 :
    b6r1_02a_odBoxOk 3
      ⟨1733, 1737, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_145 :
    b6r1_02a_odBoxOk 3
      ⟨1737, 1741, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_146 :
    b6r1_02a_odBoxOk 3
      ⟨1741, 1745, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_147 :
    b6r1_02a_odBoxOk 3
      ⟨1745, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_148 :
    b6r1_02a_odBoxOk 3
      ⟨1749, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_149 :
    b6r1_02a_odBoxOk 3
      ⟨1753, 1757, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_150 :
    b6r1_02a_odBoxOk 3
      ⟨1757, 1761, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_151 :
    b6r1_02a_odBoxOk 3
      ⟨1761, 1765, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_152 :
    b6r1_02a_odBoxOk 3
      ⟨1765, 1769, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_153 :
    b6r1_02a_odBoxOk 3
      ⟨1769, 1773, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_154 :
    b6r1_02a_odBoxOk 3
      ⟨1773, 1777, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_155 :
    b6r1_02a_odBoxOk 3
      ⟨1777, 1781, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_156 :
    b6r1_02a_odBoxOk 3
      ⟨1781, 1785, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_157 :
    b6r1_02a_odBoxOk 3
      ⟨1785, 1787, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_158 :
    b6r1_02a_odBoxOk 3
      ⟨1787, 1789, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_159 :
    b6r1_02a_odBoxOk 3
      ⟨1789, 1791, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_160 :
    b6r1_02a_odBoxOk 3
      ⟨1791, 1793, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_161 :
    b6r1_02a_odBoxOk 3
      ⟨1793, 1795, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_162 :
    b6r1_02a_odBoxOk 3
      ⟨1795, 1797, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_163 :
    b6r1_02a_odBoxOk 3
      ⟨1797, 1799, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_164 :
    b6r1_02a_odBoxOk 3
      ⟨1799, 1801, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_165 :
    b6r1_02a_odBoxOk 3
      ⟨1801, 1803, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_166 :
    b6r1_02a_odBoxOk 3
      ⟨1803, 1805, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_167 :
    b6r1_02a_odBoxOk 3
      ⟨1805, 1807, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_168 :
    b6r1_02a_odBoxOk 3
      ⟨1807, 1809, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_169 :
    b6r1_02a_odBoxOk 3
      ⟨1809, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_170 :
    b6r1_02a_odBoxOk 3
      ⟨1811, 1813, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_171 :
    b6r1_02a_odBoxOk 3
      ⟨1813, 1815, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_172 :
    b6r1_02a_odBoxOk 3
      ⟨1815, 1817, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_173 :
    b6r1_02a_odBoxOk 3
      ⟨1817, 1819, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_174 :
    b6r1_02a_odBoxOk 3
      ⟨1819, 1821, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_175 :
    b6r1_02a_odBoxOk 3
      ⟨1821, 1823, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_176 :
    b6r1_02a_odBoxOk 3
      ⟨1823, 1825, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_177 :
    b6r1_02a_odBoxOk 3
      ⟨1825, 1827, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_178 :
    b6r1_02a_odBoxOk 3
      ⟨1827, 1829, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_179 :
    b6r1_02a_odBoxOk 3
      ⟨1829, 1831, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_180 :
    b6r1_02a_odBoxOk 3
      ⟨1831, 1833, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_181 :
    b6r1_02a_odBoxOk 3
      ⟨1833, 1835, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_182 :
    b6r1_02a_odBoxOk 3
      ⟨1835, 1837, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_183 :
    b6r1_02a_odBoxOk 3
      ⟨1837, 1839, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_184 :
    b6r1_02a_odBoxOk 3
      ⟨1839, 1841, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_185 :
    b6r1_02a_odBoxOk 3
      ⟨1841, 1843, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_186 :
    b6r1_02a_odBoxOk 3
      ⟨1843, 1845, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_187 :
    b6r1_02a_odBoxOk 3
      ⟨1845, 1847, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_188 :
    b6r1_02a_odBoxOk 3
      ⟨1847, 1849, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_189 :
    b6r1_02a_odBoxOk 3
      ⟨1849, 1851, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_190 :
    b6r1_02a_odBoxOk 3
      ⟨1851, 1853, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_191 :
    b6r1_02a_odBoxOk 3
      ⟨1853, 1855, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_192 :
    b6r1_02a_odBoxOk 3
      ⟨1855, 1857, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_193 :
    b6r1_02a_odBoxOk 3
      ⟨1857, 1859, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_194 :
    b6r1_02a_odBoxOk 3
      ⟨1859, 1863, 256, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_195 :
    b6r1_02a_odBoxOk 3
      ⟨1863, 1867, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_196 :
    b6r1_02a_odBoxOk 3
      ⟨1867, 1871, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_197 :
    b6r1_02a_odBoxOk 3
      ⟨1871, 1875, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_198 :
    b6r1_02a_odBoxOk 3
      ⟨1875, 1879, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_199 :
    b6r1_02a_odBoxOk 3
      ⟨1879, 1883, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_200 :
    b6r1_02a_odBoxOk 3
      ⟨1883, 1887, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_201 :
    b6r1_02a_odBoxOk 3
      ⟨1887, 1891, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_202 :
    b6r1_02a_odBoxOk 3
      ⟨1891, 1895, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_203 :
    b6r1_02a_odBoxOk 3
      ⟨1895, 1899, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_204 :
    b6r1_02a_odBoxOk 3
      ⟨1899, 1903, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_205 :
    b6r1_02a_odBoxOk 3
      ⟨1903, 1907, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_206 :
    b6r1_02a_odBoxOk 3
      ⟨1907, 1911, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_207 :
    b6r1_02a_odBoxOk 3
      ⟨1911, 1915, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_208 :
    b6r1_02a_odBoxOk 3
      ⟨1915, 1919, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_209 :
    b6r1_02a_odBoxOk 3
      ⟨1919, 1923, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_210 :
    b6r1_02a_odBoxOk 3
      ⟨1923, 1927, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_211 :
    b6r1_02a_odBoxOk 3
      ⟨1927, 1931, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_212 :
    b6r1_02a_odBoxOk 3
      ⟨1931, 1935, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_213 :
    b6r1_02a_odBoxOk 3
      ⟨1935, 1939, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_214 :
    b6r1_02a_odBoxOk 3
      ⟨1939, 1943, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_215 :
    b6r1_02a_odBoxOk 3
      ⟨1943, 1947, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_216 :
    b6r1_02a_odBoxOk 3
      ⟨1947, 1951, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_217 :
    b6r1_02a_odBoxOk 3
      ⟨1951, 1955, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_218 :
    b6r1_02a_odBoxOk 3
      ⟨1955, 1959, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_219 :
    b6r1_02a_odBoxOk 3
      ⟨1959, 1963, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_220 :
    b6r1_02a_odBoxOk 3
      ⟨1963, 1967, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_221 :
    b6r1_02a_odBoxOk 3
      ⟨1967, 1971, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_222 :
    b6r1_02a_odBoxOk 3
      ⟨1971, 1979, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_223 :
    b6r1_02a_odBoxOk 3
      ⟨1979, 1987, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_224 :
    b6r1_02a_odBoxOk 3
      ⟨1987, 1995, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_225 :
    b6r1_02a_odBoxOk 3
      ⟨1995, 2003, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_226 :
    b6r1_02a_odBoxOk 3
      ⟨2003, 2011, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_227 :
    b6r1_02a_odBoxOk 3
      ⟨2011, 2019, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_228 :
    b6r1_02a_odBoxOk 3
      ⟨2019, 2027, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_229 :
    b6r1_02a_odBoxOk 3
      ⟨2027, 2035, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_230 :
    b6r1_02a_odBoxOk 3
      ⟨2035, 2043, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_231 :
    b6r1_02a_odBoxOk 3
      ⟨2043, 2051, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_232 :
    b6r1_02a_odBoxOk 3
      ⟨2051, 2059, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_233 :
    b6r1_02a_odBoxOk 3
      ⟨2059, 2067, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_234 :
    b6r1_02a_odBoxOk 3
      ⟨2067, 2075, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_235 :
    b6r1_02a_odBoxOk 3
      ⟨2075, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_236 :
    b6r1_02a_odBoxOk 3
      ⟨2083, 2091, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_237 :
    b6r1_02a_odBoxOk 3
      ⟨2091, 2099, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_238 :
    b6r1_02a_odBoxOk 3
      ⟨2099, 2107, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_239 :
    b6r1_02a_odBoxOk 3
      ⟨2107, 2115, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_240 :
    b6r1_02a_odBoxOk 3
      ⟨2115, 2123, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_241 :
    b6r1_02a_odBoxOk 3
      ⟨2123, 2131, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_242 :
    b6r1_02a_odBoxOk 3
      ⟨2131, 2139, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_243 :
    b6r1_02a_odBoxOk 3
      ⟨2139, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_244 :
    b6r1_02a_odBoxOk 3
      ⟨2147, 2155, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_245 :
    b6r1_02a_odBoxOk 3
      ⟨2155, 2163, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_246 :
    b6r1_02a_odBoxOk 3
      ⟨2163, 2171, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_247 :
    b6r1_02a_odBoxOk 3
      ⟨2171, 2179, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_248 :
    b6r1_02a_odBoxOk 3
      ⟨2179, 2187, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_249 :
    b6r1_02a_odBoxOk 3
      ⟨2187, 2195, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_250 :
    b6r1_02a_odBoxOk 3
      ⟨2195, 2211, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_251 :
    b6r1_02a_odBoxOk 3
      ⟨2211, 2227, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_252 :
    b6r1_02a_odBoxOk 3
      ⟨2227, 2243, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_253 :
    b6r1_02a_odBoxOk 3
      ⟨2243, 2259, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_254 :
    b6r1_02a_odBoxOk 3
      ⟨2259, 2275, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_255 :
    b6r1_02a_odBoxOk 3
      ⟨2275, 2291, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_256 :
    b6r1_02a_odBoxOk 3
      ⟨2291, 2307, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_257 :
    b6r1_02a_odBoxOk 3
      ⟨2307, 2323, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_258 :
    b6r1_02a_odBoxOk 3
      ⟨2323, 2339, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_259 :
    b6r1_02a_odBoxOk 3
      ⟨2339, 2355, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_260 :
    b6r1_02a_odBoxOk 3
      ⟨2355, 2371, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_261 :
    b6r1_02a_odBoxOk 3
      ⟨2371, 2387, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_262 :
    b6r1_02a_odBoxOk 3
      ⟨2387, 2403, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_263 :
    b6r1_02a_odBoxOk 3
      ⟨2403, 2419, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_264 :
    b6r1_02a_odBoxOk 3
      ⟨2419, 2435, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_265 :
    b6r1_02a_odBoxOk 3
      ⟨2435, 2451, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_266 :
    b6r1_02a_odBoxOk 3
      ⟨2451, 2467, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_267 :
    b6r1_02a_odBoxOk 3
      ⟨2467, 2483, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_268 :
    b6r1_02a_odBoxOk 3
      ⟨2483, 2499, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_269 :
    b6r1_02a_odBoxOk 3
      ⟨2499, 2515, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_270 :
    b6r1_02a_odBoxOk 3
      ⟨2515, 2531, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_271 :
    b6r1_02a_odBoxOk 3
      ⟨2531, 2547, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_272 :
    b6r1_02a_odBoxOk 3
      ⟨2547, 2563, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_273 :
    b6r1_02a_odBoxOk 3
      ⟨2563, 2595, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_274 :
    b6r1_02a_odBoxOk 3
      ⟨2595, 2627, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_275 :
    b6r1_02a_odBoxOk 3
      ⟨2627, 2659, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_276 :
    b6r1_02a_odBoxOk 3
      ⟨2659, 2691, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_277 :
    b6r1_02a_odBoxOk 3
      ⟨2691, 2723, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_278 :
    b6r1_02a_odBoxOk 3
      ⟨2723, 2755, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_279 :
    b6r1_02a_odBoxOk 3
      ⟨2755, 2787, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_280 :
    b6r1_02a_odBoxOk 3
      ⟨2787, 2819, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_281 :
    b6r1_02a_odBoxOk 3
      ⟨2819, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_282 :
    b6r1_02a_odBoxOk 3
      ⟨2851, 2883, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_283 :
    b6r1_02a_odBoxOk 3
      ⟨2883, 2915, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_284 :
    b6r1_02a_odBoxOk 3
      ⟨2915, 2947, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_285 :
    b6r1_02a_odBoxOk 3
      ⟨2947, 2979, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_286 :
    b6r1_02a_odBoxOk 3
      ⟨2979, 3011, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_287 :
    b6r1_02a_odBoxOk 3
      ⟨3011, 3043, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_288 :
    b6r1_02a_odBoxOk 3
      ⟨3043, 3075, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_289 :
    b6r1_02a_odBoxOk 3
      ⟨3075, 3107, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_290 :
    b6r1_02a_odBoxOk 3
      ⟨3107, 3139, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_291 :
    b6r1_02a_odBoxOk 3
      ⟨3139, 3171, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_292 :
    b6r1_02a_odBoxOk 3
      ⟨3171, 3235, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_293 :
    b6r1_02a_odBoxOk 3
      ⟨3235, 3299, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_294 :
    b6r1_02a_odBoxOk 3
      ⟨3299, 3363, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_295 :
    b6r1_02a_odBoxOk 3
      ⟨3363, 3427, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_296 :
    b6r1_02a_odBoxOk 3
      ⟨3427, 3491, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_297 :
    b6r1_02a_odBoxOk 3
      ⟨3491, 3555, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_298 :
    b6r1_02a_odBoxOk 3
      ⟨3555, 3619, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_299 :
    b6r1_02a_odBoxOk 3
      ⟨3619, 3683, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_300 :
    b6r1_02a_odBoxOk 3
      ⟨3683, 3747, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_301 :
    b6r1_02a_odBoxOk 3
      ⟨3747, 3811, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_302 :
    b6r1_02a_odBoxOk 3
      ⟨3811, 3875, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_303 :
    b6r1_02a_odBoxOk 3
      ⟨3875, 3939, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_304 :
    b6r1_02a_odBoxOk 3
      ⟨3939, 4003, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_305 :
    b6r1_02a_odBoxOk 3
      ⟨4003, 4067, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_306 :
    b6r1_02a_odBoxOk 3
      ⟨4067, 4131, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_307 :
    b6r1_02a_odBoxOk 3
      ⟨4131, 4195, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_308 :
    b6r1_02a_odBoxOk 3
      ⟨4195, 4259, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_309 :
    b6r1_02a_odBoxOk 3
      ⟨4259, 4387, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_310 :
    b6r1_02a_odBoxOk 3
      ⟨4387, 4515, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_311 :
    b6r1_02a_odBoxOk 3
      ⟨4515, 4643, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_312 :
    b6r1_02a_odBoxOk 3
      ⟨4643, 4771, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_313 :
    b6r1_02a_odBoxOk 3
      ⟨4771, 4899, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_314 :
    b6r1_02a_odBoxOk 3
      ⟨4899, 5027, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_315 :
    b6r1_02a_odBoxOk 3
      ⟨5027, 5155, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_316 :
    b6r1_02a_odBoxOk 3
      ⟨5155, 5283, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_317 :
    b6r1_02a_odBoxOk 3
      ⟨5283, 5411, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_318 :
    b6r1_02a_odBoxOk 3
      ⟨5411, 5539, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_319 :
    b6r1_02a_odBoxOk 3
      ⟨5539, 5667, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_320 :
    b6r1_02a_odBoxOk 3
      ⟨5667, 5795, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_321 :
    b6r1_02a_odBoxOk 3
      ⟨5795, 5923, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_322 :
    b6r1_02a_odBoxOk 3
      ⟨5923, 6051, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_323 :
    b6r1_02a_odBoxOk 3
      ⟨6051, 6179, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_324 :
    b6r1_02a_odBoxOk 3
      ⟨6179, 6307, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_325 :
    b6r1_02a_odBoxOk 3
      ⟨6307, 6435, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_326 :
    b6r1_02a_odBoxOk 3
      ⟨6435, 6563, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_327 :
    b6r1_02a_odBoxOk 3
      ⟨6563, 6819, 256, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_328 :
    b6r1_02a_odBoxOk 3
      ⟨6819, 7075, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_329 :
    b6r1_02a_odBoxOk 3
      ⟨7075, 7331, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_330 :
    b6r1_02a_odBoxOk 3
      ⟨7331, 7587, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_331 :
    b6r1_02a_odBoxOk 3
      ⟨7587, 7843, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_332 :
    b6r1_02a_odBoxOk 3
      ⟨7843, 8099, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_333 :
    b6r1_02a_odBoxOk 3
      ⟨8099, 8355, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_334 :
    b6r1_02a_odBoxOk 3
      ⟨8355, 8611, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_335 :
    b6r1_02a_odBoxOk 3
      ⟨8611, 8867, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_336 :
    b6r1_02a_odBoxOk 3
      ⟨8867, 9123, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_337 :
    b6r1_02a_odBoxOk 3
      ⟨9123, 9379, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_338 :
    b6r1_02a_odBoxOk 3
      ⟨9379, 9635, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_339 :
    b6r1_02a_odBoxOk 3
      ⟨9635, 9891, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_340 :
    b6r1_02a_odBoxOk 3
      ⟨9891, 10147, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_341 :
    b6r1_02a_odBoxOk 3
      ⟨10147, 10403, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_342 :
    b6r1_02a_odBoxOk 3
      ⟨10403, 10659, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_343 :
    b6r1_02a_odBoxOk 3
      ⟨10659, 10915, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_344 :
    b6r1_02a_odBoxOk 3
      ⟨10915, 11171, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_345 :
    b6r1_02a_odBoxOk 3
      ⟨11171, 11427, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_346 :
    b6r1_02a_odBoxOk 3
      ⟨11427, 11939, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_347 :
    b6r1_02a_odBoxOk 3
      ⟨11939, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      1213 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      4 1 (b6r1_02a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_59 <|
  hr
private theorem b6r1_02a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      1609 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      1213 256 (b6r1_02a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_119 <|
  hr
private theorem b6r1_02a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      1831 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      1609 256 (b6r1_02a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_179 <|
  hr
private theorem b6r1_02a_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      2115 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      1831 256 (b6r1_02a_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_239 <|
  hr
private theorem b6r1_02a_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      3683 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      2115 256 (b6r1_02a_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_299 <|
  hr
private theorem b6r1_02a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      3683 256 b6r1_02a_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02a_od3_347 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02a_pPos b6r1_02a_pNeg b6r1_02a_pPosCol b6r1_02a_pNegCol
      10354 10361 27930 27940 20000 3
      48 1
      4 1 b6r1_02a_od3_boxes = true :=
  b6r1_02a_od3_ok_s0 <|
  b6r1_02a_od3_ok_s1 <|
  b6r1_02a_od3_ok_s2 <|
  b6r1_02a_od3_ok_s3 <|
  b6r1_02a_od3_ok_s4 <|
  b6r1_02a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
