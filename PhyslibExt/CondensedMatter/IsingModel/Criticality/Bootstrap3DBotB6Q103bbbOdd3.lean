/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.5184]x[1.39625,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6q1_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bbb_od3_0 :
    b6q1_03bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_1 :
    b6q1_03bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_2 :
    b6q1_03bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_3 :
    b6q1_03bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_4 :
    b6q1_03bbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_5 :
    b6q1_03bbb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_6 :
    b6q1_03bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_7 :
    b6q1_03bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_8 :
    b6q1_03bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_9 :
    b6q1_03bbb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_10 :
    b6q1_03bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_11 :
    b6q1_03bbb_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_12 :
    b6q1_03bbb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_13 :
    b6q1_03bbb_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_14 :
    b6q1_03bbb_odBoxOk 3
      ⟨142, 143, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_15 :
    b6q1_03bbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_16 :
    b6q1_03bbb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_17 :
    b6q1_03bbb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_18 :
    b6q1_03bbb_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_19 :
    b6q1_03bbb_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_20 :
    b6q1_03bbb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_21 :
    b6q1_03bbb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_22 :
    b6q1_03bbb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_23 :
    b6q1_03bbb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_24 :
    b6q1_03bbb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_25 :
    b6q1_03bbb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_26 :
    b6q1_03bbb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_27 :
    b6q1_03bbb_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_28 :
    b6q1_03bbb_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_29 :
    b6q1_03bbb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_30 :
    b6q1_03bbb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_31 :
    b6q1_03bbb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_32 :
    b6q1_03bbb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_33 :
    b6q1_03bbb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_34 :
    b6q1_03bbb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_35 :
    b6q1_03bbb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_36 :
    b6q1_03bbb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_37 :
    b6q1_03bbb_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_38 :
    b6q1_03bbb_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_39 :
    b6q1_03bbb_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_40 :
    b6q1_03bbb_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_41 :
    b6q1_03bbb_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_42 :
    b6q1_03bbb_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_43 :
    b6q1_03bbb_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_44 :
    b6q1_03bbb_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_45 :
    b6q1_03bbb_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_46 :
    b6q1_03bbb_odBoxOk 3
      ⟨1193, 1194, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_47 :
    b6q1_03bbb_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_48 :
    b6q1_03bbb_odBoxOk 3
      ⟨1195, 1196, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_49 :
    b6q1_03bbb_odBoxOk 3
      ⟨1196, 1197, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_50 :
    b6q1_03bbb_odBoxOk 3
      ⟨1197, 1199, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_51 :
    b6q1_03bbb_odBoxOk 3
      ⟨1199, 1201, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_52 :
    b6q1_03bbb_odBoxOk 3
      ⟨1201, 1203, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_53 :
    b6q1_03bbb_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_54 :
    b6q1_03bbb_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_55 :
    b6q1_03bbb_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_56 :
    b6q1_03bbb_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_57 :
    b6q1_03bbb_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_58 :
    b6q1_03bbb_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_59 :
    b6q1_03bbb_odBoxOk 3
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_60 :
    b6q1_03bbb_odBoxOk 3
      ⟨1217, 1221, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_61 :
    b6q1_03bbb_odBoxOk 3
      ⟨1221, 1225, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_62 :
    b6q1_03bbb_odBoxOk 3
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_63 :
    b6q1_03bbb_odBoxOk 3
      ⟨1229, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_64 :
    b6q1_03bbb_odBoxOk 3
      ⟨1233, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_65 :
    b6q1_03bbb_odBoxOk 3
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_66 :
    b6q1_03bbb_odBoxOk 3
      ⟨1241, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_67 :
    b6q1_03bbb_odBoxOk 3
      ⟨1245, 1249, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_68 :
    b6q1_03bbb_odBoxOk 3
      ⟨1249, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_69 :
    b6q1_03bbb_odBoxOk 3
      ⟨1253, 1257, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_70 :
    b6q1_03bbb_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_71 :
    b6q1_03bbb_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_72 :
    b6q1_03bbb_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_73 :
    b6q1_03bbb_odBoxOk 3
      ⟨1269, 1277, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_74 :
    b6q1_03bbb_odBoxOk 3
      ⟨1277, 1285, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_75 :
    b6q1_03bbb_odBoxOk 3
      ⟨1285, 1293, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_76 :
    b6q1_03bbb_odBoxOk 3
      ⟨1293, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_77 :
    b6q1_03bbb_odBoxOk 3
      ⟨1301, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_78 :
    b6q1_03bbb_odBoxOk 3
      ⟨1309, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_79 :
    b6q1_03bbb_odBoxOk 3
      ⟨1317, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_80 :
    b6q1_03bbb_odBoxOk 3
      ⟨1325, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_81 :
    b6q1_03bbb_odBoxOk 3
      ⟨1333, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_82 :
    b6q1_03bbb_odBoxOk 3
      ⟨1341, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_83 :
    b6q1_03bbb_odBoxOk 3
      ⟨1349, 1357, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_84 :
    b6q1_03bbb_odBoxOk 3
      ⟨1357, 1365, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_85 :
    b6q1_03bbb_odBoxOk 3
      ⟨1365, 1373, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_86 :
    b6q1_03bbb_odBoxOk 3
      ⟨1373, 1381, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_87 :
    b6q1_03bbb_odBoxOk 3
      ⟨1381, 1389, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_88 :
    b6q1_03bbb_odBoxOk 3
      ⟨1389, 1397, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_89 :
    b6q1_03bbb_odBoxOk 3
      ⟨1397, 1405, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_90 :
    b6q1_03bbb_odBoxOk 3
      ⟨1405, 1413, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_91 :
    b6q1_03bbb_odBoxOk 3
      ⟨1413, 1421, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_92 :
    b6q1_03bbb_odBoxOk 3
      ⟨1421, 1429, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_93 :
    b6q1_03bbb_odBoxOk 3
      ⟨1429, 1437, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_94 :
    b6q1_03bbb_odBoxOk 3
      ⟨1437, 1445, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_95 :
    b6q1_03bbb_odBoxOk 3
      ⟨1445, 1453, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_96 :
    b6q1_03bbb_odBoxOk 3
      ⟨1453, 1461, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_97 :
    b6q1_03bbb_odBoxOk 3
      ⟨1461, 1469, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_98 :
    b6q1_03bbb_odBoxOk 3
      ⟨1469, 1477, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_99 :
    b6q1_03bbb_odBoxOk 3
      ⟨1477, 1485, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_100 :
    b6q1_03bbb_odBoxOk 3
      ⟨1485, 1493, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_101 :
    b6q1_03bbb_odBoxOk 3
      ⟨1493, 1501, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_102 :
    b6q1_03bbb_odBoxOk 3
      ⟨1501, 1509, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_103 :
    b6q1_03bbb_odBoxOk 3
      ⟨1509, 1517, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_104 :
    b6q1_03bbb_odBoxOk 3
      ⟨1517, 1525, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_105 :
    b6q1_03bbb_odBoxOk 3
      ⟨1525, 1529, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_106 :
    b6q1_03bbb_odBoxOk 3
      ⟨1529, 1533, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_107 :
    b6q1_03bbb_odBoxOk 3
      ⟨1533, 1537, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_108 :
    b6q1_03bbb_odBoxOk 3
      ⟨1537, 1541, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_109 :
    b6q1_03bbb_odBoxOk 3
      ⟨1541, 1545, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_110 :
    b6q1_03bbb_odBoxOk 3
      ⟨1545, 1549, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_111 :
    b6q1_03bbb_odBoxOk 3
      ⟨1549, 1553, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_112 :
    b6q1_03bbb_odBoxOk 3
      ⟨1553, 1557, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_113 :
    b6q1_03bbb_odBoxOk 3
      ⟨1557, 1561, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_114 :
    b6q1_03bbb_odBoxOk 3
      ⟨1561, 1565, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_115 :
    b6q1_03bbb_odBoxOk 3
      ⟨1565, 1569, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_116 :
    b6q1_03bbb_odBoxOk 3
      ⟨1569, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_117 :
    b6q1_03bbb_odBoxOk 3
      ⟨1573, 1577, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_118 :
    b6q1_03bbb_odBoxOk 3
      ⟨1577, 1581, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_119 :
    b6q1_03bbb_odBoxOk 3
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_120 :
    b6q1_03bbb_odBoxOk 3
      ⟨1585, 1589, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_121 :
    b6q1_03bbb_odBoxOk 3
      ⟨1589, 1593, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_122 :
    b6q1_03bbb_odBoxOk 3
      ⟨1593, 1597, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_123 :
    b6q1_03bbb_odBoxOk 3
      ⟨1597, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_124 :
    b6q1_03bbb_odBoxOk 3
      ⟨1601, 1605, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_125 :
    b6q1_03bbb_odBoxOk 3
      ⟨1605, 1609, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_126 :
    b6q1_03bbb_odBoxOk 3
      ⟨1609, 1613, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_127 :
    b6q1_03bbb_odBoxOk 3
      ⟨1613, 1617, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_128 :
    b6q1_03bbb_odBoxOk 3
      ⟨1617, 1621, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_129 :
    b6q1_03bbb_odBoxOk 3
      ⟨1621, 1625, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_130 :
    b6q1_03bbb_odBoxOk 3
      ⟨1625, 1629, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_131 :
    b6q1_03bbb_odBoxOk 3
      ⟨1629, 1633, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_132 :
    b6q1_03bbb_odBoxOk 3
      ⟨1633, 1637, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_133 :
    b6q1_03bbb_odBoxOk 3
      ⟨1637, 1641, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_134 :
    b6q1_03bbb_odBoxOk 3
      ⟨1641, 1645, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_135 :
    b6q1_03bbb_odBoxOk 3
      ⟨1645, 1649, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_136 :
    b6q1_03bbb_odBoxOk 3
      ⟨1649, 1653, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_137 :
    b6q1_03bbb_odBoxOk 3
      ⟨1653, 1661, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_138 :
    b6q1_03bbb_odBoxOk 3
      ⟨1661, 1669, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_139 :
    b6q1_03bbb_odBoxOk 3
      ⟨1669, 1677, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_140 :
    b6q1_03bbb_odBoxOk 3
      ⟨1677, 1685, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_141 :
    b6q1_03bbb_odBoxOk 3
      ⟨1685, 1693, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_142 :
    b6q1_03bbb_odBoxOk 3
      ⟨1693, 1701, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_143 :
    b6q1_03bbb_odBoxOk 3
      ⟨1701, 1709, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_144 :
    b6q1_03bbb_odBoxOk 3
      ⟨1709, 1717, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_145 :
    b6q1_03bbb_odBoxOk 3
      ⟨1717, 1725, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_146 :
    b6q1_03bbb_odBoxOk 3
      ⟨1725, 1733, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_147 :
    b6q1_03bbb_odBoxOk 3
      ⟨1733, 1741, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_148 :
    b6q1_03bbb_odBoxOk 3
      ⟨1741, 1749, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_149 :
    b6q1_03bbb_odBoxOk 3
      ⟨1749, 1757, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_150 :
    b6q1_03bbb_odBoxOk 3
      ⟨1757, 1773, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_151 :
    b6q1_03bbb_odBoxOk 3
      ⟨1773, 1789, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_152 :
    b6q1_03bbb_odBoxOk 3
      ⟨1789, 1805, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_153 :
    b6q1_03bbb_odBoxOk 3
      ⟨1805, 1821, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_154 :
    b6q1_03bbb_odBoxOk 3
      ⟨1821, 1837, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_155 :
    b6q1_03bbb_odBoxOk 3
      ⟨1837, 1853, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_156 :
    b6q1_03bbb_odBoxOk 3
      ⟨1853, 1869, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_157 :
    b6q1_03bbb_odBoxOk 3
      ⟨1869, 1885, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_158 :
    b6q1_03bbb_odBoxOk 3
      ⟨1885, 1901, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_159 :
    b6q1_03bbb_odBoxOk 3
      ⟨1901, 1917, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_160 :
    b6q1_03bbb_odBoxOk 3
      ⟨1917, 1933, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_161 :
    b6q1_03bbb_odBoxOk 3
      ⟨1933, 1949, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_162 :
    b6q1_03bbb_odBoxOk 3
      ⟨1949, 1965, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_163 :
    b6q1_03bbb_odBoxOk 3
      ⟨1965, 1981, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_164 :
    b6q1_03bbb_odBoxOk 3
      ⟨1981, 2013, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_165 :
    b6q1_03bbb_odBoxOk 3
      ⟨2013, 2045, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_166 :
    b6q1_03bbb_odBoxOk 3
      ⟨2045, 2077, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_167 :
    b6q1_03bbb_odBoxOk 3
      ⟨2077, 2109, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_168 :
    b6q1_03bbb_odBoxOk 3
      ⟨2109, 2141, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_169 :
    b6q1_03bbb_odBoxOk 3
      ⟨2141, 2173, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_170 :
    b6q1_03bbb_odBoxOk 3
      ⟨2173, 2205, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_171 :
    b6q1_03bbb_odBoxOk 3
      ⟨2205, 2237, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_172 :
    b6q1_03bbb_odBoxOk 3
      ⟨2237, 2269, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_173 :
    b6q1_03bbb_odBoxOk 3
      ⟨2269, 2301, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_174 :
    b6q1_03bbb_odBoxOk 3
      ⟨2301, 2333, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_175 :
    b6q1_03bbb_odBoxOk 3
      ⟨2333, 2365, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_176 :
    b6q1_03bbb_odBoxOk 3
      ⟨2365, 2397, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_177 :
    b6q1_03bbb_odBoxOk 3
      ⟨2397, 2429, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_178 :
    b6q1_03bbb_odBoxOk 3
      ⟨2429, 2461, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_179 :
    b6q1_03bbb_odBoxOk 3
      ⟨2461, 2493, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_180 :
    b6q1_03bbb_odBoxOk 3
      ⟨2493, 2557, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_181 :
    b6q1_03bbb_odBoxOk 3
      ⟨2557, 2621, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_182 :
    b6q1_03bbb_odBoxOk 3
      ⟨2621, 2685, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_183 :
    b6q1_03bbb_odBoxOk 3
      ⟨2685, 2749, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_184 :
    b6q1_03bbb_odBoxOk 3
      ⟨2749, 2813, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_185 :
    b6q1_03bbb_odBoxOk 3
      ⟨2813, 2877, 256, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_186 :
    b6q1_03bbb_odBoxOk 3
      ⟨2877, 2941, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_187 :
    b6q1_03bbb_odBoxOk 3
      ⟨2941, 3005, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_188 :
    b6q1_03bbb_odBoxOk 3
      ⟨3005, 3069, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_189 :
    b6q1_03bbb_odBoxOk 3
      ⟨3069, 3133, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_190 :
    b6q1_03bbb_odBoxOk 3
      ⟨3133, 3197, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_191 :
    b6q1_03bbb_odBoxOk 3
      ⟨3197, 3261, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_192 :
    b6q1_03bbb_odBoxOk 3
      ⟨3261, 3325, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_193 :
    b6q1_03bbb_odBoxOk 3
      ⟨3325, 3389, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_194 :
    b6q1_03bbb_odBoxOk 3
      ⟨3389, 3453, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_195 :
    b6q1_03bbb_odBoxOk 3
      ⟨3453, 3517, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_196 :
    b6q1_03bbb_odBoxOk 3
      ⟨3517, 3645, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_197 :
    b6q1_03bbb_odBoxOk 3
      ⟨3645, 3773, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_198 :
    b6q1_03bbb_odBoxOk 3
      ⟨3773, 3901, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_199 :
    b6q1_03bbb_odBoxOk 3
      ⟨3901, 4029, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_200 :
    b6q1_03bbb_odBoxOk 3
      ⟨4029, 4157, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_201 :
    b6q1_03bbb_odBoxOk 3
      ⟨4157, 4285, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_202 :
    b6q1_03bbb_odBoxOk 3
      ⟨4285, 4413, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_203 :
    b6q1_03bbb_odBoxOk 3
      ⟨4413, 4541, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_204 :
    b6q1_03bbb_odBoxOk 3
      ⟨4541, 4669, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_205 :
    b6q1_03bbb_odBoxOk 3
      ⟨4669, 4797, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_206 :
    b6q1_03bbb_odBoxOk 3
      ⟨4797, 4925, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_207 :
    b6q1_03bbb_odBoxOk 3
      ⟨4925, 5053, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_208 :
    b6q1_03bbb_odBoxOk 3
      ⟨5053, 5181, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_209 :
    b6q1_03bbb_odBoxOk 3
      ⟨5181, 5309, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_210 :
    b6q1_03bbb_odBoxOk 3
      ⟨5309, 5437, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_211 :
    b6q1_03bbb_odBoxOk 3
      ⟨5437, 5565, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_212 :
    b6q1_03bbb_odBoxOk 3
      ⟨5565, 5821, 256, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_213 :
    b6q1_03bbb_odBoxOk 3
      ⟨5821, 6077, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_214 :
    b6q1_03bbb_odBoxOk 3
      ⟨6077, 6333, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_215 :
    b6q1_03bbb_odBoxOk 3
      ⟨6333, 6589, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_216 :
    b6q1_03bbb_odBoxOk 3
      ⟨6589, 6845, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_217 :
    b6q1_03bbb_odBoxOk 3
      ⟨6845, 7101, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_218 :
    b6q1_03bbb_odBoxOk 3
      ⟨7101, 7357, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_219 :
    b6q1_03bbb_odBoxOk 3
      ⟨7357, 7613, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_220 :
    b6q1_03bbb_odBoxOk 3
      ⟨7613, 7869, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_221 :
    b6q1_03bbb_odBoxOk 3
      ⟨7869, 8125, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_222 :
    b6q1_03bbb_odBoxOk 3
      ⟨8125, 8381, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_223 :
    b6q1_03bbb_odBoxOk 3
      ⟨8381, 8637, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_224 :
    b6q1_03bbb_odBoxOk 3
      ⟨8637, 8893, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_225 :
    b6q1_03bbb_odBoxOk 3
      ⟨8893, 9149, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_226 :
    b6q1_03bbb_odBoxOk 3
      ⟨9149, 9405, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_227 :
    b6q1_03bbb_odBoxOk 3
      ⟨9405, 9661, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_228 :
    b6q1_03bbb_odBoxOk 3
      ⟨9661, 10173, 256, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_229 :
    b6q1_03bbb_odBoxOk 3
      ⟨10173, 10685, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_230 :
    b6q1_03bbb_odBoxOk 3
      ⟨10685, 11197, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_231 :
    b6q1_03bbb_odBoxOk 3
      ⟨11197, 11709, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_232 :
    b6q1_03bbb_odBoxOk 3
      ⟨11709, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      1217 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      4 1 (b6q1_03bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_59 <|
  hr
private theorem b6q1_03bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      1585 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      1217 256 (b6q1_03bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_119 <|
  hr
private theorem b6q1_03bbb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      2493 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      1585 256 (b6q1_03bbb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_179 <|
  hr
private theorem b6q1_03bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      2493 256 b6q1_03bbb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od3_232 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 3
      48 1
      4 1 b6q1_03bbb_od3_boxes = true :=
  b6q1_03bbb_od3_ok_s0 <|
  b6q1_03bbb_od3_ok_s1 <|
  b6q1_03bbb_od3_ok_s2 <|
  b6q1_03bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
