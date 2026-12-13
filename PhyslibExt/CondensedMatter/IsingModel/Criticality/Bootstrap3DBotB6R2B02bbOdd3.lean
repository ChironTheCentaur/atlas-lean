/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02bbCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.5184]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2b_02bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02bb_od3_0 :
    b6r2b_02bb_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_1 :
    b6r2b_02bb_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_2 :
    b6r2b_02bb_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_3 :
    b6r2b_02bb_odBoxOk 3
      ⟨519, 523, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_4 :
    b6r2b_02bb_odBoxOk 3
      ⟨523, 527, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_5 :
    b6r2b_02bb_odBoxOk 3
      ⟨527, 531, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_6 :
    b6r2b_02bb_odBoxOk 3
      ⟨531, 535, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_7 :
    b6r2b_02bb_odBoxOk 3
      ⟨535, 539, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_8 :
    b6r2b_02bb_odBoxOk 3
      ⟨539, 543, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_9 :
    b6r2b_02bb_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_10 :
    b6r2b_02bb_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_11 :
    b6r2b_02bb_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_12 :
    b6r2b_02bb_odBoxOk 3
      ⟨555, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_13 :
    b6r2b_02bb_odBoxOk 3
      ⟨559, 561, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_14 :
    b6r2b_02bb_odBoxOk 3
      ⟨561, 563, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_15 :
    b6r2b_02bb_odBoxOk 3
      ⟨563, 565, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_16 :
    b6r2b_02bb_odBoxOk 3
      ⟨565, 567, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_17 :
    b6r2b_02bb_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_18 :
    b6r2b_02bb_odBoxOk 3
      ⟨569, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_19 :
    b6r2b_02bb_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_20 :
    b6r2b_02bb_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_21 :
    b6r2b_02bb_odBoxOk 3
      ⟨575, 577, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_22 :
    b6r2b_02bb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_23 :
    b6r2b_02bb_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_24 :
    b6r2b_02bb_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_25 :
    b6r2b_02bb_odBoxOk 3
      ⟨580, 581, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_26 :
    b6r2b_02bb_odBoxOk 3
      ⟨581, 582, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_27 :
    b6r2b_02bb_odBoxOk 3
      ⟨1164, 1165, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_28 :
    b6r2b_02bb_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_29 :
    b6r2b_02bb_odBoxOk 3
      ⟨1166, 1167, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_30 :
    b6r2b_02bb_odBoxOk 3
      ⟨1167, 1168, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_31 :
    b6r2b_02bb_odBoxOk 3
      ⟨1168, 1169, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_32 :
    b6r2b_02bb_odBoxOk 3
      ⟨1169, 1170, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_33 :
    b6r2b_02bb_odBoxOk 3
      ⟨1170, 1171, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_34 :
    b6r2b_02bb_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_35 :
    b6r2b_02bb_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_36 :
    b6r2b_02bb_odBoxOk 3
      ⟨1173, 1174, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_37 :
    b6r2b_02bb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_38 :
    b6r2b_02bb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_39 :
    b6r2b_02bb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_40 :
    b6r2b_02bb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_41 :
    b6r2b_02bb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_42 :
    b6r2b_02bb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_43 :
    b6r2b_02bb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_44 :
    b6r2b_02bb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_45 :
    b6r2b_02bb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_46 :
    b6r2b_02bb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_47 :
    b6r2b_02bb_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_48 :
    b6r2b_02bb_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_49 :
    b6r2b_02bb_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_50 :
    b6r2b_02bb_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_51 :
    b6r2b_02bb_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_52 :
    b6r2b_02bb_odBoxOk 3
      ⟨1189, 1190, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_53 :
    b6r2b_02bb_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_54 :
    b6r2b_02bb_odBoxOk 3
      ⟨1191, 1193, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_55 :
    b6r2b_02bb_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_56 :
    b6r2b_02bb_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_57 :
    b6r2b_02bb_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_58 :
    b6r2b_02bb_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_59 :
    b6r2b_02bb_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_60 :
    b6r2b_02bb_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_61 :
    b6r2b_02bb_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_62 :
    b6r2b_02bb_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_63 :
    b6r2b_02bb_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_64 :
    b6r2b_02bb_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_65 :
    b6r2b_02bb_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_66 :
    b6r2b_02bb_odBoxOk 3
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_67 :
    b6r2b_02bb_odBoxOk 3
      ⟨1217, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_68 :
    b6r2b_02bb_odBoxOk 3
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_69 :
    b6r2b_02bb_odBoxOk 3
      ⟨1221, 1225, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_70 :
    b6r2b_02bb_odBoxOk 3
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_71 :
    b6r2b_02bb_odBoxOk 3
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_72 :
    b6r2b_02bb_odBoxOk 3
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_73 :
    b6r2b_02bb_odBoxOk 3
      ⟨1237, 1241, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_74 :
    b6r2b_02bb_odBoxOk 3
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_75 :
    b6r2b_02bb_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_76 :
    b6r2b_02bb_odBoxOk 3
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_77 :
    b6r2b_02bb_odBoxOk 3
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_78 :
    b6r2b_02bb_odBoxOk 3
      ⟨1257, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_79 :
    b6r2b_02bb_odBoxOk 3
      ⟨1261, 1265, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_80 :
    b6r2b_02bb_odBoxOk 3
      ⟨1265, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_81 :
    b6r2b_02bb_odBoxOk 3
      ⟨1269, 1273, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_82 :
    b6r2b_02bb_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_83 :
    b6r2b_02bb_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_84 :
    b6r2b_02bb_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_85 :
    b6r2b_02bb_odBoxOk 3
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_86 :
    b6r2b_02bb_odBoxOk 3
      ⟨1289, 1293, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_87 :
    b6r2b_02bb_odBoxOk 3
      ⟨1293, 1297, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_88 :
    b6r2b_02bb_odBoxOk 3
      ⟨1297, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_89 :
    b6r2b_02bb_odBoxOk 3
      ⟨1301, 1305, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_90 :
    b6r2b_02bb_odBoxOk 3
      ⟨1305, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_91 :
    b6r2b_02bb_odBoxOk 3
      ⟨1309, 1313, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_92 :
    b6r2b_02bb_odBoxOk 3
      ⟨1313, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_93 :
    b6r2b_02bb_odBoxOk 3
      ⟨1317, 1321, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_94 :
    b6r2b_02bb_odBoxOk 3
      ⟨1321, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_95 :
    b6r2b_02bb_odBoxOk 3
      ⟨1325, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_96 :
    b6r2b_02bb_odBoxOk 3
      ⟨1329, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_97 :
    b6r2b_02bb_odBoxOk 3
      ⟨1333, 1337, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_98 :
    b6r2b_02bb_odBoxOk 3
      ⟨1337, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_99 :
    b6r2b_02bb_odBoxOk 3
      ⟨1341, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_100 :
    b6r2b_02bb_odBoxOk 3
      ⟨1345, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_101 :
    b6r2b_02bb_odBoxOk 3
      ⟨1349, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_102 :
    b6r2b_02bb_odBoxOk 3
      ⟨1353, 1357, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_103 :
    b6r2b_02bb_odBoxOk 3
      ⟨1357, 1361, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_104 :
    b6r2b_02bb_odBoxOk 3
      ⟨1361, 1365, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_105 :
    b6r2b_02bb_odBoxOk 3
      ⟨1365, 1369, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_106 :
    b6r2b_02bb_odBoxOk 3
      ⟨1369, 1373, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_107 :
    b6r2b_02bb_odBoxOk 3
      ⟨1373, 1377, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_108 :
    b6r2b_02bb_odBoxOk 3
      ⟨1377, 1381, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_109 :
    b6r2b_02bb_odBoxOk 3
      ⟨1381, 1385, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_110 :
    b6r2b_02bb_odBoxOk 3
      ⟨1385, 1389, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_111 :
    b6r2b_02bb_odBoxOk 3
      ⟨1389, 1393, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_112 :
    b6r2b_02bb_odBoxOk 3
      ⟨1393, 1397, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_113 :
    b6r2b_02bb_odBoxOk 3
      ⟨1397, 1401, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_114 :
    b6r2b_02bb_odBoxOk 3
      ⟨1401, 1409, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_115 :
    b6r2b_02bb_odBoxOk 3
      ⟨1409, 1417, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_116 :
    b6r2b_02bb_odBoxOk 3
      ⟨1417, 1425, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_117 :
    b6r2b_02bb_odBoxOk 3
      ⟨1425, 1433, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_118 :
    b6r2b_02bb_odBoxOk 3
      ⟨1433, 1441, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_119 :
    b6r2b_02bb_odBoxOk 3
      ⟨1441, 1449, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_120 :
    b6r2b_02bb_odBoxOk 3
      ⟨1449, 1457, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_121 :
    b6r2b_02bb_odBoxOk 3
      ⟨1457, 1465, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_122 :
    b6r2b_02bb_odBoxOk 3
      ⟨1465, 1473, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_123 :
    b6r2b_02bb_odBoxOk 3
      ⟨1473, 1481, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_124 :
    b6r2b_02bb_odBoxOk 3
      ⟨1481, 1489, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_125 :
    b6r2b_02bb_odBoxOk 3
      ⟨1489, 1497, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_126 :
    b6r2b_02bb_odBoxOk 3
      ⟨1497, 1505, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_127 :
    b6r2b_02bb_odBoxOk 3
      ⟨1505, 1521, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_128 :
    b6r2b_02bb_odBoxOk 3
      ⟨1521, 1537, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_129 :
    b6r2b_02bb_odBoxOk 3
      ⟨1537, 1553, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_130 :
    b6r2b_02bb_odBoxOk 3
      ⟨1553, 1569, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_131 :
    b6r2b_02bb_odBoxOk 3
      ⟨1569, 1585, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_132 :
    b6r2b_02bb_odBoxOk 3
      ⟨1585, 1601, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_133 :
    b6r2b_02bb_odBoxOk 3
      ⟨1601, 1617, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_134 :
    b6r2b_02bb_odBoxOk 3
      ⟨1617, 1633, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_135 :
    b6r2b_02bb_odBoxOk 3
      ⟨1633, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_136 :
    b6r2b_02bb_odBoxOk 3
      ⟨1649, 1665, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_137 :
    b6r2b_02bb_odBoxOk 3
      ⟨1665, 1681, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_138 :
    b6r2b_02bb_odBoxOk 3
      ⟨1681, 1697, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_139 :
    b6r2b_02bb_odBoxOk 3
      ⟨1697, 1729, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_140 :
    b6r2b_02bb_odBoxOk 3
      ⟨1729, 1761, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_141 :
    b6r2b_02bb_odBoxOk 3
      ⟨1761, 1793, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_142 :
    b6r2b_02bb_odBoxOk 3
      ⟨1793, 1825, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_143 :
    b6r2b_02bb_odBoxOk 3
      ⟨1825, 1857, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_144 :
    b6r2b_02bb_odBoxOk 3
      ⟨1857, 1889, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_145 :
    b6r2b_02bb_odBoxOk 3
      ⟨1889, 1921, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_146 :
    b6r2b_02bb_odBoxOk 3
      ⟨1921, 1953, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_147 :
    b6r2b_02bb_odBoxOk 3
      ⟨1953, 1985, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_148 :
    b6r2b_02bb_odBoxOk 3
      ⟨1985, 2017, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_149 :
    b6r2b_02bb_odBoxOk 3
      ⟨2017, 2049, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_150 :
    b6r2b_02bb_odBoxOk 3
      ⟨2049, 2081, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_151 :
    b6r2b_02bb_odBoxOk 3
      ⟨2081, 2113, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_152 :
    b6r2b_02bb_odBoxOk 3
      ⟨2113, 2145, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_153 :
    b6r2b_02bb_odBoxOk 3
      ⟨2145, 2177, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_154 :
    b6r2b_02bb_odBoxOk 3
      ⟨2177, 2209, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_155 :
    b6r2b_02bb_odBoxOk 3
      ⟨2209, 2273, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_156 :
    b6r2b_02bb_odBoxOk 3
      ⟨2273, 2337, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_157 :
    b6r2b_02bb_odBoxOk 3
      ⟨2337, 2401, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_158 :
    b6r2b_02bb_odBoxOk 3
      ⟨2401, 2465, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_159 :
    b6r2b_02bb_odBoxOk 3
      ⟨2465, 2529, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_160 :
    b6r2b_02bb_odBoxOk 3
      ⟨2529, 2593, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_161 :
    b6r2b_02bb_odBoxOk 3
      ⟨2593, 2657, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_162 :
    b6r2b_02bb_odBoxOk 3
      ⟨2657, 2721, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_163 :
    b6r2b_02bb_odBoxOk 3
      ⟨2721, 2785, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_164 :
    b6r2b_02bb_odBoxOk 3
      ⟨2785, 2849, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_165 :
    b6r2b_02bb_odBoxOk 3
      ⟨2849, 2913, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_166 :
    b6r2b_02bb_odBoxOk 3
      ⟨2913, 2977, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_167 :
    b6r2b_02bb_odBoxOk 3
      ⟨2977, 3041, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_168 :
    b6r2b_02bb_odBoxOk 3
      ⟨3041, 3105, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_169 :
    b6r2b_02bb_odBoxOk 3
      ⟨3105, 3169, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_170 :
    b6r2b_02bb_odBoxOk 3
      ⟨3169, 3233, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_171 :
    b6r2b_02bb_odBoxOk 3
      ⟨3233, 3297, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_172 :
    b6r2b_02bb_odBoxOk 3
      ⟨3297, 3361, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_173 :
    b6r2b_02bb_odBoxOk 3
      ⟨3361, 3425, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_174 :
    b6r2b_02bb_odBoxOk 3
      ⟨3425, 3489, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_175 :
    b6r2b_02bb_odBoxOk 3
      ⟨3489, 3553, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_176 :
    b6r2b_02bb_odBoxOk 3
      ⟨3553, 3617, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_177 :
    b6r2b_02bb_odBoxOk 3
      ⟨3617, 3745, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_178 :
    b6r2b_02bb_odBoxOk 3
      ⟨3745, 3873, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_179 :
    b6r2b_02bb_odBoxOk 3
      ⟨3873, 4001, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_180 :
    b6r2b_02bb_odBoxOk 3
      ⟨4001, 4129, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_181 :
    b6r2b_02bb_odBoxOk 3
      ⟨4129, 4257, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_182 :
    b6r2b_02bb_odBoxOk 3
      ⟨4257, 4385, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_183 :
    b6r2b_02bb_odBoxOk 3
      ⟨4385, 4513, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_184 :
    b6r2b_02bb_odBoxOk 3
      ⟨4513, 4641, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_185 :
    b6r2b_02bb_odBoxOk 3
      ⟨4641, 4769, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_186 :
    b6r2b_02bb_odBoxOk 3
      ⟨4769, 4897, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_187 :
    b6r2b_02bb_odBoxOk 3
      ⟨4897, 5025, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_188 :
    b6r2b_02bb_odBoxOk 3
      ⟨5025, 5153, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_189 :
    b6r2b_02bb_odBoxOk 3
      ⟨5153, 5281, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_190 :
    b6r2b_02bb_odBoxOk 3
      ⟨5281, 5537, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_191 :
    b6r2b_02bb_odBoxOk 3
      ⟨5537, 5793, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_192 :
    b6r2b_02bb_odBoxOk 3
      ⟨5793, 6049, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_193 :
    b6r2b_02bb_odBoxOk 3
      ⟨6049, 6305, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_194 :
    b6r2b_02bb_odBoxOk 3
      ⟨6305, 6561, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_195 :
    b6r2b_02bb_odBoxOk 3
      ⟨6561, 6817, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_196 :
    b6r2b_02bb_odBoxOk 3
      ⟨6817, 7073, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_197 :
    b6r2b_02bb_odBoxOk 3
      ⟨7073, 7329, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_198 :
    b6r2b_02bb_odBoxOk 3
      ⟨7329, 7585, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_199 :
    b6r2b_02bb_odBoxOk 3
      ⟨7585, 7841, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_200 :
    b6r2b_02bb_odBoxOk 3
      ⟨7841, 8097, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_201 :
    b6r2b_02bb_odBoxOk 3
      ⟨8097, 8609, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_202 :
    b6r2b_02bb_odBoxOk 3
      ⟨8609, 9121, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_203 :
    b6r2b_02bb_odBoxOk 3
      ⟨9121, 9633, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_204 :
    b6r2b_02bb_odBoxOk 3
      ⟨9633, 10145, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_205 :
    b6r2b_02bb_odBoxOk 3
      ⟨10145, 10657, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_206 :
    b6r2b_02bb_odBoxOk 3
      ⟨10657, 11169, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_207 :
    b6r2b_02bb_odBoxOk 3
      ⟨11169, 11681, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_208 :
    b6r2b_02bb_odBoxOk 3
      ⟨11681, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      1203 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      4 1 (b6r2b_02bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_59 <|
  hr
private theorem b6r2b_02bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      1449 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      1203 256 (b6r2b_02bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_119 <|
  hr
private theorem b6r2b_02bb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      4001 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      1449 256 (b6r2b_02bb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_179 <|
  hr
private theorem b6r2b_02bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      4001 256 b6r2b_02bb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od3_208 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 3
      48 1
      4 1 b6r2b_02bb_od3_boxes = true :=
  b6r2b_02bb_od3_ok_s0 <|
  b6r2b_02bb_od3_ok_s1 <|
  b6r2b_02bb_od3_ok_s2 <|
  b6r2b_02bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
