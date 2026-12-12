/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06L00aCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.39425,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06l_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06l_00a_od3_0 :
    m9t06l_00a_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_1 :
    m9t06l_00a_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_2 :
    m9t06l_00a_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_3 :
    m9t06l_00a_odBoxOk 3
      ⟨519, 523, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_4 :
    m9t06l_00a_odBoxOk 3
      ⟨523, 527, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_5 :
    m9t06l_00a_odBoxOk 3
      ⟨527, 531, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_6 :
    m9t06l_00a_odBoxOk 3
      ⟨531, 535, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_7 :
    m9t06l_00a_odBoxOk 3
      ⟨535, 539, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_8 :
    m9t06l_00a_odBoxOk 3
      ⟨539, 543, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_9 :
    m9t06l_00a_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_10 :
    m9t06l_00a_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_11 :
    m9t06l_00a_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_12 :
    m9t06l_00a_odBoxOk 3
      ⟨555, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_13 :
    m9t06l_00a_odBoxOk 3
      ⟨559, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_14 :
    m9t06l_00a_odBoxOk 3
      ⟨563, 567, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_15 :
    m9t06l_00a_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_16 :
    m9t06l_00a_odBoxOk 3
      ⟨569, 571, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_17 :
    m9t06l_00a_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_18 :
    m9t06l_00a_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_19 :
    m9t06l_00a_odBoxOk 3
      ⟨575, 577, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_20 :
    m9t06l_00a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_21 :
    m9t06l_00a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_22 :
    m9t06l_00a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_23 :
    m9t06l_00a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_24 :
    m9t06l_00a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_25 :
    m9t06l_00a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_26 :
    m9t06l_00a_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_27 :
    m9t06l_00a_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_28 :
    m9t06l_00a_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_29 :
    m9t06l_00a_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_30 :
    m9t06l_00a_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_31 :
    m9t06l_00a_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_32 :
    m9t06l_00a_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_33 :
    m9t06l_00a_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_34 :
    m9t06l_00a_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_35 :
    m9t06l_00a_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_36 :
    m9t06l_00a_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_37 :
    m9t06l_00a_odBoxOk 3
      ⟨1183, 1184, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_38 :
    m9t06l_00a_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_39 :
    m9t06l_00a_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_40 :
    m9t06l_00a_odBoxOk 3
      ⟨1186, 1187, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_41 :
    m9t06l_00a_odBoxOk 3
      ⟨1187, 1188, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_42 :
    m9t06l_00a_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_43 :
    m9t06l_00a_odBoxOk 3
      ⟨1189, 1190, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_44 :
    m9t06l_00a_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_45 :
    m9t06l_00a_odBoxOk 3
      ⟨1191, 1193, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_46 :
    m9t06l_00a_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_47 :
    m9t06l_00a_odBoxOk 3
      ⟨1195, 1197, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_48 :
    m9t06l_00a_odBoxOk 3
      ⟨1197, 1199, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_49 :
    m9t06l_00a_odBoxOk 3
      ⟨1199, 1201, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_50 :
    m9t06l_00a_odBoxOk 3
      ⟨1201, 1203, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_51 :
    m9t06l_00a_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_52 :
    m9t06l_00a_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_53 :
    m9t06l_00a_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_54 :
    m9t06l_00a_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_55 :
    m9t06l_00a_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_56 :
    m9t06l_00a_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_57 :
    m9t06l_00a_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_58 :
    m9t06l_00a_odBoxOk 3
      ⟨1217, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_59 :
    m9t06l_00a_odBoxOk 3
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_60 :
    m9t06l_00a_odBoxOk 3
      ⟨1221, 1225, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_61 :
    m9t06l_00a_odBoxOk 3
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_62 :
    m9t06l_00a_odBoxOk 3
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_63 :
    m9t06l_00a_odBoxOk 3
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_64 :
    m9t06l_00a_odBoxOk 3
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_65 :
    m9t06l_00a_odBoxOk 3
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_66 :
    m9t06l_00a_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_67 :
    m9t06l_00a_odBoxOk 3
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_68 :
    m9t06l_00a_odBoxOk 3
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_69 :
    m9t06l_00a_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_70 :
    m9t06l_00a_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_71 :
    m9t06l_00a_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_72 :
    m9t06l_00a_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_73 :
    m9t06l_00a_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_74 :
    m9t06l_00a_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_75 :
    m9t06l_00a_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_76 :
    m9t06l_00a_odBoxOk 3
      ⟨1285, 1293, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_77 :
    m9t06l_00a_odBoxOk 3
      ⟨1293, 1301, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_78 :
    m9t06l_00a_odBoxOk 3
      ⟨1301, 1309, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_79 :
    m9t06l_00a_odBoxOk 3
      ⟨1309, 1317, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_80 :
    m9t06l_00a_odBoxOk 3
      ⟨1317, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_81 :
    m9t06l_00a_odBoxOk 3
      ⟨1325, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_82 :
    m9t06l_00a_odBoxOk 3
      ⟨1333, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_83 :
    m9t06l_00a_odBoxOk 3
      ⟨1341, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_84 :
    m9t06l_00a_odBoxOk 3
      ⟨1349, 1357, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_85 :
    m9t06l_00a_odBoxOk 3
      ⟨1357, 1365, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_86 :
    m9t06l_00a_odBoxOk 3
      ⟨1365, 1373, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_87 :
    m9t06l_00a_odBoxOk 3
      ⟨1373, 1381, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_88 :
    m9t06l_00a_odBoxOk 3
      ⟨1381, 1389, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_89 :
    m9t06l_00a_odBoxOk 3
      ⟨1389, 1397, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_90 :
    m9t06l_00a_odBoxOk 3
      ⟨1397, 1405, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_91 :
    m9t06l_00a_odBoxOk 3
      ⟨1405, 1413, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_92 :
    m9t06l_00a_odBoxOk 3
      ⟨1413, 1421, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_93 :
    m9t06l_00a_odBoxOk 3
      ⟨1421, 1429, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_94 :
    m9t06l_00a_odBoxOk 3
      ⟨1429, 1437, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_95 :
    m9t06l_00a_odBoxOk 3
      ⟨1437, 1445, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_96 :
    m9t06l_00a_odBoxOk 3
      ⟨1445, 1453, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_97 :
    m9t06l_00a_odBoxOk 3
      ⟨1453, 1461, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_98 :
    m9t06l_00a_odBoxOk 3
      ⟨1461, 1469, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_99 :
    m9t06l_00a_odBoxOk 3
      ⟨1469, 1477, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_100 :
    m9t06l_00a_odBoxOk 3
      ⟨1477, 1485, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_101 :
    m9t06l_00a_odBoxOk 3
      ⟨1485, 1493, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_102 :
    m9t06l_00a_odBoxOk 3
      ⟨1493, 1501, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_103 :
    m9t06l_00a_odBoxOk 3
      ⟨1501, 1509, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_104 :
    m9t06l_00a_odBoxOk 3
      ⟨1509, 1517, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_105 :
    m9t06l_00a_odBoxOk 3
      ⟨1517, 1525, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_106 :
    m9t06l_00a_odBoxOk 3
      ⟨1525, 1533, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_107 :
    m9t06l_00a_odBoxOk 3
      ⟨1533, 1541, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_108 :
    m9t06l_00a_odBoxOk 3
      ⟨1541, 1549, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_109 :
    m9t06l_00a_odBoxOk 3
      ⟨1549, 1557, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_110 :
    m9t06l_00a_odBoxOk 3
      ⟨1557, 1565, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_111 :
    m9t06l_00a_odBoxOk 3
      ⟨1565, 1573, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_112 :
    m9t06l_00a_odBoxOk 3
      ⟨1573, 1581, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_113 :
    m9t06l_00a_odBoxOk 3
      ⟨1581, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_114 :
    m9t06l_00a_odBoxOk 3
      ⟨1589, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_115 :
    m9t06l_00a_odBoxOk 3
      ⟨1597, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_116 :
    m9t06l_00a_odBoxOk 3
      ⟨1605, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_117 :
    m9t06l_00a_odBoxOk 3
      ⟨1613, 1621, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_118 :
    m9t06l_00a_odBoxOk 3
      ⟨1621, 1629, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_119 :
    m9t06l_00a_odBoxOk 3
      ⟨1629, 1637, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_120 :
    m9t06l_00a_odBoxOk 3
      ⟨1637, 1645, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_121 :
    m9t06l_00a_odBoxOk 3
      ⟨1645, 1653, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_122 :
    m9t06l_00a_odBoxOk 3
      ⟨1653, 1661, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_123 :
    m9t06l_00a_odBoxOk 3
      ⟨1661, 1669, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_124 :
    m9t06l_00a_odBoxOk 3
      ⟨1669, 1677, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_125 :
    m9t06l_00a_odBoxOk 3
      ⟨1677, 1685, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_126 :
    m9t06l_00a_odBoxOk 3
      ⟨1685, 1693, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_127 :
    m9t06l_00a_odBoxOk 3
      ⟨1693, 1701, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_128 :
    m9t06l_00a_odBoxOk 3
      ⟨1701, 1709, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_129 :
    m9t06l_00a_odBoxOk 3
      ⟨1709, 1717, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_130 :
    m9t06l_00a_odBoxOk 3
      ⟨1717, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_131 :
    m9t06l_00a_odBoxOk 3
      ⟨1725, 1733, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_132 :
    m9t06l_00a_odBoxOk 3
      ⟨1733, 1741, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_133 :
    m9t06l_00a_odBoxOk 3
      ⟨1741, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_134 :
    m9t06l_00a_odBoxOk 3
      ⟨1749, 1757, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_135 :
    m9t06l_00a_odBoxOk 3
      ⟨1757, 1765, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_136 :
    m9t06l_00a_odBoxOk 3
      ⟨1765, 1773, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_137 :
    m9t06l_00a_odBoxOk 3
      ⟨1773, 1781, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_138 :
    m9t06l_00a_odBoxOk 3
      ⟨1781, 1789, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_139 :
    m9t06l_00a_odBoxOk 3
      ⟨1789, 1797, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_140 :
    m9t06l_00a_odBoxOk 3
      ⟨1797, 1805, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_141 :
    m9t06l_00a_odBoxOk 3
      ⟨1805, 1813, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_142 :
    m9t06l_00a_odBoxOk 3
      ⟨1813, 1821, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_143 :
    m9t06l_00a_odBoxOk 3
      ⟨1821, 1829, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_144 :
    m9t06l_00a_odBoxOk 3
      ⟨1829, 1837, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_145 :
    m9t06l_00a_odBoxOk 3
      ⟨1837, 1845, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_146 :
    m9t06l_00a_odBoxOk 3
      ⟨1845, 1853, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_147 :
    m9t06l_00a_odBoxOk 3
      ⟨1853, 1861, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_148 :
    m9t06l_00a_odBoxOk 3
      ⟨1861, 1869, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_149 :
    m9t06l_00a_odBoxOk 3
      ⟨1869, 1877, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_150 :
    m9t06l_00a_odBoxOk 3
      ⟨1877, 1885, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_151 :
    m9t06l_00a_odBoxOk 3
      ⟨1885, 1893, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_152 :
    m9t06l_00a_odBoxOk 3
      ⟨1893, 1901, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_153 :
    m9t06l_00a_odBoxOk 3
      ⟨1901, 1909, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_154 :
    m9t06l_00a_odBoxOk 3
      ⟨1909, 1917, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_155 :
    m9t06l_00a_odBoxOk 3
      ⟨1917, 1925, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_156 :
    m9t06l_00a_odBoxOk 3
      ⟨1925, 1933, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_157 :
    m9t06l_00a_odBoxOk 3
      ⟨1933, 1941, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_158 :
    m9t06l_00a_odBoxOk 3
      ⟨1941, 1949, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_159 :
    m9t06l_00a_odBoxOk 3
      ⟨1949, 1957, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_160 :
    m9t06l_00a_odBoxOk 3
      ⟨1957, 1965, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_161 :
    m9t06l_00a_odBoxOk 3
      ⟨1965, 1973, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_162 :
    m9t06l_00a_odBoxOk 3
      ⟨1973, 1981, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_163 :
    m9t06l_00a_odBoxOk 3
      ⟨1981, 1989, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_164 :
    m9t06l_00a_odBoxOk 3
      ⟨1989, 1997, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_165 :
    m9t06l_00a_odBoxOk 3
      ⟨1997, 2005, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_166 :
    m9t06l_00a_odBoxOk 3
      ⟨2005, 2013, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_167 :
    m9t06l_00a_odBoxOk 3
      ⟨2013, 2021, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_168 :
    m9t06l_00a_odBoxOk 3
      ⟨2021, 2029, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_169 :
    m9t06l_00a_odBoxOk 3
      ⟨2029, 2037, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_170 :
    m9t06l_00a_odBoxOk 3
      ⟨2037, 2045, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_171 :
    m9t06l_00a_odBoxOk 3
      ⟨2045, 2053, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_172 :
    m9t06l_00a_odBoxOk 3
      ⟨2053, 2061, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_173 :
    m9t06l_00a_odBoxOk 3
      ⟨2061, 2069, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_174 :
    m9t06l_00a_odBoxOk 3
      ⟨2069, 2077, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_175 :
    m9t06l_00a_odBoxOk 3
      ⟨2077, 2085, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_176 :
    m9t06l_00a_odBoxOk 3
      ⟨2085, 2093, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_177 :
    m9t06l_00a_odBoxOk 3
      ⟨2093, 2101, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_178 :
    m9t06l_00a_odBoxOk 3
      ⟨2101, 2109, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_179 :
    m9t06l_00a_odBoxOk 3
      ⟨2109, 2117, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_180 :
    m9t06l_00a_odBoxOk 3
      ⟨2117, 2125, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_181 :
    m9t06l_00a_odBoxOk 3
      ⟨2125, 2133, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_182 :
    m9t06l_00a_odBoxOk 3
      ⟨2133, 2141, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_183 :
    m9t06l_00a_odBoxOk 3
      ⟨2141, 2149, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_184 :
    m9t06l_00a_odBoxOk 3
      ⟨2149, 2157, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_185 :
    m9t06l_00a_odBoxOk 3
      ⟨2157, 2165, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_186 :
    m9t06l_00a_odBoxOk 3
      ⟨2165, 2173, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_187 :
    m9t06l_00a_odBoxOk 3
      ⟨2173, 2181, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_188 :
    m9t06l_00a_odBoxOk 3
      ⟨2181, 2189, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_189 :
    m9t06l_00a_odBoxOk 3
      ⟨2189, 2197, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_190 :
    m9t06l_00a_odBoxOk 3
      ⟨2197, 2205, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_191 :
    m9t06l_00a_odBoxOk 3
      ⟨2205, 2213, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_192 :
    m9t06l_00a_odBoxOk 3
      ⟨2213, 2221, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_193 :
    m9t06l_00a_odBoxOk 3
      ⟨2221, 2229, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_194 :
    m9t06l_00a_odBoxOk 3
      ⟨2229, 2237, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_195 :
    m9t06l_00a_odBoxOk 3
      ⟨2237, 2245, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_196 :
    m9t06l_00a_odBoxOk 3
      ⟨2245, 2253, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_197 :
    m9t06l_00a_odBoxOk 3
      ⟨2253, 2261, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_198 :
    m9t06l_00a_odBoxOk 3
      ⟨2261, 2269, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_199 :
    m9t06l_00a_odBoxOk 3
      ⟨2269, 2277, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_200 :
    m9t06l_00a_odBoxOk 3
      ⟨2277, 2285, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_201 :
    m9t06l_00a_odBoxOk 3
      ⟨2285, 2293, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_202 :
    m9t06l_00a_odBoxOk 3
      ⟨2293, 2301, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_203 :
    m9t06l_00a_odBoxOk 3
      ⟨2301, 2309, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_204 :
    m9t06l_00a_odBoxOk 3
      ⟨2309, 2317, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_205 :
    m9t06l_00a_odBoxOk 3
      ⟨2317, 2325, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_206 :
    m9t06l_00a_odBoxOk 3
      ⟨2325, 2341, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_207 :
    m9t06l_00a_odBoxOk 3
      ⟨2341, 2357, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_208 :
    m9t06l_00a_odBoxOk 3
      ⟨2357, 2373, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_209 :
    m9t06l_00a_odBoxOk 3
      ⟨2373, 2389, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_210 :
    m9t06l_00a_odBoxOk 3
      ⟨2389, 2405, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_211 :
    m9t06l_00a_odBoxOk 3
      ⟨2405, 2421, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_212 :
    m9t06l_00a_odBoxOk 3
      ⟨2421, 2437, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_213 :
    m9t06l_00a_odBoxOk 3
      ⟨2437, 2453, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_214 :
    m9t06l_00a_odBoxOk 3
      ⟨2453, 2469, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_215 :
    m9t06l_00a_odBoxOk 3
      ⟨2469, 2485, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_216 :
    m9t06l_00a_odBoxOk 3
      ⟨2485, 2501, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_217 :
    m9t06l_00a_odBoxOk 3
      ⟨2501, 2517, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_218 :
    m9t06l_00a_odBoxOk 3
      ⟨2517, 2533, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_219 :
    m9t06l_00a_odBoxOk 3
      ⟨2533, 2549, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_220 :
    m9t06l_00a_odBoxOk 3
      ⟨2549, 2565, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_221 :
    m9t06l_00a_odBoxOk 3
      ⟨2565, 2581, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_222 :
    m9t06l_00a_odBoxOk 3
      ⟨2581, 2597, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_223 :
    m9t06l_00a_odBoxOk 3
      ⟨2597, 2613, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_224 :
    m9t06l_00a_odBoxOk 3
      ⟨2613, 2629, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_225 :
    m9t06l_00a_odBoxOk 3
      ⟨2629, 2645, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_226 :
    m9t06l_00a_odBoxOk 3
      ⟨2645, 2677, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_227 :
    m9t06l_00a_odBoxOk 3
      ⟨2677, 2709, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_228 :
    m9t06l_00a_odBoxOk 3
      ⟨2709, 2741, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_229 :
    m9t06l_00a_odBoxOk 3
      ⟨2741, 2773, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_230 :
    m9t06l_00a_odBoxOk 3
      ⟨2773, 2805, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_231 :
    m9t06l_00a_odBoxOk 3
      ⟨2805, 2837, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_232 :
    m9t06l_00a_odBoxOk 3
      ⟨2837, 2869, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_233 :
    m9t06l_00a_odBoxOk 3
      ⟨2869, 2901, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_234 :
    m9t06l_00a_odBoxOk 3
      ⟨2901, 2933, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_235 :
    m9t06l_00a_odBoxOk 3
      ⟨2933, 2965, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_236 :
    m9t06l_00a_odBoxOk 3
      ⟨2965, 2997, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_237 :
    m9t06l_00a_odBoxOk 3
      ⟨2997, 3029, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_238 :
    m9t06l_00a_odBoxOk 3
      ⟨3029, 3061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_239 :
    m9t06l_00a_odBoxOk 3
      ⟨3061, 3093, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_240 :
    m9t06l_00a_odBoxOk 3
      ⟨3093, 3125, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_241 :
    m9t06l_00a_odBoxOk 3
      ⟨3125, 3157, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_242 :
    m9t06l_00a_odBoxOk 3
      ⟨3157, 3221, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_243 :
    m9t06l_00a_odBoxOk 3
      ⟨3221, 3285, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_244 :
    m9t06l_00a_odBoxOk 3
      ⟨3285, 3349, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_245 :
    m9t06l_00a_odBoxOk 3
      ⟨3349, 3413, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_246 :
    m9t06l_00a_odBoxOk 3
      ⟨3413, 3477, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_247 :
    m9t06l_00a_odBoxOk 3
      ⟨3477, 3541, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_248 :
    m9t06l_00a_odBoxOk 3
      ⟨3541, 3605, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_249 :
    m9t06l_00a_odBoxOk 3
      ⟨3605, 3669, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_250 :
    m9t06l_00a_odBoxOk 3
      ⟨3669, 3733, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_251 :
    m9t06l_00a_odBoxOk 3
      ⟨3733, 3797, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_252 :
    m9t06l_00a_odBoxOk 3
      ⟨3797, 3861, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_253 :
    m9t06l_00a_odBoxOk 3
      ⟨3861, 3925, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_254 :
    m9t06l_00a_odBoxOk 3
      ⟨3925, 3989, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_255 :
    m9t06l_00a_odBoxOk 3
      ⟨3989, 4053, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_256 :
    m9t06l_00a_odBoxOk 3
      ⟨4053, 4181, 256, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_257 :
    m9t06l_00a_odBoxOk 3
      ⟨4181, 4309, 256, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_258 :
    m9t06l_00a_odBoxOk 3
      ⟨4309, 4437, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_259 :
    m9t06l_00a_odBoxOk 3
      ⟨4437, 4565, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_260 :
    m9t06l_00a_odBoxOk 3
      ⟨4565, 4693, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_261 :
    m9t06l_00a_odBoxOk 3
      ⟨4693, 4821, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_262 :
    m9t06l_00a_odBoxOk 3
      ⟨4821, 4949, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_263 :
    m9t06l_00a_odBoxOk 3
      ⟨4949, 5077, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_264 :
    m9t06l_00a_odBoxOk 3
      ⟨5077, 5205, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_265 :
    m9t06l_00a_odBoxOk 3
      ⟨5205, 5333, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_266 :
    m9t06l_00a_odBoxOk 3
      ⟨5333, 5461, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_267 :
    m9t06l_00a_odBoxOk 3
      ⟨5461, 5589, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_268 :
    m9t06l_00a_odBoxOk 3
      ⟨5589, 5717, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_269 :
    m9t06l_00a_odBoxOk 3
      ⟨5717, 5845, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_270 :
    m9t06l_00a_odBoxOk 3
      ⟨5845, 6101, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_271 :
    m9t06l_00a_odBoxOk 3
      ⟨6101, 6357, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_272 :
    m9t06l_00a_odBoxOk 3
      ⟨6357, 6613, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_273 :
    m9t06l_00a_odBoxOk 3
      ⟨6613, 6869, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_274 :
    m9t06l_00a_odBoxOk 3
      ⟨6869, 7125, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_275 :
    m9t06l_00a_odBoxOk 3
      ⟨7125, 7381, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_276 :
    m9t06l_00a_odBoxOk 3
      ⟨7381, 7637, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_277 :
    m9t06l_00a_odBoxOk 3
      ⟨7637, 7893, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_278 :
    m9t06l_00a_odBoxOk 3
      ⟨7893, 8149, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_279 :
    m9t06l_00a_odBoxOk 3
      ⟨8149, 8405, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_280 :
    m9t06l_00a_odBoxOk 3
      ⟨8405, 8661, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_281 :
    m9t06l_00a_odBoxOk 3
      ⟨8661, 8917, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_282 :
    m9t06l_00a_odBoxOk 3
      ⟨8917, 9173, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_283 :
    m9t06l_00a_odBoxOk 3
      ⟨9173, 9685, 256, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_284 :
    m9t06l_00a_odBoxOk 3
      ⟨9685, 10197, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_285 :
    m9t06l_00a_odBoxOk 3
      ⟨10197, 10709, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_286 :
    m9t06l_00a_odBoxOk 3
      ⟨10709, 11221, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_287 :
    m9t06l_00a_odBoxOk 3
      ⟨11221, 11733, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_288 :
    m9t06l_00a_odBoxOk 3
      ⟨11733, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      1221 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      4 1 (m9t06l_00a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_59 <|
  hr
private theorem m9t06l_00a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      1637 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      1221 256 (m9t06l_00a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_119 <|
  hr
private theorem m9t06l_00a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      2117 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      1637 256 (m9t06l_00a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_179 <|
  hr
private theorem m9t06l_00a_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      3093 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      2117 256 (m9t06l_00a_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_239 <|
  hr
private theorem m9t06l_00a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      3093 256 m9t06l_00a_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00a_od3_288 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06l_00a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00a_pPos m9t06l_00a_pNeg m9t06l_00a_pPosCol m9t06l_00a_pNegCol
      2066 2067 5577 5578 4000 3
      48 1
      4 1 m9t06l_00a_od3_boxes = true :=
  m9t06l_00a_od3_ok_s0 <|
  m9t06l_00a_od3_ok_s1 <|
  m9t06l_00a_od3_ok_s2 <|
  m9t06l_00a_od3_ok_s3 <|
  m9t06l_00a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
