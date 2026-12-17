/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02aCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.518225]x[1.39985,1.399915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r7b_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_02a_od3_0 :
    b6r7b_02a_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_1 :
    b6r7b_02a_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_2 :
    b6r7b_02a_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_3 :
    b6r7b_02a_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_4 :
    b6r7b_02a_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_5 :
    b6r7b_02a_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_6 :
    b6r7b_02a_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_7 :
    b6r7b_02a_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_8 :
    b6r7b_02a_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_9 :
    b6r7b_02a_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_10 :
    b6r7b_02a_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_11 :
    b6r7b_02a_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_12 :
    b6r7b_02a_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_13 :
    b6r7b_02a_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_14 :
    b6r7b_02a_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_15 :
    b6r7b_02a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_16 :
    b6r7b_02a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_17 :
    b6r7b_02a_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_18 :
    b6r7b_02a_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_19 :
    b6r7b_02a_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_20 :
    b6r7b_02a_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_21 :
    b6r7b_02a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_22 :
    b6r7b_02a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_23 :
    b6r7b_02a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_24 :
    b6r7b_02a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_25 :
    b6r7b_02a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_26 :
    b6r7b_02a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_27 :
    b6r7b_02a_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_28 :
    b6r7b_02a_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_29 :
    b6r7b_02a_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_30 :
    b6r7b_02a_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_31 :
    b6r7b_02a_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_32 :
    b6r7b_02a_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_33 :
    b6r7b_02a_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_34 :
    b6r7b_02a_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_35 :
    b6r7b_02a_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_36 :
    b6r7b_02a_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_37 :
    b6r7b_02a_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_38 :
    b6r7b_02a_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_39 :
    b6r7b_02a_odBoxOk 3
      ⟨1183, 1184, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_40 :
    b6r7b_02a_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_41 :
    b6r7b_02a_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_42 :
    b6r7b_02a_odBoxOk 3
      ⟨1186, 1187, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_43 :
    b6r7b_02a_odBoxOk 3
      ⟨1187, 1188, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_44 :
    b6r7b_02a_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_45 :
    b6r7b_02a_odBoxOk 3
      ⟨1189, 1191, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_46 :
    b6r7b_02a_odBoxOk 3
      ⟨1191, 1193, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_47 :
    b6r7b_02a_odBoxOk 3
      ⟨1193, 1195, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_48 :
    b6r7b_02a_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_49 :
    b6r7b_02a_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_50 :
    b6r7b_02a_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_51 :
    b6r7b_02a_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_52 :
    b6r7b_02a_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_53 :
    b6r7b_02a_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_54 :
    b6r7b_02a_odBoxOk 3
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_55 :
    b6r7b_02a_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_56 :
    b6r7b_02a_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_57 :
    b6r7b_02a_odBoxOk 3
      ⟨1213, 1217, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_58 :
    b6r7b_02a_odBoxOk 3
      ⟨1217, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_59 :
    b6r7b_02a_odBoxOk 3
      ⟨1221, 1225, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_60 :
    b6r7b_02a_odBoxOk 3
      ⟨1225, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_61 :
    b6r7b_02a_odBoxOk 3
      ⟨1229, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_62 :
    b6r7b_02a_odBoxOk 3
      ⟨1233, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_63 :
    b6r7b_02a_odBoxOk 3
      ⟨1237, 1241, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_64 :
    b6r7b_02a_odBoxOk 3
      ⟨1241, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_65 :
    b6r7b_02a_odBoxOk 3
      ⟨1245, 1249, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_66 :
    b6r7b_02a_odBoxOk 3
      ⟨1249, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_67 :
    b6r7b_02a_odBoxOk 3
      ⟨1253, 1257, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_68 :
    b6r7b_02a_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_69 :
    b6r7b_02a_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_70 :
    b6r7b_02a_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_71 :
    b6r7b_02a_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_72 :
    b6r7b_02a_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_73 :
    b6r7b_02a_odBoxOk 3
      ⟨1277, 1285, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_74 :
    b6r7b_02a_odBoxOk 3
      ⟨1285, 1293, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_75 :
    b6r7b_02a_odBoxOk 3
      ⟨1293, 1301, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_76 :
    b6r7b_02a_odBoxOk 3
      ⟨1301, 1309, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_77 :
    b6r7b_02a_odBoxOk 3
      ⟨1309, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_78 :
    b6r7b_02a_odBoxOk 3
      ⟨1317, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_79 :
    b6r7b_02a_odBoxOk 3
      ⟨1325, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_80 :
    b6r7b_02a_odBoxOk 3
      ⟨1333, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_81 :
    b6r7b_02a_odBoxOk 3
      ⟨1341, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_82 :
    b6r7b_02a_odBoxOk 3
      ⟨1349, 1357, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_83 :
    b6r7b_02a_odBoxOk 3
      ⟨1357, 1365, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_84 :
    b6r7b_02a_odBoxOk 3
      ⟨1365, 1373, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_85 :
    b6r7b_02a_odBoxOk 3
      ⟨1373, 1381, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_86 :
    b6r7b_02a_odBoxOk 3
      ⟨1381, 1389, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_87 :
    b6r7b_02a_odBoxOk 3
      ⟨1389, 1397, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_88 :
    b6r7b_02a_odBoxOk 3
      ⟨1397, 1405, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_89 :
    b6r7b_02a_odBoxOk 3
      ⟨1405, 1413, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_90 :
    b6r7b_02a_odBoxOk 3
      ⟨1413, 1421, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_91 :
    b6r7b_02a_odBoxOk 3
      ⟨1421, 1429, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_92 :
    b6r7b_02a_odBoxOk 3
      ⟨1429, 1437, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_93 :
    b6r7b_02a_odBoxOk 3
      ⟨1437, 1445, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_94 :
    b6r7b_02a_odBoxOk 3
      ⟨1445, 1453, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_95 :
    b6r7b_02a_odBoxOk 3
      ⟨1453, 1461, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_96 :
    b6r7b_02a_odBoxOk 3
      ⟨1461, 1469, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_97 :
    b6r7b_02a_odBoxOk 3
      ⟨1469, 1477, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_98 :
    b6r7b_02a_odBoxOk 3
      ⟨1477, 1485, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_99 :
    b6r7b_02a_odBoxOk 3
      ⟨1485, 1493, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_100 :
    b6r7b_02a_odBoxOk 3
      ⟨1493, 1501, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_101 :
    b6r7b_02a_odBoxOk 3
      ⟨1501, 1509, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_102 :
    b6r7b_02a_odBoxOk 3
      ⟨1509, 1517, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_103 :
    b6r7b_02a_odBoxOk 3
      ⟨1517, 1525, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_104 :
    b6r7b_02a_odBoxOk 3
      ⟨1525, 1533, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_105 :
    b6r7b_02a_odBoxOk 3
      ⟨1533, 1541, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_106 :
    b6r7b_02a_odBoxOk 3
      ⟨1541, 1549, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_107 :
    b6r7b_02a_odBoxOk 3
      ⟨1549, 1557, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_108 :
    b6r7b_02a_odBoxOk 3
      ⟨1557, 1565, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_109 :
    b6r7b_02a_odBoxOk 3
      ⟨1565, 1573, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_110 :
    b6r7b_02a_odBoxOk 3
      ⟨1573, 1581, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_111 :
    b6r7b_02a_odBoxOk 3
      ⟨1581, 1589, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_112 :
    b6r7b_02a_odBoxOk 3
      ⟨1589, 1605, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_113 :
    b6r7b_02a_odBoxOk 3
      ⟨1605, 1621, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_114 :
    b6r7b_02a_odBoxOk 3
      ⟨1621, 1637, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_115 :
    b6r7b_02a_odBoxOk 3
      ⟨1637, 1653, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_116 :
    b6r7b_02a_odBoxOk 3
      ⟨1653, 1669, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_117 :
    b6r7b_02a_odBoxOk 3
      ⟨1669, 1685, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_118 :
    b6r7b_02a_odBoxOk 3
      ⟨1685, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_119 :
    b6r7b_02a_odBoxOk 3
      ⟨1701, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_120 :
    b6r7b_02a_odBoxOk 3
      ⟨1717, 1733, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_121 :
    b6r7b_02a_odBoxOk 3
      ⟨1733, 1749, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_122 :
    b6r7b_02a_odBoxOk 3
      ⟨1749, 1765, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_123 :
    b6r7b_02a_odBoxOk 3
      ⟨1765, 1781, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_124 :
    b6r7b_02a_odBoxOk 3
      ⟨1781, 1797, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_125 :
    b6r7b_02a_odBoxOk 3
      ⟨1797, 1829, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_126 :
    b6r7b_02a_odBoxOk 3
      ⟨1829, 1861, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_127 :
    b6r7b_02a_odBoxOk 3
      ⟨1861, 1893, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_128 :
    b6r7b_02a_odBoxOk 3
      ⟨1893, 1925, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_129 :
    b6r7b_02a_odBoxOk 3
      ⟨1925, 1957, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_130 :
    b6r7b_02a_odBoxOk 3
      ⟨1957, 1989, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_131 :
    b6r7b_02a_odBoxOk 3
      ⟨1989, 2021, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_132 :
    b6r7b_02a_odBoxOk 3
      ⟨2021, 2053, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_133 :
    b6r7b_02a_odBoxOk 3
      ⟨2053, 2085, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_134 :
    b6r7b_02a_odBoxOk 3
      ⟨2085, 2117, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_135 :
    b6r7b_02a_odBoxOk 3
      ⟨2117, 2149, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_136 :
    b6r7b_02a_odBoxOk 3
      ⟨2149, 2181, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_137 :
    b6r7b_02a_odBoxOk 3
      ⟨2181, 2213, 256, 40, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_138 :
    b6r7b_02a_odBoxOk 3
      ⟨2213, 2245, 256, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_139 :
    b6r7b_02a_odBoxOk 3
      ⟨2245, 2277, 256, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_140 :
    b6r7b_02a_odBoxOk 3
      ⟨2277, 2309, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_141 :
    b6r7b_02a_odBoxOk 3
      ⟨2309, 2341, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_142 :
    b6r7b_02a_odBoxOk 3
      ⟨2341, 2405, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_143 :
    b6r7b_02a_odBoxOk 3
      ⟨2405, 2469, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_144 :
    b6r7b_02a_odBoxOk 3
      ⟨2469, 2533, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_145 :
    b6r7b_02a_odBoxOk 3
      ⟨2533, 2597, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_146 :
    b6r7b_02a_odBoxOk 3
      ⟨2597, 2661, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_147 :
    b6r7b_02a_odBoxOk 3
      ⟨2661, 2725, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_148 :
    b6r7b_02a_odBoxOk 3
      ⟨2725, 2789, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_149 :
    b6r7b_02a_odBoxOk 3
      ⟨2789, 2853, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_150 :
    b6r7b_02a_odBoxOk 3
      ⟨2853, 2917, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_151 :
    b6r7b_02a_odBoxOk 3
      ⟨2917, 2981, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_152 :
    b6r7b_02a_odBoxOk 3
      ⟨2981, 3045, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_153 :
    b6r7b_02a_odBoxOk 3
      ⟨3045, 3109, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_154 :
    b6r7b_02a_odBoxOk 3
      ⟨3109, 3173, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_155 :
    b6r7b_02a_odBoxOk 3
      ⟨3173, 3237, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_156 :
    b6r7b_02a_odBoxOk 3
      ⟨3237, 3301, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_157 :
    b6r7b_02a_odBoxOk 3
      ⟨3301, 3365, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_158 :
    b6r7b_02a_odBoxOk 3
      ⟨3365, 3429, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_159 :
    b6r7b_02a_odBoxOk 3
      ⟨3429, 3493, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_160 :
    b6r7b_02a_odBoxOk 3
      ⟨3493, 3557, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_161 :
    b6r7b_02a_odBoxOk 3
      ⟨3557, 3685, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_162 :
    b6r7b_02a_odBoxOk 3
      ⟨3685, 3813, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_163 :
    b6r7b_02a_odBoxOk 3
      ⟨3813, 3941, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_164 :
    b6r7b_02a_odBoxOk 3
      ⟨3941, 4069, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_165 :
    b6r7b_02a_odBoxOk 3
      ⟨4069, 4197, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_166 :
    b6r7b_02a_odBoxOk 3
      ⟨4197, 4325, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_167 :
    b6r7b_02a_odBoxOk 3
      ⟨4325, 4453, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_168 :
    b6r7b_02a_odBoxOk 3
      ⟨4453, 4581, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_169 :
    b6r7b_02a_odBoxOk 3
      ⟨4581, 4709, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_170 :
    b6r7b_02a_odBoxOk 3
      ⟨4709, 4837, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_171 :
    b6r7b_02a_odBoxOk 3
      ⟨4837, 4965, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_172 :
    b6r7b_02a_odBoxOk 3
      ⟨4965, 5093, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_173 :
    b6r7b_02a_odBoxOk 3
      ⟨5093, 5221, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_174 :
    b6r7b_02a_odBoxOk 3
      ⟨5221, 5477, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_175 :
    b6r7b_02a_odBoxOk 3
      ⟨5477, 5733, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_176 :
    b6r7b_02a_odBoxOk 3
      ⟨5733, 5989, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_177 :
    b6r7b_02a_odBoxOk 3
      ⟨5989, 6245, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_178 :
    b6r7b_02a_odBoxOk 3
      ⟨6245, 6501, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_179 :
    b6r7b_02a_odBoxOk 3
      ⟨6501, 6757, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_180 :
    b6r7b_02a_odBoxOk 3
      ⟨6757, 7013, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_181 :
    b6r7b_02a_odBoxOk 3
      ⟨7013, 7269, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_182 :
    b6r7b_02a_odBoxOk 3
      ⟨7269, 7525, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_183 :
    b6r7b_02a_odBoxOk 3
      ⟨7525, 7781, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_184 :
    b6r7b_02a_odBoxOk 3
      ⟨7781, 8037, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_185 :
    b6r7b_02a_odBoxOk 3
      ⟨8037, 8549, 256, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_186 :
    b6r7b_02a_odBoxOk 3
      ⟨8549, 9061, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_187 :
    b6r7b_02a_odBoxOk 3
      ⟨9061, 9573, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_188 :
    b6r7b_02a_odBoxOk 3
      ⟨9573, 10085, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_189 :
    b6r7b_02a_odBoxOk 3
      ⟨10085, 10597, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_190 :
    b6r7b_02a_odBoxOk 3
      ⟨10597, 11109, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_191 :
    b6r7b_02a_odBoxOk 3
      ⟨11109, 11621, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_192 :
    b6r7b_02a_odBoxOk 3
      ⟨11621, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      1225 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      4 1 (b6r7b_02a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_59 <|
  hr
private theorem b6r7b_02a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      1717 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      1225 256 (b6r7b_02a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_119 <|
  hr
private theorem b6r7b_02a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      6757 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      1717 256 (b6r7b_02a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_179 <|
  hr
private theorem b6r7b_02a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      6757 256 b6r7b_02a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02a_od3_192 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_02a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02a_pPos b6r7b_02a_pNeg b6r7b_02a_pPosCol b6r7b_02a_pNegCol
      103610 103645 279970 279983 200000 3
      48 1
      4 1 b6r7b_02a_od3_boxes = true :=
  b6r7b_02a_od3_ok_s0 <|
  b6r7b_02a_od3_ok_s1 <|
  b6r7b_02a_od3_ok_s2 <|
  b6r7b_02a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
