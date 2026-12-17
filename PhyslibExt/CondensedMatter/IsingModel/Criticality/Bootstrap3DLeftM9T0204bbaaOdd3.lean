/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbaaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.516875]x[1.386,1.38625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t02_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbaa_od3_0 :
    m9t02_04bbaa_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_1 :
    m9t02_04bbaa_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_2 :
    m9t02_04bbaa_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_3 :
    m9t02_04bbaa_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_4 :
    m9t02_04bbaa_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_5 :
    m9t02_04bbaa_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_6 :
    m9t02_04bbaa_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_7 :
    m9t02_04bbaa_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_8 :
    m9t02_04bbaa_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_9 :
    m9t02_04bbaa_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_10 :
    m9t02_04bbaa_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_11 :
    m9t02_04bbaa_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_12 :
    m9t02_04bbaa_odBoxOk 3
      ⟨279, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_13 :
    m9t02_04bbaa_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_14 :
    m9t02_04bbaa_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_15 :
    m9t02_04bbaa_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_16 :
    m9t02_04bbaa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_17 :
    m9t02_04bbaa_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_18 :
    m9t02_04bbaa_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_19 :
    m9t02_04bbaa_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_20 :
    m9t02_04bbaa_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_21 :
    m9t02_04bbaa_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_22 :
    m9t02_04bbaa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_23 :
    m9t02_04bbaa_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_24 :
    m9t02_04bbaa_odBoxOk 3
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_25 :
    m9t02_04bbaa_odBoxOk 3
      ⟨581, 582, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_26 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1164, 1165, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_27 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_28 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1166, 1167, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_29 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1167, 1168, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_30 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1168, 1169, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_31 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1169, 1170, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_32 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1170, 1171, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_33 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_34 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_35 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_36 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1174, 1175, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_37 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1175, 1176, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_38 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_39 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_40 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_41 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_42 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_43 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_44 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_45 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_46 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_47 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_48 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_49 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_50 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_51 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1189, 1190, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_52 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_53 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1191, 1193, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_54 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_55 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_56 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_57 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_58 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_59 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_60 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_61 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_62 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_63 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_64 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_65 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_66 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1217, 1221, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_67 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1221, 1225, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_68 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_69 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_70 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_71 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_72 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_73 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_74 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_75 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_76 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_77 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_78 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_79 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_80 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_81 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_82 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_83 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_84 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1289, 1293, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_85 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1293, 1297, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_86 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1297, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_87 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1301, 1305, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_88 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1305, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_89 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1309, 1313, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_90 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1313, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_91 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1317, 1321, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_92 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1321, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_93 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1325, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_94 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1329, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_95 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1333, 1337, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_96 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1337, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_97 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1341, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_98 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1345, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_99 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1349, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_100 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1353, 1357, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_101 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1357, 1361, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_102 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1361, 1365, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_103 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1365, 1369, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_104 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1369, 1373, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_105 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1373, 1377, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_106 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1377, 1381, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_107 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1381, 1385, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_108 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1385, 1389, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_109 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1389, 1393, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_110 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1393, 1397, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_111 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1397, 1401, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_112 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1401, 1405, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_113 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1405, 1409, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_114 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1409, 1413, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_115 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1413, 1417, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_116 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1417, 1421, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_117 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1421, 1425, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_118 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1425, 1429, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_119 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1429, 1433, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_120 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1433, 1437, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_121 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1437, 1441, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_122 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1441, 1445, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_123 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1445, 1449, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_124 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1449, 1453, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_125 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1453, 1457, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_126 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1457, 1461, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_127 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1461, 1469, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_128 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1469, 1477, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_129 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1477, 1485, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_130 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1485, 1493, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_131 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1493, 1501, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_132 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1501, 1509, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_133 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1509, 1517, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_134 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1517, 1525, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_135 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1525, 1533, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_136 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1533, 1541, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_137 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1541, 1549, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_138 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1549, 1557, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_139 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1557, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_140 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1573, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_141 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1589, 1605, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_142 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1605, 1621, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_143 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1621, 1637, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_144 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1637, 1653, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_145 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1653, 1669, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_146 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1669, 1685, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_147 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1685, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_148 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1701, 1717, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_149 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1717, 1733, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_150 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1733, 1749, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_151 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1749, 1781, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_152 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1781, 1813, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_153 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1813, 1845, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_154 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1845, 1877, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_155 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1877, 1909, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_156 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1909, 1941, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_157 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1941, 1973, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_158 :
    m9t02_04bbaa_odBoxOk 3
      ⟨1973, 2005, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_159 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2005, 2037, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_160 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2037, 2069, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_161 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2069, 2101, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_162 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2101, 2133, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_163 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2133, 2165, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_164 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2165, 2197, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_165 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2197, 2229, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_166 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2229, 2261, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_167 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2261, 2325, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_168 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2325, 2389, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_169 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2389, 2453, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_170 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2453, 2517, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_171 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2517, 2581, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_172 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2581, 2645, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_173 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2645, 2709, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_174 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2709, 2773, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_175 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2773, 2837, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_176 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2837, 2901, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_177 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2901, 2965, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_178 :
    m9t02_04bbaa_odBoxOk 3
      ⟨2965, 3029, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_179 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3029, 3093, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_180 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3093, 3157, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_181 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3157, 3221, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_182 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3221, 3285, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_183 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3285, 3349, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_184 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3349, 3413, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_185 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3413, 3477, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_186 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3477, 3541, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_187 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3541, 3605, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_188 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3605, 3669, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_189 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3669, 3797, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_190 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3797, 3925, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_191 :
    m9t02_04bbaa_odBoxOk 3
      ⟨3925, 4053, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_192 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4053, 4181, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_193 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4181, 4309, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_194 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4309, 4437, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_195 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4437, 4565, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_196 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4565, 4693, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_197 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4693, 4821, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_198 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4821, 4949, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_199 :
    m9t02_04bbaa_odBoxOk 3
      ⟨4949, 5077, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_200 :
    m9t02_04bbaa_odBoxOk 3
      ⟨5077, 5205, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_201 :
    m9t02_04bbaa_odBoxOk 3
      ⟨5205, 5333, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_202 :
    m9t02_04bbaa_odBoxOk 3
      ⟨5333, 5461, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_203 :
    m9t02_04bbaa_odBoxOk 3
      ⟨5461, 5717, 256, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_204 :
    m9t02_04bbaa_odBoxOk 3
      ⟨5717, 5973, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_205 :
    m9t02_04bbaa_odBoxOk 3
      ⟨5973, 6229, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_206 :
    m9t02_04bbaa_odBoxOk 3
      ⟨6229, 6485, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_207 :
    m9t02_04bbaa_odBoxOk 3
      ⟨6485, 6741, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_208 :
    m9t02_04bbaa_odBoxOk 3
      ⟨6741, 6997, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_209 :
    m9t02_04bbaa_odBoxOk 3
      ⟨6997, 7253, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_210 :
    m9t02_04bbaa_odBoxOk 3
      ⟨7253, 7509, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_211 :
    m9t02_04bbaa_odBoxOk 3
      ⟨7509, 7765, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_212 :
    m9t02_04bbaa_odBoxOk 3
      ⟨7765, 8021, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_213 :
    m9t02_04bbaa_odBoxOk 3
      ⟨8021, 8277, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_214 :
    m9t02_04bbaa_odBoxOk 3
      ⟨8277, 8533, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_215 :
    m9t02_04bbaa_odBoxOk 3
      ⟨8533, 9045, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_216 :
    m9t02_04bbaa_odBoxOk 3
      ⟨9045, 9557, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_217 :
    m9t02_04bbaa_odBoxOk 3
      ⟨9557, 10069, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_218 :
    m9t02_04bbaa_odBoxOk 3
      ⟨10069, 10581, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_219 :
    m9t02_04bbaa_odBoxOk 3
      ⟨10581, 11093, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_220 :
    m9t02_04bbaa_odBoxOk 3
      ⟨11093, 11605, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_221 :
    m9t02_04bbaa_odBoxOk 3
      ⟨11605, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      1205 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      4 1 (m9t02_04bbaa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_59 <|
  hr
private theorem m9t02_04bbaa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      1433 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      1205 256 (m9t02_04bbaa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_119 <|
  hr
private theorem m9t02_04bbaa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      3093 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      1433 256 (m9t02_04bbaa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_179 <|
  hr
private theorem m9t02_04bbaa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      3093 256 m9t02_04bbaa_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od3_221 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04bbaa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 3
      48 1
      4 1 m9t02_04bbaa_od3_boxes = true :=
  m9t02_04bbaa_od3_ok_s0 <|
  m9t02_04bbaa_od3_ok_s1 <|
  m9t02_04bbaa_od3_ok_s2 <|
  m9t02_04bbaa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
