/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.39975,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t08_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07bbb_od3_0 :
    m9t08_07bbb_odBoxOk 3
      ⟨256, 257, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_1 :
    m9t08_07bbb_odBoxOk 3
      ⟨257, 259, 64, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_2 :
    m9t08_07bbb_odBoxOk 3
      ⟨259, 261, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_3 :
    m9t08_07bbb_odBoxOk 3
      ⟨261, 263, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_4 :
    m9t08_07bbb_odBoxOk 3
      ⟨263, 265, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_5 :
    m9t08_07bbb_odBoxOk 3
      ⟨265, 267, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_6 :
    m9t08_07bbb_odBoxOk 3
      ⟨267, 269, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_7 :
    m9t08_07bbb_odBoxOk 3
      ⟨269, 271, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_8 :
    m9t08_07bbb_odBoxOk 3
      ⟨271, 273, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_9 :
    m9t08_07bbb_odBoxOk 3
      ⟨273, 275, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_10 :
    m9t08_07bbb_odBoxOk 3
      ⟨275, 277, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_11 :
    m9t08_07bbb_odBoxOk 3
      ⟨277, 279, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_12 :
    m9t08_07bbb_odBoxOk 3
      ⟨279, 281, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_13 :
    m9t08_07bbb_odBoxOk 3
      ⟨281, 283, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_14 :
    m9t08_07bbb_odBoxOk 3
      ⟨283, 285, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_15 :
    m9t08_07bbb_odBoxOk 3
      ⟨285, 287, 64, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_16 :
    m9t08_07bbb_odBoxOk 3
      ⟨287, 288, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_17 :
    m9t08_07bbb_odBoxOk 3
      ⟨576, 577, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_18 :
    m9t08_07bbb_odBoxOk 3
      ⟨577, 578, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_19 :
    m9t08_07bbb_odBoxOk 3
      ⟨578, 579, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_20 :
    m9t08_07bbb_odBoxOk 3
      ⟨579, 580, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_21 :
    m9t08_07bbb_odBoxOk 3
      ⟨580, 581, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_22 :
    m9t08_07bbb_odBoxOk 3
      ⟨581, 582, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_23 :
    m9t08_07bbb_odBoxOk 3
      ⟨582, 583, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_24 :
    m9t08_07bbb_odBoxOk 3
      ⟨583, 584, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_25 :
    m9t08_07bbb_odBoxOk 3
      ⟨584, 585, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_26 :
    m9t08_07bbb_odBoxOk 3
      ⟨585, 586, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_27 :
    m9t08_07bbb_odBoxOk 3
      ⟨586, 587, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_28 :
    m9t08_07bbb_odBoxOk 3
      ⟨587, 588, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_29 :
    m9t08_07bbb_odBoxOk 3
      ⟨588, 589, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_30 :
    m9t08_07bbb_odBoxOk 3
      ⟨589, 590, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_31 :
    m9t08_07bbb_odBoxOk 3
      ⟨1180, 1181, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_32 :
    m9t08_07bbb_odBoxOk 3
      ⟨1181, 1182, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_33 :
    m9t08_07bbb_odBoxOk 3
      ⟨1182, 1183, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_34 :
    m9t08_07bbb_odBoxOk 3
      ⟨1183, 1184, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_35 :
    m9t08_07bbb_odBoxOk 3
      ⟨1184, 1185, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_36 :
    m9t08_07bbb_odBoxOk 3
      ⟨1185, 1186, 256, 62, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_37 :
    m9t08_07bbb_odBoxOk 3
      ⟨1186, 1187, 256, 62, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_38 :
    m9t08_07bbb_odBoxOk 3
      ⟨1187, 1188, 256, 62, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_39 :
    m9t08_07bbb_odBoxOk 3
      ⟨1188, 1189, 256, 62, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_40 :
    m9t08_07bbb_odBoxOk 3
      ⟨1189, 1190, 256, 62, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_41 :
    m9t08_07bbb_odBoxOk 3
      ⟨1190, 1191, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_42 :
    m9t08_07bbb_odBoxOk 3
      ⟨1191, 1192, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_43 :
    m9t08_07bbb_odBoxOk 3
      ⟨1192, 1193, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_44 :
    m9t08_07bbb_odBoxOk 3
      ⟨1193, 1194, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_45 :
    m9t08_07bbb_odBoxOk 3
      ⟨1194, 1195, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_46 :
    m9t08_07bbb_odBoxOk 3
      ⟨1195, 1197, 256, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_47 :
    m9t08_07bbb_odBoxOk 3
      ⟨1197, 1199, 256, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_48 :
    m9t08_07bbb_odBoxOk 3
      ⟨1199, 1201, 256, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_49 :
    m9t08_07bbb_odBoxOk 3
      ⟨1201, 1203, 256, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_50 :
    m9t08_07bbb_odBoxOk 3
      ⟨1203, 1205, 256, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_51 :
    m9t08_07bbb_odBoxOk 3
      ⟨1205, 1207, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_52 :
    m9t08_07bbb_odBoxOk 3
      ⟨1207, 1209, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_53 :
    m9t08_07bbb_odBoxOk 3
      ⟨1209, 1213, 256, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_54 :
    m9t08_07bbb_odBoxOk 3
      ⟨1213, 1217, 256, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_55 :
    m9t08_07bbb_odBoxOk 3
      ⟨1217, 1221, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_56 :
    m9t08_07bbb_odBoxOk 3
      ⟨1221, 1225, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_57 :
    m9t08_07bbb_odBoxOk 3
      ⟨1225, 1229, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_58 :
    m9t08_07bbb_odBoxOk 3
      ⟨1229, 1233, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_59 :
    m9t08_07bbb_odBoxOk 3
      ⟨1233, 1237, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_60 :
    m9t08_07bbb_odBoxOk 3
      ⟨1237, 1241, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_61 :
    m9t08_07bbb_odBoxOk 3
      ⟨1241, 1249, 256, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_62 :
    m9t08_07bbb_odBoxOk 3
      ⟨1249, 1257, 256, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_63 :
    m9t08_07bbb_odBoxOk 3
      ⟨1257, 1265, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_64 :
    m9t08_07bbb_odBoxOk 3
      ⟨1265, 1273, 256, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_65 :
    m9t08_07bbb_odBoxOk 3
      ⟨1273, 1281, 256, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_66 :
    m9t08_07bbb_odBoxOk 3
      ⟨1281, 1289, 256, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_67 :
    m9t08_07bbb_odBoxOk 3
      ⟨1289, 1297, 256, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_68 :
    m9t08_07bbb_odBoxOk 3
      ⟨1297, 1305, 256, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_69 :
    m9t08_07bbb_odBoxOk 3
      ⟨1305, 1313, 256, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_70 :
    m9t08_07bbb_odBoxOk 3
      ⟨1313, 1329, 256, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_71 :
    m9t08_07bbb_odBoxOk 3
      ⟨1329, 1345, 256, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_72 :
    m9t08_07bbb_odBoxOk 3
      ⟨1345, 1361, 256, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_73 :
    m9t08_07bbb_odBoxOk 3
      ⟨1361, 1377, 256, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_74 :
    m9t08_07bbb_odBoxOk 3
      ⟨1377, 1393, 256, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_75 :
    m9t08_07bbb_odBoxOk 3
      ⟨1393, 1409, 256, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_76 :
    m9t08_07bbb_odBoxOk 3
      ⟨1409, 1425, 256, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_77 :
    m9t08_07bbb_odBoxOk 3
      ⟨1425, 1441, 256, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_78 :
    m9t08_07bbb_odBoxOk 3
      ⟨1441, 1457, 256, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_79 :
    m9t08_07bbb_odBoxOk 3
      ⟨1457, 1473, 256, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_80 :
    m9t08_07bbb_odBoxOk 3
      ⟨1473, 1489, 256, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_81 :
    m9t08_07bbb_odBoxOk 3
      ⟨1489, 1505, 256, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_82 :
    m9t08_07bbb_odBoxOk 3
      ⟨1505, 1537, 256, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_83 :
    m9t08_07bbb_odBoxOk 3
      ⟨1537, 1569, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_84 :
    m9t08_07bbb_odBoxOk 3
      ⟨1569, 1601, 256, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_85 :
    m9t08_07bbb_odBoxOk 3
      ⟨1601, 1633, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_86 :
    m9t08_07bbb_odBoxOk 3
      ⟨1633, 1665, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_87 :
    m9t08_07bbb_odBoxOk 3
      ⟨1665, 1697, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_88 :
    m9t08_07bbb_odBoxOk 3
      ⟨1697, 1729, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_89 :
    m9t08_07bbb_odBoxOk 3
      ⟨1729, 1761, 256, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_90 :
    m9t08_07bbb_odBoxOk 3
      ⟨1761, 1793, 256, 54, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_91 :
    m9t08_07bbb_odBoxOk 3
      ⟨1793, 1825, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_92 :
    m9t08_07bbb_odBoxOk 3
      ⟨1825, 1857, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_93 :
    m9t08_07bbb_odBoxOk 3
      ⟨1857, 1889, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_94 :
    m9t08_07bbb_odBoxOk 3
      ⟨1889, 1921, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_95 :
    m9t08_07bbb_odBoxOk 3
      ⟨1921, 1953, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_96 :
    m9t08_07bbb_odBoxOk 3
      ⟨1953, 1985, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_97 :
    m9t08_07bbb_odBoxOk 3
      ⟨1985, 2017, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_98 :
    m9t08_07bbb_odBoxOk 3
      ⟨2017, 2049, 256, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_99 :
    m9t08_07bbb_odBoxOk 3
      ⟨2049, 2081, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_100 :
    m9t08_07bbb_odBoxOk 3
      ⟨2081, 2113, 256, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_101 :
    m9t08_07bbb_odBoxOk 3
      ⟨2113, 2145, 256, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_102 :
    m9t08_07bbb_odBoxOk 3
      ⟨2145, 2177, 256, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_103 :
    m9t08_07bbb_odBoxOk 3
      ⟨2177, 2209, 256, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_104 :
    m9t08_07bbb_odBoxOk 3
      ⟨2209, 2241, 256, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_105 :
    m9t08_07bbb_odBoxOk 3
      ⟨2241, 2273, 256, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_106 :
    m9t08_07bbb_odBoxOk 3
      ⟨2273, 2305, 256, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_107 :
    m9t08_07bbb_odBoxOk 3
      ⟨2305, 2337, 256, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_108 :
    m9t08_07bbb_odBoxOk 3
      ⟨2337, 2369, 256, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_109 :
    m9t08_07bbb_odBoxOk 3
      ⟨2369, 2401, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_110 :
    m9t08_07bbb_odBoxOk 3
      ⟨2401, 2433, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_111 :
    m9t08_07bbb_odBoxOk 3
      ⟨2433, 2465, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_112 :
    m9t08_07bbb_odBoxOk 3
      ⟨2465, 2497, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_113 :
    m9t08_07bbb_odBoxOk 3
      ⟨2497, 2529, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_114 :
    m9t08_07bbb_odBoxOk 3
      ⟨2529, 2561, 256, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_115 :
    m9t08_07bbb_odBoxOk 3
      ⟨2561, 2593, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_116 :
    m9t08_07bbb_odBoxOk 3
      ⟨2593, 2625, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_117 :
    m9t08_07bbb_odBoxOk 3
      ⟨2625, 2657, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_118 :
    m9t08_07bbb_odBoxOk 3
      ⟨2657, 2689, 256, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_119 :
    m9t08_07bbb_odBoxOk 3
      ⟨2689, 2721, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_120 :
    m9t08_07bbb_odBoxOk 3
      ⟨2721, 2737, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_121 :
    m9t08_07bbb_odBoxOk 3
      ⟨2737, 2753, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_122 :
    m9t08_07bbb_odBoxOk 3
      ⟨2753, 2769, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_123 :
    m9t08_07bbb_odBoxOk 3
      ⟨2769, 2785, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_124 :
    m9t08_07bbb_odBoxOk 3
      ⟨2785, 2801, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_125 :
    m9t08_07bbb_odBoxOk 3
      ⟨2801, 2817, 256, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_126 :
    m9t08_07bbb_odBoxOk 3
      ⟨2817, 2833, 256, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_127 :
    m9t08_07bbb_odBoxOk 3
      ⟨2833, 2849, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_128 :
    m9t08_07bbb_odBoxOk 3
      ⟨2849, 2865, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_129 :
    m9t08_07bbb_odBoxOk 3
      ⟨2865, 2881, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_130 :
    m9t08_07bbb_odBoxOk 3
      ⟨2881, 2897, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_131 :
    m9t08_07bbb_odBoxOk 3
      ⟨2897, 2913, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_132 :
    m9t08_07bbb_odBoxOk 3
      ⟨2913, 2929, 256, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_133 :
    m9t08_07bbb_odBoxOk 3
      ⟨2929, 2937, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_134 :
    m9t08_07bbb_odBoxOk 3
      ⟨2937, 2945, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_135 :
    m9t08_07bbb_odBoxOk 3
      ⟨2945, 2953, 256, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_136 :
    m9t08_07bbb_odBoxOk 3
      ⟨2953, 2961, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_137 :
    m9t08_07bbb_odBoxOk 3
      ⟨2961, 2969, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_138 :
    m9t08_07bbb_odBoxOk 3
      ⟨2969, 2977, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_139 :
    m9t08_07bbb_odBoxOk 3
      ⟨2977, 2985, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_140 :
    m9t08_07bbb_odBoxOk 3
      ⟨2985, 2989, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_141 :
    m9t08_07bbb_odBoxOk 3
      ⟨2989, 2993, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_142 :
    m9t08_07bbb_odBoxOk 3
      ⟨2993, 2997, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_143 :
    m9t08_07bbb_odBoxOk 3
      ⟨2997, 3001, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_144 :
    m9t08_07bbb_odBoxOk 3
      ⟨3001, 3005, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_145 :
    m9t08_07bbb_odBoxOk 3
      ⟨3005, 3009, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_146 :
    m9t08_07bbb_odBoxOk 3
      ⟨3009, 3013, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_147 :
    m9t08_07bbb_odBoxOk 3
      ⟨3013, 3017, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_148 :
    m9t08_07bbb_odBoxOk 3
      ⟨3017, 3021, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_149 :
    m9t08_07bbb_odBoxOk 3
      ⟨3021, 3025, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_150 :
    m9t08_07bbb_odBoxOk 3
      ⟨3025, 3029, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_151 :
    m9t08_07bbb_odBoxOk 3
      ⟨3029, 3033, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_152 :
    m9t08_07bbb_odBoxOk 3
      ⟨3033, 3037, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_153 :
    m9t08_07bbb_odBoxOk 3
      ⟨3037, 3041, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_154 :
    m9t08_07bbb_odBoxOk 3
      ⟨3041, 3049, 256, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_155 :
    m9t08_07bbb_odBoxOk 3
      ⟨3049, 3057, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_156 :
    m9t08_07bbb_odBoxOk 3
      ⟨3057, 3065, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_157 :
    m9t08_07bbb_odBoxOk 3
      ⟨3065, 3073, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_158 :
    m9t08_07bbb_odBoxOk 3
      ⟨3073, 3081, 256, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_159 :
    m9t08_07bbb_odBoxOk 3
      ⟨3081, 3089, 256, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_160 :
    m9t08_07bbb_odBoxOk 3
      ⟨3089, 3097, 256, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_161 :
    m9t08_07bbb_odBoxOk 3
      ⟨3097, 3113, 256, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_162 :
    m9t08_07bbb_odBoxOk 3
      ⟨3113, 3129, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_163 :
    m9t08_07bbb_odBoxOk 3
      ⟨3129, 3145, 256, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_164 :
    m9t08_07bbb_odBoxOk 3
      ⟨3145, 3161, 256, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_165 :
    m9t08_07bbb_odBoxOk 3
      ⟨3161, 3177, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_166 :
    m9t08_07bbb_odBoxOk 3
      ⟨3177, 3193, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_167 :
    m9t08_07bbb_odBoxOk 3
      ⟨3193, 3209, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_168 :
    m9t08_07bbb_odBoxOk 3
      ⟨3209, 3225, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_169 :
    m9t08_07bbb_odBoxOk 3
      ⟨3225, 3241, 256, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_170 :
    m9t08_07bbb_odBoxOk 3
      ⟨3241, 3273, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_171 :
    m9t08_07bbb_odBoxOk 3
      ⟨3273, 3305, 256, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_172 :
    m9t08_07bbb_odBoxOk 3
      ⟨3305, 3337, 256, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_173 :
    m9t08_07bbb_odBoxOk 3
      ⟨3337, 3369, 256, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_174 :
    m9t08_07bbb_odBoxOk 3
      ⟨3369, 3401, 256, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_175 :
    m9t08_07bbb_odBoxOk 3
      ⟨3401, 3433, 256, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_176 :
    m9t08_07bbb_odBoxOk 3
      ⟨3433, 3465, 256, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_177 :
    m9t08_07bbb_odBoxOk 3
      ⟨3465, 3497, 256, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_178 :
    m9t08_07bbb_odBoxOk 3
      ⟨3497, 3529, 256, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_179 :
    m9t08_07bbb_odBoxOk 3
      ⟨3529, 3561, 256, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_180 :
    m9t08_07bbb_odBoxOk 3
      ⟨3561, 3593, 256, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_181 :
    m9t08_07bbb_odBoxOk 3
      ⟨3593, 3657, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_182 :
    m9t08_07bbb_odBoxOk 3
      ⟨3657, 3721, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_183 :
    m9t08_07bbb_odBoxOk 3
      ⟨3721, 3785, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_184 :
    m9t08_07bbb_odBoxOk 3
      ⟨3785, 3849, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_185 :
    m9t08_07bbb_odBoxOk 3
      ⟨3849, 3913, 256, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_186 :
    m9t08_07bbb_odBoxOk 3
      ⟨3913, 3977, 256, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_187 :
    m9t08_07bbb_odBoxOk 3
      ⟨3977, 4041, 256, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_188 :
    m9t08_07bbb_odBoxOk 3
      ⟨4041, 4105, 256, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_189 :
    m9t08_07bbb_odBoxOk 3
      ⟨4105, 4169, 256, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_190 :
    m9t08_07bbb_odBoxOk 3
      ⟨4169, 4233, 256, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_191 :
    m9t08_07bbb_odBoxOk 3
      ⟨4233, 4297, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_192 :
    m9t08_07bbb_odBoxOk 3
      ⟨4297, 4361, 256, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_193 :
    m9t08_07bbb_odBoxOk 3
      ⟨4361, 4425, 256, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_194 :
    m9t08_07bbb_odBoxOk 3
      ⟨4425, 4553, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_195 :
    m9t08_07bbb_odBoxOk 3
      ⟨4553, 4681, 256, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_196 :
    m9t08_07bbb_odBoxOk 3
      ⟨4681, 4809, 256, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_197 :
    m9t08_07bbb_odBoxOk 3
      ⟨4809, 4937, 256, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_198 :
    m9t08_07bbb_odBoxOk 3
      ⟨4937, 5065, 256, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_199 :
    m9t08_07bbb_odBoxOk 3
      ⟨5065, 5193, 256, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_200 :
    m9t08_07bbb_odBoxOk 3
      ⟨5193, 5321, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_201 :
    m9t08_07bbb_odBoxOk 3
      ⟨5321, 5449, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_202 :
    m9t08_07bbb_odBoxOk 3
      ⟨5449, 5577, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_203 :
    m9t08_07bbb_odBoxOk 3
      ⟨5577, 5705, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_204 :
    m9t08_07bbb_odBoxOk 3
      ⟨5705, 5833, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_205 :
    m9t08_07bbb_odBoxOk 3
      ⟨5833, 5961, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_206 :
    m9t08_07bbb_odBoxOk 3
      ⟨5961, 6089, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_207 :
    m9t08_07bbb_odBoxOk 3
      ⟨6089, 6345, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_208 :
    m9t08_07bbb_odBoxOk 3
      ⟨6345, 6601, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_209 :
    m9t08_07bbb_odBoxOk 3
      ⟨6601, 6857, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_210 :
    m9t08_07bbb_odBoxOk 3
      ⟨6857, 7113, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_211 :
    m9t08_07bbb_odBoxOk 3
      ⟨7113, 7369, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_212 :
    m9t08_07bbb_odBoxOk 3
      ⟨7369, 7625, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_213 :
    m9t08_07bbb_odBoxOk 3
      ⟨7625, 7881, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_214 :
    m9t08_07bbb_odBoxOk 3
      ⟨7881, 8137, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_215 :
    m9t08_07bbb_odBoxOk 3
      ⟨8137, 8393, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_216 :
    m9t08_07bbb_odBoxOk 3
      ⟨8393, 8649, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_217 :
    m9t08_07bbb_odBoxOk 3
      ⟨8649, 8905, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_218 :
    m9t08_07bbb_odBoxOk 3
      ⟨8905, 9161, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_219 :
    m9t08_07bbb_odBoxOk 3
      ⟨9161, 9417, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_220 :
    m9t08_07bbb_odBoxOk 3
      ⟨9417, 9929, 256, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_221 :
    m9t08_07bbb_odBoxOk 3
      ⟨9929, 10441, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_222 :
    m9t08_07bbb_odBoxOk 3
      ⟨10441, 10953, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_223 :
    m9t08_07bbb_odBoxOk 3
      ⟨10953, 11465, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_224 :
    m9t08_07bbb_odBoxOk 3
      ⟨11465, 11977, 256, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_225 :
    m9t08_07bbb_odBoxOk 3
      ⟨11977, 12489, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_226 :
    m9t08_07bbb_odBoxOk 3
      ⟨12489, 13001, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_227 :
    m9t08_07bbb_odBoxOk 3
      ⟨13001, 13513, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_228 :
    m9t08_07bbb_odBoxOk 3
      ⟨13513, 14025, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_229 :
    m9t08_07bbb_odBoxOk 3
      ⟨14025, 14537, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_230 :
    m9t08_07bbb_odBoxOk 3
      ⟨14537, 15360, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      1237 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      4 1 (m9t08_07bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_59 <|
  hr
private theorem m9t08_07bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      2721 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      1237 256 (m9t08_07bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_119 <|
  hr
private theorem m9t08_07bbb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      3561 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      2721 256 (m9t08_07bbb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_179 <|
  hr
private theorem m9t08_07bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      3561 256 m9t08_07bbb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bbb_od3_230 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_07bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bbb_pPos m9t08_07bbb_pNeg m9t08_07bbb_pPosCol m9t08_07bbb_pNegCol
      2067 2068 5599 5600 4000 3
      60 1
      4 1 m9t08_07bbb_od3_boxes = true :=
  m9t08_07bbb_od3_ok_s0 <|
  m9t08_07bbb_od3_ok_s1 <|
  m9t08_07bbb_od3_ok_s2 <|
  m9t08_07bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
