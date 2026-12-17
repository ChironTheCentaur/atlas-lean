/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T500bbCore

/-!
# Mixed Odd Chunk 3 for `[0.514625,0.515]x[1.371375,1.372]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7hr2t5_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t5_00bb_od3_0 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_1 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_2 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_3 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_4 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_5 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_6 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_7 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_8 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_9 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_10 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_11 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_12 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_13 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_14 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_15 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_16 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_17 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_18 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_19 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_20 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_21 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_22 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_23 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_24 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_25 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_26 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_27 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_28 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨585, 586, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_29 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_30 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_31 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_32 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_33 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_34 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1177, 1179, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_35 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1179, 1181, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_36 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1181, 1183, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_37 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1183, 1185, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_38 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1185, 1187, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_39 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1187, 1189, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_40 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1189, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_41 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1191, 1193, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_42 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1193, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_43 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_44 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1197, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_45 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1199, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_46 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1201, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_47 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1203, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_48 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1207, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_49 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1211, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_50 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1215, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_51 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1219, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_52 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1223, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_53 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1227, 1231, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_54 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1231, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_55 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1235, 1239, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_56 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1239, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_57 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1243, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_58 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1251, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_59 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1259, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_60 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1267, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_61 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1275, 1283, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_62 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1283, 1291, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_63 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1291, 1299, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_64 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1299, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_65 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1307, 1315, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_66 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1315, 1323, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_67 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1323, 1331, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_68 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1331, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_69 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1347, 1363, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_70 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1363, 1379, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_71 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1379, 1395, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_72 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1395, 1411, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_73 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1411, 1427, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_74 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1427, 1443, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_75 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1443, 1459, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_76 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1459, 1475, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_77 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1475, 1491, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_78 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1491, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_79 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1523, 1555, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_80 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1555, 1587, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_81 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1587, 1619, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_82 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1619, 1651, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_83 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1651, 1683, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_84 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1683, 1715, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_85 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1715, 1747, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_86 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1747, 1779, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_87 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1779, 1843, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_88 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1843, 1907, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_89 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1907, 1971, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_90 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨1971, 2035, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_91 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2035, 2099, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_92 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2099, 2163, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_93 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2163, 2227, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_94 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2227, 2291, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_95 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2291, 2355, 256, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_96 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2355, 2419, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_97 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2419, 2547, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_98 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2547, 2675, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_99 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2675, 2803, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_100 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2803, 2931, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_101 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨2931, 3059, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_102 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨3059, 3187, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_103 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨3187, 3315, 256, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_104 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨3315, 3443, 256, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_105 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨3443, 3571, 256, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_106 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨3571, 3699, 256, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_107 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨3699, 3955, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_108 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨3955, 4211, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_109 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨4211, 4467, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_110 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨4467, 4723, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_111 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨4723, 4979, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_112 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨4979, 5235, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_113 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨5235, 5491, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_114 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨5491, 5747, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_115 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨5747, 6003, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_116 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨6003, 6259, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_117 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨6259, 6515, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_118 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨6515, 7027, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_119 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨7027, 7539, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_120 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨7539, 8051, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_121 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨8051, 8563, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_122 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨8563, 9075, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_123 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨9075, 9587, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_124 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨9587, 10099, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_125 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨10099, 10611, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_126 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨10611, 11123, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_127 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨11123, 11635, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_128 :
    m7hr2t5_00bb_odBoxOk 3
      ⟨11635, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t5_00bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00bb_pPos m7hr2t5_00bb_pNeg m7hr2t5_00bb_pPosCol m7hr2t5_00bb_pNegCol
      4117 4120 10971 10976 8000 3
      48 1
      1267 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00bb_pPos m7hr2t5_00bb_pNeg m7hr2t5_00bb_pPosCol m7hr2t5_00bb_pNegCol
      4117 4120 10971 10976 8000 3
      48 1
      4 1 (m7hr2t5_00bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_59 <|
  hr
private theorem m7hr2t5_00bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00bb_pPos m7hr2t5_00bb_pNeg m7hr2t5_00bb_pPosCol m7hr2t5_00bb_pNegCol
      4117 4120 10971 10976 8000 3
      48 1
      7539 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00bb_pPos m7hr2t5_00bb_pNeg m7hr2t5_00bb_pPosCol m7hr2t5_00bb_pNegCol
      4117 4120 10971 10976 8000 3
      48 1
      1267 256 (m7hr2t5_00bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_119 <|
  hr
private theorem m7hr2t5_00bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00bb_pPos m7hr2t5_00bb_pNeg m7hr2t5_00bb_pPosCol m7hr2t5_00bb_pNegCol
      4117 4120 10971 10976 8000 3
      48 1
      7539 256 m7hr2t5_00bb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t5_00bb_od3_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t5_00bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t5_00bb_pPos m7hr2t5_00bb_pNeg m7hr2t5_00bb_pPosCol m7hr2t5_00bb_pNegCol
      4117 4120 10971 10976 8000 3
      48 1
      4 1 m7hr2t5_00bb_od3_boxes = true :=
  m7hr2t5_00bb_od3_ok_s0 <|
  m7hr2t5_00bb_od3_ok_s1 <|
  m7hr2t5_00bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
