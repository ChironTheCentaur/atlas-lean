/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR07bbCore

/-!
# Mixed Odd Chunk 3 for `[0.514625,0.515]x[1.379297,1.38]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7hbbr_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_07bb_od3_0 :
    m7hbbr_07bb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_1 :
    m7hbbr_07bb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_2 :
    m7hbbr_07bb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_3 :
    m7hbbr_07bb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_4 :
    m7hbbr_07bb_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_5 :
    m7hbbr_07bb_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_6 :
    m7hbbr_07bb_odBoxOk 3
      ⟨135, 136, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_7 :
    m7hbbr_07bb_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_8 :
    m7hbbr_07bb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_9 :
    m7hbbr_07bb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_10 :
    m7hbbr_07bb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_11 :
    m7hbbr_07bb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_12 :
    m7hbbr_07bb_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_13 :
    m7hbbr_07bb_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_14 :
    m7hbbr_07bb_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_15 :
    m7hbbr_07bb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_16 :
    m7hbbr_07bb_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_17 :
    m7hbbr_07bb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_18 :
    m7hbbr_07bb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_19 :
    m7hbbr_07bb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_20 :
    m7hbbr_07bb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_21 :
    m7hbbr_07bb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_22 :
    m7hbbr_07bb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_23 :
    m7hbbr_07bb_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_24 :
    m7hbbr_07bb_odBoxOk 3
      ⟨586, 587, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_25 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_26 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_27 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_28 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_29 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_30 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_31 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_32 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_33 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_34 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_35 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_36 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1185, 1187, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_37 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1187, 1189, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_38 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1189, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_39 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1191, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_40 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1193, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_41 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1195, 1199, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_42 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1199, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_43 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1203, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_44 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1207, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_45 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1211, 1215, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_46 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1215, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_47 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1219, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_48 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1227, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_49 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1235, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_50 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1243, 1251, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_51 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_52 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1259, 1267, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_53 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1267, 1275, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_54 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1275, 1291, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_55 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1291, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_56 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1307, 1323, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_57 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1323, 1339, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_58 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1339, 1355, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_59 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1355, 1371, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_60 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1371, 1387, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_61 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1387, 1403, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_62 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1403, 1419, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_63 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1419, 1451, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_64 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1451, 1483, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_65 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1483, 1515, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_66 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1515, 1547, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_67 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1547, 1579, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_68 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1579, 1611, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_69 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1611, 1643, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_70 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1643, 1675, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_71 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1675, 1707, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_72 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1707, 1739, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_73 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1739, 1771, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_74 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1771, 1803, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_75 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1803, 1835, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_76 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1835, 1867, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_77 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1867, 1931, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_78 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1931, 1995, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_79 :
    m7hbbr_07bb_odBoxOk 3
      ⟨1995, 2059, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_80 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2059, 2123, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_81 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2123, 2187, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_82 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2187, 2251, 256, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_83 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2251, 2315, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_84 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2315, 2379, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_85 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2379, 2443, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_86 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2443, 2507, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_87 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2507, 2571, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_88 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2571, 2635, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_89 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2635, 2699, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_90 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2699, 2763, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_91 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2763, 2827, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_92 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2827, 2955, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_93 :
    m7hbbr_07bb_odBoxOk 3
      ⟨2955, 3083, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_94 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3083, 3211, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_95 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3211, 3339, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_96 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3339, 3467, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_97 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3467, 3595, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_98 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3595, 3723, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_99 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3723, 3851, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_100 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3851, 3979, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_101 :
    m7hbbr_07bb_odBoxOk 3
      ⟨3979, 4107, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_102 :
    m7hbbr_07bb_odBoxOk 3
      ⟨4107, 4235, 256, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_103 :
    m7hbbr_07bb_odBoxOk 3
      ⟨4235, 4363, 256, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_104 :
    m7hbbr_07bb_odBoxOk 3
      ⟨4363, 4619, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_105 :
    m7hbbr_07bb_odBoxOk 3
      ⟨4619, 4875, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_106 :
    m7hbbr_07bb_odBoxOk 3
      ⟨4875, 5131, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_107 :
    m7hbbr_07bb_odBoxOk 3
      ⟨5131, 5387, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_108 :
    m7hbbr_07bb_odBoxOk 3
      ⟨5387, 5643, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_109 :
    m7hbbr_07bb_odBoxOk 3
      ⟨5643, 5899, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_110 :
    m7hbbr_07bb_odBoxOk 3
      ⟨5899, 6155, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_111 :
    m7hbbr_07bb_odBoxOk 3
      ⟨6155, 6411, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_112 :
    m7hbbr_07bb_odBoxOk 3
      ⟨6411, 6667, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_113 :
    m7hbbr_07bb_odBoxOk 3
      ⟨6667, 6923, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_114 :
    m7hbbr_07bb_odBoxOk 3
      ⟨6923, 7179, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_115 :
    m7hbbr_07bb_odBoxOk 3
      ⟨7179, 7691, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_116 :
    m7hbbr_07bb_odBoxOk 3
      ⟨7691, 8203, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_117 :
    m7hbbr_07bb_odBoxOk 3
      ⟨8203, 8715, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_118 :
    m7hbbr_07bb_odBoxOk 3
      ⟨8715, 9227, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_119 :
    m7hbbr_07bb_odBoxOk 3
      ⟨9227, 9739, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_120 :
    m7hbbr_07bb_odBoxOk 3
      ⟨9739, 10251, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_121 :
    m7hbbr_07bb_odBoxOk 3
      ⟨10251, 10763, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_122 :
    m7hbbr_07bb_odBoxOk 3
      ⟨10763, 11275, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_123 :
    m7hbbr_07bb_odBoxOk 3
      ⟨22550, 23563, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_124 :
    m7hbbr_07bb_odBoxOk 3
      ⟨23563, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_07bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 3
      48 1
      1371 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 3
      48 1
      4 1 (m7hbbr_07bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_59 <|
  hr
private theorem m7hbbr_07bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 3
      48 1
      9739 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 3
      48 1
      1371 256 (m7hbbr_07bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_119 <|
  hr
private theorem m7hbbr_07bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 3
      48 1
      9739 256 m7hbbr_07bb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_07bb_od3_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_07bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_07bb_pPos m7hbbr_07bb_pNeg m7hbbr_07bb_pPosCol m7hbbr_07bb_pNegCol
      32936 32960 88275 88320 64000 3
      48 1
      4 1 m7hbbr_07bb_od3_boxes = true :=
  m7hbbr_07bb_od3_ok_s0 <|
  m7hbbr_07bb_od3_ok_s1 <|
  m7hbbr_07bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
