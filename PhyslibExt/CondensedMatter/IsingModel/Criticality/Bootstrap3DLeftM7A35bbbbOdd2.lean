/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A35bbbbCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.28875,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_35bbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_35bbbb_od2_0 :
    m7a_35bbbb_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_1 :
    m7a_35bbbb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_2 :
    m7a_35bbbb_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_3 :
    m7a_35bbbb_odBoxOk 2
      ⟨51, 52, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_4 :
    m7a_35bbbb_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_5 :
    m7a_35bbbb_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_6 :
    m7a_35bbbb_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_7 :
    m7a_35bbbb_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_8 :
    m7a_35bbbb_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_9 :
    m7a_35bbbb_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_10 :
    m7a_35bbbb_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_11 :
    m7a_35bbbb_odBoxOk 2
      ⟨219, 220, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_12 :
    m7a_35bbbb_odBoxOk 2
      ⟨220, 221, 64, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_13 :
    m7a_35bbbb_odBoxOk 2
      ⟨442, 443, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_14 :
    m7a_35bbbb_odBoxOk 2
      ⟨443, 444, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_15 :
    m7a_35bbbb_odBoxOk 2
      ⟨444, 445, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_16 :
    m7a_35bbbb_odBoxOk 2
      ⟨445, 447, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_17 :
    m7a_35bbbb_odBoxOk 2
      ⟨447, 449, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_18 :
    m7a_35bbbb_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_19 :
    m7a_35bbbb_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_20 :
    m7a_35bbbb_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_21 :
    m7a_35bbbb_odBoxOk 2
      ⟨226, 227, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_22 :
    m7a_35bbbb_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_23 :
    m7a_35bbbb_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_24 :
    m7a_35bbbb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_25 :
    m7a_35bbbb_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_26 :
    m7a_35bbbb_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_27 :
    m7a_35bbbb_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_28 :
    m7a_35bbbb_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_29 :
    m7a_35bbbb_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_30 :
    m7a_35bbbb_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_31 :
    m7a_35bbbb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_32 :
    m7a_35bbbb_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_33 :
    m7a_35bbbb_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_34 :
    m7a_35bbbb_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_35 :
    m7a_35bbbb_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_36 :
    m7a_35bbbb_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_37 :
    m7a_35bbbb_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_38 :
    m7a_35bbbb_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_39 :
    m7a_35bbbb_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_40 :
    m7a_35bbbb_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_41 :
    m7a_35bbbb_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_42 :
    m7a_35bbbb_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_43 :
    m7a_35bbbb_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_44 :
    m7a_35bbbb_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_45 :
    m7a_35bbbb_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_46 :
    m7a_35bbbb_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_47 :
    m7a_35bbbb_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_48 :
    m7a_35bbbb_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_49 :
    m7a_35bbbb_odBoxOk 2
      ⟨137, 138, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_50 :
    m7a_35bbbb_odBoxOk 2
      ⟨138, 139, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_51 :
    m7a_35bbbb_odBoxOk 2
      ⟨139, 140, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_52 :
    m7a_35bbbb_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_53 :
    m7a_35bbbb_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_54 :
    m7a_35bbbb_odBoxOk 2
      ⟨284, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_55 :
    m7a_35bbbb_odBoxOk 2
      ⟨285, 286, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_56 :
    m7a_35bbbb_odBoxOk 2
      ⟨286, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_57 :
    m7a_35bbbb_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_58 :
    m7a_35bbbb_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_59 :
    m7a_35bbbb_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_60 :
    m7a_35bbbb_odBoxOk 2
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_61 :
    m7a_35bbbb_odBoxOk 2
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_62 :
    m7a_35bbbb_odBoxOk 2
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_63 :
    m7a_35bbbb_odBoxOk 2
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_64 :
    m7a_35bbbb_odBoxOk 2
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_65 :
    m7a_35bbbb_odBoxOk 2
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_66 :
    m7a_35bbbb_odBoxOk 2
      ⟨587, 588, 128, 44, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_67 :
    m7a_35bbbb_odBoxOk 2
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_68 :
    m7a_35bbbb_odBoxOk 2
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_69 :
    m7a_35bbbb_odBoxOk 2
      ⟨1178, 1179, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_70 :
    m7a_35bbbb_odBoxOk 2
      ⟨1179, 1180, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_71 :
    m7a_35bbbb_odBoxOk 2
      ⟨1180, 1181, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_72 :
    m7a_35bbbb_odBoxOk 2
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_73 :
    m7a_35bbbb_odBoxOk 2
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_74 :
    m7a_35bbbb_odBoxOk 2
      ⟨1183, 1185, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_75 :
    m7a_35bbbb_odBoxOk 2
      ⟨1185, 1187, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_76 :
    m7a_35bbbb_odBoxOk 2
      ⟨1187, 1189, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_77 :
    m7a_35bbbb_odBoxOk 2
      ⟨1189, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_78 :
    m7a_35bbbb_odBoxOk 2
      ⟨1191, 1195, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_79 :
    m7a_35bbbb_odBoxOk 2
      ⟨1195, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_80 :
    m7a_35bbbb_odBoxOk 2
      ⟨1199, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_81 :
    m7a_35bbbb_odBoxOk 2
      ⟨1203, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_82 :
    m7a_35bbbb_odBoxOk 2
      ⟨1207, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_83 :
    m7a_35bbbb_odBoxOk 2
      ⟨1211, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_84 :
    m7a_35bbbb_odBoxOk 2
      ⟨1219, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_85 :
    m7a_35bbbb_odBoxOk 2
      ⟨1227, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_86 :
    m7a_35bbbb_odBoxOk 2
      ⟨1235, 1243, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_87 :
    m7a_35bbbb_odBoxOk 2
      ⟨1243, 1251, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_88 :
    m7a_35bbbb_odBoxOk 2
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_89 :
    m7a_35bbbb_odBoxOk 2
      ⟨1259, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_90 :
    m7a_35bbbb_odBoxOk 2
      ⟨1275, 1291, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_91 :
    m7a_35bbbb_odBoxOk 2
      ⟨1291, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_92 :
    m7a_35bbbb_odBoxOk 2
      ⟨1307, 1323, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_93 :
    m7a_35bbbb_odBoxOk 2
      ⟨1323, 1339, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_94 :
    m7a_35bbbb_odBoxOk 2
      ⟨1339, 1355, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_95 :
    m7a_35bbbb_odBoxOk 2
      ⟨1355, 1371, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_96 :
    m7a_35bbbb_odBoxOk 2
      ⟨1371, 1387, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_97 :
    m7a_35bbbb_odBoxOk 2
      ⟨1387, 1419, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_98 :
    m7a_35bbbb_odBoxOk 2
      ⟨1419, 1451, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_99 :
    m7a_35bbbb_odBoxOk 2
      ⟨1451, 1483, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_100 :
    m7a_35bbbb_odBoxOk 2
      ⟨1483, 1515, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_101 :
    m7a_35bbbb_odBoxOk 2
      ⟨1515, 1547, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_102 :
    m7a_35bbbb_odBoxOk 2
      ⟨1547, 1579, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_103 :
    m7a_35bbbb_odBoxOk 2
      ⟨1579, 1611, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_104 :
    m7a_35bbbb_odBoxOk 2
      ⟨1611, 1643, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_105 :
    m7a_35bbbb_odBoxOk 2
      ⟨1643, 1675, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_106 :
    m7a_35bbbb_odBoxOk 2
      ⟨1675, 1739, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_107 :
    m7a_35bbbb_odBoxOk 2
      ⟨1739, 1803, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_108 :
    m7a_35bbbb_odBoxOk 2
      ⟨1803, 1867, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_109 :
    m7a_35bbbb_odBoxOk 2
      ⟨1867, 1931, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_110 :
    m7a_35bbbb_odBoxOk 2
      ⟨1931, 1995, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_111 :
    m7a_35bbbb_odBoxOk 2
      ⟨1995, 2059, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_112 :
    m7a_35bbbb_odBoxOk 2
      ⟨2059, 2123, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_113 :
    m7a_35bbbb_odBoxOk 2
      ⟨2123, 2187, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_114 :
    m7a_35bbbb_odBoxOk 2
      ⟨2187, 2251, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_115 :
    m7a_35bbbb_odBoxOk 2
      ⟨2251, 2315, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_116 :
    m7a_35bbbb_odBoxOk 2
      ⟨2315, 2379, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_117 :
    m7a_35bbbb_odBoxOk 2
      ⟨2379, 2443, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_118 :
    m7a_35bbbb_odBoxOk 2
      ⟨2443, 2507, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_119 :
    m7a_35bbbb_odBoxOk 2
      ⟨2507, 2571, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_120 :
    m7a_35bbbb_odBoxOk 2
      ⟨2571, 2699, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_121 :
    m7a_35bbbb_odBoxOk 2
      ⟨2699, 2827, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_122 :
    m7a_35bbbb_odBoxOk 2
      ⟨2827, 2955, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_123 :
    m7a_35bbbb_odBoxOk 2
      ⟨2955, 3083, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_124 :
    m7a_35bbbb_odBoxOk 2
      ⟨3083, 3211, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_125 :
    m7a_35bbbb_odBoxOk 2
      ⟨3211, 3339, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_126 :
    m7a_35bbbb_odBoxOk 2
      ⟨3339, 3467, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_127 :
    m7a_35bbbb_odBoxOk 2
      ⟨3467, 3595, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_128 :
    m7a_35bbbb_odBoxOk 2
      ⟨3595, 3723, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_129 :
    m7a_35bbbb_odBoxOk 2
      ⟨3723, 3851, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_130 :
    m7a_35bbbb_odBoxOk 2
      ⟨3851, 3979, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_131 :
    m7a_35bbbb_odBoxOk 2
      ⟨3979, 4107, 256, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_132 :
    m7a_35bbbb_odBoxOk 2
      ⟨4107, 4235, 256, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_133 :
    m7a_35bbbb_odBoxOk 2
      ⟨4235, 4491, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_134 :
    m7a_35bbbb_odBoxOk 2
      ⟨4491, 4747, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_135 :
    m7a_35bbbb_odBoxOk 2
      ⟨4747, 5003, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_136 :
    m7a_35bbbb_odBoxOk 2
      ⟨5003, 5259, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_137 :
    m7a_35bbbb_odBoxOk 2
      ⟨5259, 5515, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_138 :
    m7a_35bbbb_odBoxOk 2
      ⟨5515, 5771, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_139 :
    m7a_35bbbb_odBoxOk 2
      ⟨5771, 6027, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_140 :
    m7a_35bbbb_odBoxOk 2
      ⟨6027, 6283, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_141 :
    m7a_35bbbb_odBoxOk 2
      ⟨6283, 6539, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_142 :
    m7a_35bbbb_odBoxOk 2
      ⟨6539, 6795, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_143 :
    m7a_35bbbb_odBoxOk 2
      ⟨6795, 7051, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_144 :
    m7a_35bbbb_odBoxOk 2
      ⟨7051, 7563, 256, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_145 :
    m7a_35bbbb_odBoxOk 2
      ⟨7563, 8075, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_146 :
    m7a_35bbbb_odBoxOk 2
      ⟨8075, 8587, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_147 :
    m7a_35bbbb_odBoxOk 2
      ⟨8587, 9099, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_148 :
    m7a_35bbbb_odBoxOk 2
      ⟨9099, 9611, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_149 :
    m7a_35bbbb_odBoxOk 2
      ⟨9611, 10123, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_150 :
    m7a_35bbbb_odBoxOk 2
      ⟨10123, 10635, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_151 :
    m7a_35bbbb_odBoxOk 2
      ⟨10635, 11147, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_152 :
    m7a_35bbbb_odBoxOk 2
      ⟨11147, 11659, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_153 :
    m7a_35bbbb_odBoxOk 2
      ⟨11659, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 2
      48 1
      290 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 2
      48 1
      3 1 (m7a_35bbbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_59 <|
  hr
private theorem m7a_35bbbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 2
      48 1
      2571 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 2
      48 1
      290 64 (m7a_35bbbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_119 <|
  hr
private theorem m7a_35bbbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 2
      48 1
      2571 256 m7a_35bbbb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od2_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_35bbbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 2
      48 1
      3 1 m7a_35bbbb_od2_boxes = true :=
  m7a_35bbbb_od2_ok_s0 <|
  m7a_35bbbb_od2_ok_s1 <|
  m7a_35bbbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
