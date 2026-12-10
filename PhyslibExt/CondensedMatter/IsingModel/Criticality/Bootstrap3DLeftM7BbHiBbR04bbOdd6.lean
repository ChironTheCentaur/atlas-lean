/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR04bbCore

/-!
# Mixed Odd Chunk 6 for `[0.514625,0.515]x[1.375078,1.375781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hbbr_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_04bb_od6_0 :
    m7hbbr_04bb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_1 :
    m7hbbr_04bb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_2 :
    m7hbbr_04bb_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_3 :
    m7hbbr_04bb_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_4 :
    m7hbbr_04bb_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_5 :
    m7hbbr_04bb_odBoxOk 6
      ⟨233, 234, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_6 :
    m7hbbr_04bb_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_7 :
    m7hbbr_04bb_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_8 :
    m7hbbr_04bb_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_9 :
    m7hbbr_04bb_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_10 :
    m7hbbr_04bb_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_11 :
    m7hbbr_04bb_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_12 :
    m7hbbr_04bb_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_13 :
    m7hbbr_04bb_odBoxOk 6
      ⟨481, 482, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_14 :
    m7hbbr_04bb_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_15 :
    m7hbbr_04bb_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_16 :
    m7hbbr_04bb_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_17 :
    m7hbbr_04bb_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_18 :
    m7hbbr_04bb_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_19 :
    m7hbbr_04bb_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_20 :
    m7hbbr_04bb_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_21 :
    m7hbbr_04bb_odBoxOk 6
      ⟨489, 490, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_22 :
    m7hbbr_04bb_odBoxOk 6
      ⟨980, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_23 :
    m7hbbr_04bb_odBoxOk 6
      ⟨981, 982, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_24 :
    m7hbbr_04bb_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_25 :
    m7hbbr_04bb_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_26 :
    m7hbbr_04bb_odBoxOk 6
      ⟨984, 985, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_27 :
    m7hbbr_04bb_odBoxOk 6
      ⟨985, 986, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_28 :
    m7hbbr_04bb_odBoxOk 6
      ⟨986, 987, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_29 :
    m7hbbr_04bb_odBoxOk 6
      ⟨987, 988, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_30 :
    m7hbbr_04bb_odBoxOk 6
      ⟨988, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_31 :
    m7hbbr_04bb_odBoxOk 6
      ⟨989, 990, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_32 :
    m7hbbr_04bb_odBoxOk 6
      ⟨990, 991, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_33 :
    m7hbbr_04bb_odBoxOk 6
      ⟨991, 992, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_34 :
    m7hbbr_04bb_odBoxOk 6
      ⟨992, 993, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_35 :
    m7hbbr_04bb_odBoxOk 6
      ⟨993, 994, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_36 :
    m7hbbr_04bb_odBoxOk 6
      ⟨994, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_37 :
    m7hbbr_04bb_odBoxOk 6
      ⟨995, 996, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_38 :
    m7hbbr_04bb_odBoxOk 6
      ⟨996, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_39 :
    m7hbbr_04bb_odBoxOk 6
      ⟨997, 998, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_40 :
    m7hbbr_04bb_odBoxOk 6
      ⟨998, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_41 :
    m7hbbr_04bb_odBoxOk 6
      ⟨999, 1001, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_42 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1001, 1003, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_43 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1003, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_44 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1005, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_45 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1007, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_46 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1009, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_47 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_48 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1013, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_49 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1015, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_50 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1017, 1019, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_51 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1019, 1021, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_52 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1021, 1023, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_53 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1023, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_54 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1025, 1027, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_55 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1027, 1029, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_56 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1029, 1031, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_57 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1031, 1035, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_58 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1035, 1039, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_59 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1039, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_60 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1043, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_61 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1047, 1051, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_62 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1051, 1055, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_63 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1055, 1059, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_64 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1059, 1063, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_65 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1063, 1067, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_66 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1067, 1071, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_67 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1071, 1075, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_68 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1075, 1079, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_69 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1079, 1083, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_70 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1083, 1087, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_71 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1087, 1091, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_72 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1091, 1095, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_73 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1095, 1099, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_74 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1099, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_75 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1103, 1107, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_76 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1107, 1111, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_77 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1111, 1115, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_78 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1115, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_79 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1119, 1123, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_80 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1123, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_81 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1127, 1131, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_82 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1131, 1135, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_83 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1135, 1139, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_84 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1139, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_85 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1143, 1147, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_86 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1147, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_87 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_88 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1155, 1159, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_89 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_90 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1163, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_91 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1167, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_92 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1171, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_93 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1175, 1179, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_94 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1179, 1183, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_95 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1183, 1187, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_96 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1187, 1191, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_97 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1191, 1195, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_98 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1195, 1199, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_99 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1199, 1203, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_100 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1203, 1207, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_101 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1207, 1211, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_102 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1211, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_103 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1215, 1219, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_104 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1219, 1223, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_105 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1223, 1231, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_106 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1231, 1239, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_107 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1239, 1247, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_108 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1247, 1255, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_109 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1255, 1263, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_110 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1263, 1271, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_111 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1271, 1279, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_112 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1279, 1287, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_113 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1287, 1295, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_114 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1295, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_115 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1303, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_116 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1311, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_117 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1319, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_118 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1327, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_119 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1335, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_120 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1343, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_121 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1351, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_122 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1359, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_123 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1367, 1383, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_124 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1383, 1399, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_125 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1399, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_126 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1415, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_127 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1431, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_128 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1447, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_129 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1463, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_130 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1479, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_131 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1495, 1511, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_132 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1511, 1527, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_133 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1527, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_134 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1543, 1559, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_135 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1559, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_136 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1575, 1591, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_137 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1591, 1607, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_138 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1607, 1639, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_139 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1639, 1671, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_140 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1671, 1703, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_141 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1703, 1735, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_142 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1735, 1767, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_143 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1767, 1799, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_144 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1799, 1831, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_145 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1831, 1863, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_146 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1863, 1895, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_147 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1895, 1927, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_148 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1927, 1959, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_149 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1959, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_150 :
    m7hbbr_04bb_odBoxOk 6
      ⟨1991, 2023, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_151 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2023, 2055, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_152 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2055, 2119, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_153 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2119, 2183, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_154 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2183, 2247, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_155 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2247, 2311, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_156 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2311, 2375, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_157 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2375, 2439, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_158 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2439, 2503, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_159 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2503, 2567, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_160 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2567, 2631, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_161 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2631, 2695, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_162 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2695, 2759, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_163 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2759, 2823, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_164 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2823, 2887, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_165 :
    m7hbbr_04bb_odBoxOk 6
      ⟨2887, 3015, 128, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_166 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3015, 3143, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_167 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3143, 3271, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_168 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3271, 3399, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_169 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3399, 3527, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_170 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3527, 3655, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_171 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3655, 3783, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_172 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3783, 3911, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_173 :
    m7hbbr_04bb_odBoxOk 6
      ⟨3911, 4039, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_174 :
    m7hbbr_04bb_odBoxOk 6
      ⟨4039, 4167, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_175 :
    m7hbbr_04bb_odBoxOk 6
      ⟨4167, 4295, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_176 :
    m7hbbr_04bb_odBoxOk 6
      ⟨4295, 4423, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_177 :
    m7hbbr_04bb_odBoxOk 6
      ⟨4423, 4551, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_178 :
    m7hbbr_04bb_odBoxOk 6
      ⟨4551, 4679, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_179 :
    m7hbbr_04bb_odBoxOk 6
      ⟨4679, 4935, 128, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_180 :
    m7hbbr_04bb_odBoxOk 6
      ⟨4935, 5191, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_181 :
    m7hbbr_04bb_odBoxOk 6
      ⟨5191, 5447, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_182 :
    m7hbbr_04bb_odBoxOk 6
      ⟨5447, 5703, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_183 :
    m7hbbr_04bb_odBoxOk 6
      ⟨11406, 11847, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_184 :
    m7hbbr_04bb_odBoxOk 6
      ⟨11847, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      1043 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      7 1 (m7hbbr_04bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_59 <|
  hr
private theorem m7hbbr_04bb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      1343 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      1043 128 (m7hbbr_04bb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_119 <|
  hr
private theorem m7hbbr_04bb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      4935 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      1343 128 (m7hbbr_04bb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_179 <|
  hr
private theorem m7hbbr_04bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      4935 128 m7hbbr_04bb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od6_184 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_04bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 6
      48 1
      7 1 m7hbbr_04bb_od6_boxes = true :=
  m7hbbr_04bb_od6_ok_s0 <|
  m7hbbr_04bb_od6_ok_s1 <|
  m7hbbr_04bb_od6_ok_s2 <|
  m7hbbr_04bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
