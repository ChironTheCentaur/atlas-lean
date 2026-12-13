/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH04bCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.38825,1.389063]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5bh_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_04b_od2_0 :
    b5bh_04b_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_1 :
    b5bh_04b_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_2 :
    b5bh_04b_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_3 :
    b5bh_04b_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_4 :
    b5bh_04b_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_5 :
    b5bh_04b_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_6 :
    b5bh_04b_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_7 :
    b5bh_04b_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_8 :
    b5bh_04b_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_9 :
    b5bh_04b_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_10 :
    b5bh_04b_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_11 :
    b5bh_04b_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_12 :
    b5bh_04b_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_13 :
    b5bh_04b_odBoxOk 2
      ⟨238, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_14 :
    b5bh_04b_odBoxOk 2
      ⟨239, 240, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_15 :
    b5bh_04b_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_16 :
    b5bh_04b_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_17 :
    b5bh_04b_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_18 :
    b5bh_04b_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_19 :
    b5bh_04b_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_20 :
    b5bh_04b_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_21 :
    b5bh_04b_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_22 :
    b5bh_04b_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_23 :
    b5bh_04b_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_24 :
    b5bh_04b_odBoxOk 2
      ⟨249, 250, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_25 :
    b5bh_04b_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_26 :
    b5bh_04b_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_27 :
    b5bh_04b_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_28 :
    b5bh_04b_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_29 :
    b5bh_04b_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_30 :
    b5bh_04b_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_31 :
    b5bh_04b_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_32 :
    b5bh_04b_odBoxOk 2
      ⟨507, 508, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_33 :
    b5bh_04b_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_34 :
    b5bh_04b_odBoxOk 2
      ⟨509, 510, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_35 :
    b5bh_04b_odBoxOk 2
      ⟨510, 511, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_36 :
    b5bh_04b_odBoxOk 2
      ⟨511, 512, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_37 :
    b5bh_04b_odBoxOk 2
      ⟨1024, 1025, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_38 :
    b5bh_04b_odBoxOk 2
      ⟨1025, 1026, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_39 :
    b5bh_04b_odBoxOk 2
      ⟨1026, 1027, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_40 :
    b5bh_04b_odBoxOk 2
      ⟨1027, 1028, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_41 :
    b5bh_04b_odBoxOk 2
      ⟨1028, 1029, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_42 :
    b5bh_04b_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_43 :
    b5bh_04b_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_44 :
    b5bh_04b_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_45 :
    b5bh_04b_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_46 :
    b5bh_04b_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_47 :
    b5bh_04b_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_48 :
    b5bh_04b_odBoxOk 2
      ⟨1035, 1036, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_49 :
    b5bh_04b_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_50 :
    b5bh_04b_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_51 :
    b5bh_04b_odBoxOk 2
      ⟨1038, 1039, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_52 :
    b5bh_04b_odBoxOk 2
      ⟨1039, 1041, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_53 :
    b5bh_04b_odBoxOk 2
      ⟨1041, 1043, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_54 :
    b5bh_04b_odBoxOk 2
      ⟨1043, 1045, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_55 :
    b5bh_04b_odBoxOk 2
      ⟨1045, 1047, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_56 :
    b5bh_04b_odBoxOk 2
      ⟨1047, 1049, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_57 :
    b5bh_04b_odBoxOk 2
      ⟨1049, 1051, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_58 :
    b5bh_04b_odBoxOk 2
      ⟨1051, 1053, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_59 :
    b5bh_04b_odBoxOk 2
      ⟨1053, 1055, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_60 :
    b5bh_04b_odBoxOk 2
      ⟨1055, 1057, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_61 :
    b5bh_04b_odBoxOk 2
      ⟨1057, 1059, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_62 :
    b5bh_04b_odBoxOk 2
      ⟨1059, 1061, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_63 :
    b5bh_04b_odBoxOk 2
      ⟨1061, 1063, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_64 :
    b5bh_04b_odBoxOk 2
      ⟨1063, 1065, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_65 :
    b5bh_04b_odBoxOk 2
      ⟨1065, 1067, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_66 :
    b5bh_04b_odBoxOk 2
      ⟨1067, 1069, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_67 :
    b5bh_04b_odBoxOk 2
      ⟨1069, 1071, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_68 :
    b5bh_04b_odBoxOk 2
      ⟨1071, 1075, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_69 :
    b5bh_04b_odBoxOk 2
      ⟨1075, 1079, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_70 :
    b5bh_04b_odBoxOk 2
      ⟨1079, 1083, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_71 :
    b5bh_04b_odBoxOk 2
      ⟨1083, 1087, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_72 :
    b5bh_04b_odBoxOk 2
      ⟨1087, 1091, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_73 :
    b5bh_04b_odBoxOk 2
      ⟨1091, 1095, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_74 :
    b5bh_04b_odBoxOk 2
      ⟨1095, 1099, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_75 :
    b5bh_04b_odBoxOk 2
      ⟨1099, 1103, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_76 :
    b5bh_04b_odBoxOk 2
      ⟨1103, 1107, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_77 :
    b5bh_04b_odBoxOk 2
      ⟨1107, 1111, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_78 :
    b5bh_04b_odBoxOk 2
      ⟨1111, 1115, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_79 :
    b5bh_04b_odBoxOk 2
      ⟨1115, 1119, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_80 :
    b5bh_04b_odBoxOk 2
      ⟨1119, 1123, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_81 :
    b5bh_04b_odBoxOk 2
      ⟨1123, 1127, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_82 :
    b5bh_04b_odBoxOk 2
      ⟨1127, 1131, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_83 :
    b5bh_04b_odBoxOk 2
      ⟨1131, 1135, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_84 :
    b5bh_04b_odBoxOk 2
      ⟨1135, 1139, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_85 :
    b5bh_04b_odBoxOk 2
      ⟨1139, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_86 :
    b5bh_04b_odBoxOk 2
      ⟨1143, 1147, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_87 :
    b5bh_04b_odBoxOk 2
      ⟨1147, 1151, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_88 :
    b5bh_04b_odBoxOk 2
      ⟨1151, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_89 :
    b5bh_04b_odBoxOk 2
      ⟨1155, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_90 :
    b5bh_04b_odBoxOk 2
      ⟨1159, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_91 :
    b5bh_04b_odBoxOk 2
      ⟨1163, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_92 :
    b5bh_04b_odBoxOk 2
      ⟨1167, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_93 :
    b5bh_04b_odBoxOk 2
      ⟨1171, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_94 :
    b5bh_04b_odBoxOk 2
      ⟨1175, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_95 :
    b5bh_04b_odBoxOk 2
      ⟨1179, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_96 :
    b5bh_04b_odBoxOk 2
      ⟨1183, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_97 :
    b5bh_04b_odBoxOk 2
      ⟨1187, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_98 :
    b5bh_04b_odBoxOk 2
      ⟨1191, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_99 :
    b5bh_04b_odBoxOk 2
      ⟨1195, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_100 :
    b5bh_04b_odBoxOk 2
      ⟨1199, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_101 :
    b5bh_04b_odBoxOk 2
      ⟨1203, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_102 :
    b5bh_04b_odBoxOk 2
      ⟨1207, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_103 :
    b5bh_04b_odBoxOk 2
      ⟨1211, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_104 :
    b5bh_04b_odBoxOk 2
      ⟨1215, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_105 :
    b5bh_04b_odBoxOk 2
      ⟨1219, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_106 :
    b5bh_04b_odBoxOk 2
      ⟨1223, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_107 :
    b5bh_04b_odBoxOk 2
      ⟨1227, 1231, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_108 :
    b5bh_04b_odBoxOk 2
      ⟨1231, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_109 :
    b5bh_04b_odBoxOk 2
      ⟨1235, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_110 :
    b5bh_04b_odBoxOk 2
      ⟨1239, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_111 :
    b5bh_04b_odBoxOk 2
      ⟨1243, 1247, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_112 :
    b5bh_04b_odBoxOk 2
      ⟨1247, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_113 :
    b5bh_04b_odBoxOk 2
      ⟨1251, 1255, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_114 :
    b5bh_04b_odBoxOk 2
      ⟨1255, 1259, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_115 :
    b5bh_04b_odBoxOk 2
      ⟨1259, 1263, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_116 :
    b5bh_04b_odBoxOk 2
      ⟨1263, 1267, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_117 :
    b5bh_04b_odBoxOk 2
      ⟨1267, 1271, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_118 :
    b5bh_04b_odBoxOk 2
      ⟨1271, 1275, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_119 :
    b5bh_04b_odBoxOk 2
      ⟨1275, 1279, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_120 :
    b5bh_04b_odBoxOk 2
      ⟨1279, 1283, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_121 :
    b5bh_04b_odBoxOk 2
      ⟨1283, 1287, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_122 :
    b5bh_04b_odBoxOk 2
      ⟨1287, 1291, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_123 :
    b5bh_04b_odBoxOk 2
      ⟨1291, 1295, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_124 :
    b5bh_04b_odBoxOk 2
      ⟨1295, 1299, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_125 :
    b5bh_04b_odBoxOk 2
      ⟨1299, 1303, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_126 :
    b5bh_04b_odBoxOk 2
      ⟨1303, 1307, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_127 :
    b5bh_04b_odBoxOk 2
      ⟨1307, 1311, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_128 :
    b5bh_04b_odBoxOk 2
      ⟨1311, 1315, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_129 :
    b5bh_04b_odBoxOk 2
      ⟨1315, 1319, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_130 :
    b5bh_04b_odBoxOk 2
      ⟨1319, 1323, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_131 :
    b5bh_04b_odBoxOk 2
      ⟨1323, 1327, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_132 :
    b5bh_04b_odBoxOk 2
      ⟨1327, 1331, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_133 :
    b5bh_04b_odBoxOk 2
      ⟨1331, 1335, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_134 :
    b5bh_04b_odBoxOk 2
      ⟨1335, 1339, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_135 :
    b5bh_04b_odBoxOk 2
      ⟨1339, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_136 :
    b5bh_04b_odBoxOk 2
      ⟨1343, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_137 :
    b5bh_04b_odBoxOk 2
      ⟨1347, 1351, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_138 :
    b5bh_04b_odBoxOk 2
      ⟨1351, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_139 :
    b5bh_04b_odBoxOk 2
      ⟨1355, 1359, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_140 :
    b5bh_04b_odBoxOk 2
      ⟨1359, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_141 :
    b5bh_04b_odBoxOk 2
      ⟨1363, 1367, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_142 :
    b5bh_04b_odBoxOk 2
      ⟨1367, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_143 :
    b5bh_04b_odBoxOk 2
      ⟨1371, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_144 :
    b5bh_04b_odBoxOk 2
      ⟨1375, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_145 :
    b5bh_04b_odBoxOk 2
      ⟨1379, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_146 :
    b5bh_04b_odBoxOk 2
      ⟨1383, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_147 :
    b5bh_04b_odBoxOk 2
      ⟨1387, 1391, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_148 :
    b5bh_04b_odBoxOk 2
      ⟨1391, 1395, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_149 :
    b5bh_04b_odBoxOk 2
      ⟨1395, 1399, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_150 :
    b5bh_04b_odBoxOk 2
      ⟨1399, 1403, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_151 :
    b5bh_04b_odBoxOk 2
      ⟨1403, 1407, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_152 :
    b5bh_04b_odBoxOk 2
      ⟨1407, 1411, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_153 :
    b5bh_04b_odBoxOk 2
      ⟨1411, 1415, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_154 :
    b5bh_04b_odBoxOk 2
      ⟨1415, 1419, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_155 :
    b5bh_04b_odBoxOk 2
      ⟨1419, 1423, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_156 :
    b5bh_04b_odBoxOk 2
      ⟨1423, 1427, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_157 :
    b5bh_04b_odBoxOk 2
      ⟨1427, 1431, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_158 :
    b5bh_04b_odBoxOk 2
      ⟨1431, 1435, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_159 :
    b5bh_04b_odBoxOk 2
      ⟨1435, 1439, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_160 :
    b5bh_04b_odBoxOk 2
      ⟨1439, 1443, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_161 :
    b5bh_04b_odBoxOk 2
      ⟨1443, 1447, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_162 :
    b5bh_04b_odBoxOk 2
      ⟨1447, 1451, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_163 :
    b5bh_04b_odBoxOk 2
      ⟨1451, 1455, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_164 :
    b5bh_04b_odBoxOk 2
      ⟨1455, 1459, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_165 :
    b5bh_04b_odBoxOk 2
      ⟨1459, 1467, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_166 :
    b5bh_04b_odBoxOk 2
      ⟨1467, 1475, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_167 :
    b5bh_04b_odBoxOk 2
      ⟨1475, 1483, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_168 :
    b5bh_04b_odBoxOk 2
      ⟨1483, 1491, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_169 :
    b5bh_04b_odBoxOk 2
      ⟨1491, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_170 :
    b5bh_04b_odBoxOk 2
      ⟨1499, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_171 :
    b5bh_04b_odBoxOk 2
      ⟨1507, 1515, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_172 :
    b5bh_04b_odBoxOk 2
      ⟨1515, 1523, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_173 :
    b5bh_04b_odBoxOk 2
      ⟨1523, 1531, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_174 :
    b5bh_04b_odBoxOk 2
      ⟨1531, 1539, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_175 :
    b5bh_04b_odBoxOk 2
      ⟨1539, 1547, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_176 :
    b5bh_04b_odBoxOk 2
      ⟨1547, 1555, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_177 :
    b5bh_04b_odBoxOk 2
      ⟨1555, 1563, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_178 :
    b5bh_04b_odBoxOk 2
      ⟨1563, 1571, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_179 :
    b5bh_04b_odBoxOk 2
      ⟨1571, 1579, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_180 :
    b5bh_04b_odBoxOk 2
      ⟨1579, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_181 :
    b5bh_04b_odBoxOk 2
      ⟨1587, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_182 :
    b5bh_04b_odBoxOk 2
      ⟨1595, 1603, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_183 :
    b5bh_04b_odBoxOk 2
      ⟨1603, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_184 :
    b5bh_04b_odBoxOk 2
      ⟨1611, 1619, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_185 :
    b5bh_04b_odBoxOk 2
      ⟨1619, 1627, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_186 :
    b5bh_04b_odBoxOk 2
      ⟨1627, 1635, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_187 :
    b5bh_04b_odBoxOk 2
      ⟨1635, 1643, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_188 :
    b5bh_04b_odBoxOk 2
      ⟨1643, 1651, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_189 :
    b5bh_04b_odBoxOk 2
      ⟨1651, 1659, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_190 :
    b5bh_04b_odBoxOk 2
      ⟨1659, 1667, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_191 :
    b5bh_04b_odBoxOk 2
      ⟨1667, 1675, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_192 :
    b5bh_04b_odBoxOk 2
      ⟨1675, 1683, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_193 :
    b5bh_04b_odBoxOk 2
      ⟨1683, 1691, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_194 :
    b5bh_04b_odBoxOk 2
      ⟨1691, 1699, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_195 :
    b5bh_04b_odBoxOk 2
      ⟨1699, 1707, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_196 :
    b5bh_04b_odBoxOk 2
      ⟨1707, 1715, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_197 :
    b5bh_04b_odBoxOk 2
      ⟨1715, 1723, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_198 :
    b5bh_04b_odBoxOk 2
      ⟨1723, 1731, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_199 :
    b5bh_04b_odBoxOk 2
      ⟨1731, 1739, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_200 :
    b5bh_04b_odBoxOk 2
      ⟨1739, 1747, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_201 :
    b5bh_04b_odBoxOk 2
      ⟨1747, 1755, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_202 :
    b5bh_04b_odBoxOk 2
      ⟨1755, 1763, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_203 :
    b5bh_04b_odBoxOk 2
      ⟨1763, 1771, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_204 :
    b5bh_04b_odBoxOk 2
      ⟨1771, 1779, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_205 :
    b5bh_04b_odBoxOk 2
      ⟨1779, 1787, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_206 :
    b5bh_04b_odBoxOk 2
      ⟨1787, 1795, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_207 :
    b5bh_04b_odBoxOk 2
      ⟨1795, 1803, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_208 :
    b5bh_04b_odBoxOk 2
      ⟨1803, 1811, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_209 :
    b5bh_04b_odBoxOk 2
      ⟨1811, 1819, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_210 :
    b5bh_04b_odBoxOk 2
      ⟨1819, 1827, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_211 :
    b5bh_04b_odBoxOk 2
      ⟨1827, 1835, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_212 :
    b5bh_04b_odBoxOk 2
      ⟨1835, 1843, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_213 :
    b5bh_04b_odBoxOk 2
      ⟨1843, 1851, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_214 :
    b5bh_04b_odBoxOk 2
      ⟨1851, 1859, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_215 :
    b5bh_04b_odBoxOk 2
      ⟨1859, 1867, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_216 :
    b5bh_04b_odBoxOk 2
      ⟨1867, 1875, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_217 :
    b5bh_04b_odBoxOk 2
      ⟨1875, 1883, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_218 :
    b5bh_04b_odBoxOk 2
      ⟨1883, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_219 :
    b5bh_04b_odBoxOk 2
      ⟨1891, 1899, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_220 :
    b5bh_04b_odBoxOk 2
      ⟨1899, 1907, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_221 :
    b5bh_04b_odBoxOk 2
      ⟨1907, 1915, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_222 :
    b5bh_04b_odBoxOk 2
      ⟨1915, 1931, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_223 :
    b5bh_04b_odBoxOk 2
      ⟨1931, 1947, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_224 :
    b5bh_04b_odBoxOk 2
      ⟨1947, 1963, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_225 :
    b5bh_04b_odBoxOk 2
      ⟨1963, 1979, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_226 :
    b5bh_04b_odBoxOk 2
      ⟨1979, 1995, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_227 :
    b5bh_04b_odBoxOk 2
      ⟨1995, 2011, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_228 :
    b5bh_04b_odBoxOk 2
      ⟨2011, 2027, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_229 :
    b5bh_04b_odBoxOk 2
      ⟨2027, 2043, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_230 :
    b5bh_04b_odBoxOk 2
      ⟨2043, 2059, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_231 :
    b5bh_04b_odBoxOk 2
      ⟨2059, 2075, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_232 :
    b5bh_04b_odBoxOk 2
      ⟨2075, 2091, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_233 :
    b5bh_04b_odBoxOk 2
      ⟨2091, 2107, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_234 :
    b5bh_04b_odBoxOk 2
      ⟨2107, 2123, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_235 :
    b5bh_04b_odBoxOk 2
      ⟨2123, 2139, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_236 :
    b5bh_04b_odBoxOk 2
      ⟨2139, 2155, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_237 :
    b5bh_04b_odBoxOk 2
      ⟨2155, 2171, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_238 :
    b5bh_04b_odBoxOk 2
      ⟨2171, 2187, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_239 :
    b5bh_04b_odBoxOk 2
      ⟨2187, 2203, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_240 :
    b5bh_04b_odBoxOk 2
      ⟨2203, 2219, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_241 :
    b5bh_04b_odBoxOk 2
      ⟨2219, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_242 :
    b5bh_04b_odBoxOk 2
      ⟨2235, 2251, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_243 :
    b5bh_04b_odBoxOk 2
      ⟨2251, 2267, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_244 :
    b5bh_04b_odBoxOk 2
      ⟨2267, 2299, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_245 :
    b5bh_04b_odBoxOk 2
      ⟨2299, 2331, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_246 :
    b5bh_04b_odBoxOk 2
      ⟨2331, 2363, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_247 :
    b5bh_04b_odBoxOk 2
      ⟨2363, 2395, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_248 :
    b5bh_04b_odBoxOk 2
      ⟨2395, 2427, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_249 :
    b5bh_04b_odBoxOk 2
      ⟨2427, 2459, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_250 :
    b5bh_04b_odBoxOk 2
      ⟨2459, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_251 :
    b5bh_04b_odBoxOk 2
      ⟨2491, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_252 :
    b5bh_04b_odBoxOk 2
      ⟨2523, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_253 :
    b5bh_04b_odBoxOk 2
      ⟨2555, 2587, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_254 :
    b5bh_04b_odBoxOk 2
      ⟨2587, 2619, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_255 :
    b5bh_04b_odBoxOk 2
      ⟨2619, 2651, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_256 :
    b5bh_04b_odBoxOk 2
      ⟨2651, 2683, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_257 :
    b5bh_04b_odBoxOk 2
      ⟨2683, 2715, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_258 :
    b5bh_04b_odBoxOk 2
      ⟨2715, 2747, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_259 :
    b5bh_04b_odBoxOk 2
      ⟨2747, 2779, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_260 :
    b5bh_04b_odBoxOk 2
      ⟨2779, 2811, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_261 :
    b5bh_04b_odBoxOk 2
      ⟨2811, 2843, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_262 :
    b5bh_04b_odBoxOk 2
      ⟨2843, 2875, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_263 :
    b5bh_04b_odBoxOk 2
      ⟨2875, 2939, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_264 :
    b5bh_04b_odBoxOk 2
      ⟨2939, 3003, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_265 :
    b5bh_04b_odBoxOk 2
      ⟨3003, 3067, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_266 :
    b5bh_04b_odBoxOk 2
      ⟨3067, 3131, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_267 :
    b5bh_04b_odBoxOk 2
      ⟨3131, 3195, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_268 :
    b5bh_04b_odBoxOk 2
      ⟨3195, 3259, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_269 :
    b5bh_04b_odBoxOk 2
      ⟨3259, 3323, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_270 :
    b5bh_04b_odBoxOk 2
      ⟨3323, 3387, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_271 :
    b5bh_04b_odBoxOk 2
      ⟨3387, 3451, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_272 :
    b5bh_04b_odBoxOk 2
      ⟨3451, 3515, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_273 :
    b5bh_04b_odBoxOk 2
      ⟨3515, 3579, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_274 :
    b5bh_04b_odBoxOk 2
      ⟨3579, 3643, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_275 :
    b5bh_04b_odBoxOk 2
      ⟨3643, 3707, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_276 :
    b5bh_04b_odBoxOk 2
      ⟨3707, 3771, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_277 :
    b5bh_04b_odBoxOk 2
      ⟨3771, 3835, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_278 :
    b5bh_04b_odBoxOk 2
      ⟨3835, 3899, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_279 :
    b5bh_04b_odBoxOk 2
      ⟨3899, 3963, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_280 :
    b5bh_04b_odBoxOk 2
      ⟨3963, 4027, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_281 :
    b5bh_04b_odBoxOk 2
      ⟨4027, 4155, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_282 :
    b5bh_04b_odBoxOk 2
      ⟨4155, 4283, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_283 :
    b5bh_04b_odBoxOk 2
      ⟨4283, 4411, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_284 :
    b5bh_04b_odBoxOk 2
      ⟨4411, 4539, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_285 :
    b5bh_04b_odBoxOk 2
      ⟨4539, 4667, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_286 :
    b5bh_04b_odBoxOk 2
      ⟨4667, 4795, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_287 :
    b5bh_04b_odBoxOk 2
      ⟨4795, 4923, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_288 :
    b5bh_04b_odBoxOk 2
      ⟨4923, 5051, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_289 :
    b5bh_04b_odBoxOk 2
      ⟨5051, 5179, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_290 :
    b5bh_04b_odBoxOk 2
      ⟨5179, 5307, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_291 :
    b5bh_04b_odBoxOk 2
      ⟨5307, 5435, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_292 :
    b5bh_04b_odBoxOk 2
      ⟨5435, 5563, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_293 :
    b5bh_04b_odBoxOk 2
      ⟨5563, 5691, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_294 :
    b5bh_04b_odBoxOk 2
      ⟨5691, 5819, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_295 :
    b5bh_04b_odBoxOk 2
      ⟨5819, 5947, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_296 :
    b5bh_04b_odBoxOk 2
      ⟨5947, 6075, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_297 :
    b5bh_04b_odBoxOk 2
      ⟨6075, 6203, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_298 :
    b5bh_04b_odBoxOk 2
      ⟨6203, 6459, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_299 :
    b5bh_04b_odBoxOk 2
      ⟨6459, 6715, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_300 :
    b5bh_04b_odBoxOk 2
      ⟨6715, 6971, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_301 :
    b5bh_04b_odBoxOk 2
      ⟨6971, 7227, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_302 :
    b5bh_04b_odBoxOk 2
      ⟨7227, 7483, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_303 :
    b5bh_04b_odBoxOk 2
      ⟨7483, 7739, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_304 :
    b5bh_04b_odBoxOk 2
      ⟨7739, 7995, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_305 :
    b5bh_04b_odBoxOk 2
      ⟨7995, 8251, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_306 :
    b5bh_04b_odBoxOk 2
      ⟨8251, 8507, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_307 :
    b5bh_04b_odBoxOk 2
      ⟨8507, 8763, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_308 :
    b5bh_04b_odBoxOk 2
      ⟨8763, 9019, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_309 :
    b5bh_04b_odBoxOk 2
      ⟨9019, 9275, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_310 :
    b5bh_04b_odBoxOk 2
      ⟨9275, 9531, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_311 :
    b5bh_04b_odBoxOk 2
      ⟨9531, 9787, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_312 :
    b5bh_04b_odBoxOk 2
      ⟨9787, 10043, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_313 :
    b5bh_04b_odBoxOk 2
      ⟨10043, 10299, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_314 :
    b5bh_04b_odBoxOk 2
      ⟨10299, 10811, 256, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_315 :
    b5bh_04b_odBoxOk 2
      ⟨10811, 11323, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_316 :
    b5bh_04b_odBoxOk 2
      ⟨22646, 23611, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_317 :
    b5bh_04b_odBoxOk 2
      ⟨23611, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      1055 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      3 1 (b5bh_04b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_59 <|
  hr
private theorem b5bh_04b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      1279 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      1055 256 (b5bh_04b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_119 <|
  hr
private theorem b5bh_04b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      1579 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      1279 256 (b5bh_04b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_179 <|
  hr
private theorem b5bh_04b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      2203 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      1579 256 (b5bh_04b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_239 <|
  hr
private theorem b5bh_04b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      6715 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      2203 256 (b5bh_04b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_299 <|
  hr
private theorem b5bh_04b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      6715 256 b5bh_04b_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od2_317 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_04b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 2
      48 1
      3 1 b5bh_04b_od2_boxes = true :=
  b5bh_04b_od2_ok_s0 <|
  b5bh_04b_od2_ok_s1 <|
  b5bh_04b_od2_ok_s2 <|
  b5bh_04b_od2_ok_s3 <|
  b5bh_04b_od2_ok_s4 <|
  b5bh_04b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
