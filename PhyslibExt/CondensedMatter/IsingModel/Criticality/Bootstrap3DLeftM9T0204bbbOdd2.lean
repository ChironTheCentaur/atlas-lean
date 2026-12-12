/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.517]x[1.38625,1.3865]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t02_04bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbb_od2_0 :
    m9t02_04bbb_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_1 :
    m9t02_04bbb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_2 :
    m9t02_04bbb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_3 :
    m9t02_04bbb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_4 :
    m9t02_04bbb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_5 :
    m9t02_04bbb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_6 :
    m9t02_04bbb_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_7 :
    m9t02_04bbb_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_8 :
    m9t02_04bbb_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_9 :
    m9t02_04bbb_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_10 :
    m9t02_04bbb_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_11 :
    m9t02_04bbb_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_12 :
    m9t02_04bbb_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_13 :
    m9t02_04bbb_odBoxOk 2
      ⟨236, 237, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_14 :
    m9t02_04bbb_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_15 :
    m9t02_04bbb_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_16 :
    m9t02_04bbb_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_17 :
    m9t02_04bbb_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_18 :
    m9t02_04bbb_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_19 :
    m9t02_04bbb_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_20 :
    m9t02_04bbb_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_21 :
    m9t02_04bbb_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_22 :
    m9t02_04bbb_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_23 :
    m9t02_04bbb_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_24 :
    m9t02_04bbb_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_25 :
    m9t02_04bbb_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_26 :
    m9t02_04bbb_odBoxOk 2
      ⟨249, 250, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_27 :
    m9t02_04bbb_odBoxOk 2
      ⟨250, 251, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_28 :
    m9t02_04bbb_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_29 :
    m9t02_04bbb_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_30 :
    m9t02_04bbb_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_31 :
    m9t02_04bbb_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_32 :
    m9t02_04bbb_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_33 :
    m9t02_04bbb_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_34 :
    m9t02_04bbb_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_35 :
    m9t02_04bbb_odBoxOk 2
      ⟨509, 510, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_36 :
    m9t02_04bbb_odBoxOk 2
      ⟨510, 511, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_37 :
    m9t02_04bbb_odBoxOk 2
      ⟨511, 512, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_38 :
    m9t02_04bbb_odBoxOk 2
      ⟨512, 513, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_39 :
    m9t02_04bbb_odBoxOk 2
      ⟨513, 514, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_40 :
    m9t02_04bbb_odBoxOk 2
      ⟨514, 515, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_41 :
    m9t02_04bbb_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_42 :
    m9t02_04bbb_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_43 :
    m9t02_04bbb_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_44 :
    m9t02_04bbb_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_45 :
    m9t02_04bbb_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_46 :
    m9t02_04bbb_odBoxOk 2
      ⟨1035, 1036, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_47 :
    m9t02_04bbb_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_48 :
    m9t02_04bbb_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_49 :
    m9t02_04bbb_odBoxOk 2
      ⟨1038, 1039, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_50 :
    m9t02_04bbb_odBoxOk 2
      ⟨1039, 1040, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_51 :
    m9t02_04bbb_odBoxOk 2
      ⟨1040, 1041, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_52 :
    m9t02_04bbb_odBoxOk 2
      ⟨1041, 1042, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_53 :
    m9t02_04bbb_odBoxOk 2
      ⟨1042, 1043, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_54 :
    m9t02_04bbb_odBoxOk 2
      ⟨1043, 1045, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_55 :
    m9t02_04bbb_odBoxOk 2
      ⟨1045, 1047, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_56 :
    m9t02_04bbb_odBoxOk 2
      ⟨1047, 1049, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_57 :
    m9t02_04bbb_odBoxOk 2
      ⟨1049, 1051, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_58 :
    m9t02_04bbb_odBoxOk 2
      ⟨1051, 1053, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_59 :
    m9t02_04bbb_odBoxOk 2
      ⟨1053, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_60 :
    m9t02_04bbb_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_61 :
    m9t02_04bbb_odBoxOk 2
      ⟨1057, 1059, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_62 :
    m9t02_04bbb_odBoxOk 2
      ⟨1059, 1061, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_63 :
    m9t02_04bbb_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_64 :
    m9t02_04bbb_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_65 :
    m9t02_04bbb_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_66 :
    m9t02_04bbb_odBoxOk 2
      ⟨1067, 1069, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_67 :
    m9t02_04bbb_odBoxOk 2
      ⟨1069, 1071, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_68 :
    m9t02_04bbb_odBoxOk 2
      ⟨1071, 1073, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_69 :
    m9t02_04bbb_odBoxOk 2
      ⟨1073, 1075, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_70 :
    m9t02_04bbb_odBoxOk 2
      ⟨1075, 1077, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_71 :
    m9t02_04bbb_odBoxOk 2
      ⟨1077, 1079, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_72 :
    m9t02_04bbb_odBoxOk 2
      ⟨1079, 1083, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_73 :
    m9t02_04bbb_odBoxOk 2
      ⟨1083, 1087, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_74 :
    m9t02_04bbb_odBoxOk 2
      ⟨1087, 1091, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_75 :
    m9t02_04bbb_odBoxOk 2
      ⟨1091, 1095, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_76 :
    m9t02_04bbb_odBoxOk 2
      ⟨1095, 1099, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_77 :
    m9t02_04bbb_odBoxOk 2
      ⟨1099, 1103, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_78 :
    m9t02_04bbb_odBoxOk 2
      ⟨1103, 1107, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_79 :
    m9t02_04bbb_odBoxOk 2
      ⟨1107, 1111, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_80 :
    m9t02_04bbb_odBoxOk 2
      ⟨1111, 1115, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_81 :
    m9t02_04bbb_odBoxOk 2
      ⟨1115, 1119, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_82 :
    m9t02_04bbb_odBoxOk 2
      ⟨1119, 1123, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_83 :
    m9t02_04bbb_odBoxOk 2
      ⟨1123, 1127, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_84 :
    m9t02_04bbb_odBoxOk 2
      ⟨1127, 1131, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_85 :
    m9t02_04bbb_odBoxOk 2
      ⟨1131, 1135, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_86 :
    m9t02_04bbb_odBoxOk 2
      ⟨1135, 1139, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_87 :
    m9t02_04bbb_odBoxOk 2
      ⟨1139, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_88 :
    m9t02_04bbb_odBoxOk 2
      ⟨1143, 1147, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_89 :
    m9t02_04bbb_odBoxOk 2
      ⟨1147, 1151, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_90 :
    m9t02_04bbb_odBoxOk 2
      ⟨1151, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_91 :
    m9t02_04bbb_odBoxOk 2
      ⟨1155, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_92 :
    m9t02_04bbb_odBoxOk 2
      ⟨1159, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_93 :
    m9t02_04bbb_odBoxOk 2
      ⟨1163, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_94 :
    m9t02_04bbb_odBoxOk 2
      ⟨1167, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_95 :
    m9t02_04bbb_odBoxOk 2
      ⟨1171, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_96 :
    m9t02_04bbb_odBoxOk 2
      ⟨1175, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_97 :
    m9t02_04bbb_odBoxOk 2
      ⟨1179, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_98 :
    m9t02_04bbb_odBoxOk 2
      ⟨1183, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_99 :
    m9t02_04bbb_odBoxOk 2
      ⟨1187, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_100 :
    m9t02_04bbb_odBoxOk 2
      ⟨1191, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_101 :
    m9t02_04bbb_odBoxOk 2
      ⟨1195, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_102 :
    m9t02_04bbb_odBoxOk 2
      ⟨1199, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_103 :
    m9t02_04bbb_odBoxOk 2
      ⟨1203, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_104 :
    m9t02_04bbb_odBoxOk 2
      ⟨1207, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_105 :
    m9t02_04bbb_odBoxOk 2
      ⟨1211, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_106 :
    m9t02_04bbb_odBoxOk 2
      ⟨1215, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_107 :
    m9t02_04bbb_odBoxOk 2
      ⟨1219, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_108 :
    m9t02_04bbb_odBoxOk 2
      ⟨1223, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_109 :
    m9t02_04bbb_odBoxOk 2
      ⟨1227, 1231, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_110 :
    m9t02_04bbb_odBoxOk 2
      ⟨1231, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_111 :
    m9t02_04bbb_odBoxOk 2
      ⟨1235, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_112 :
    m9t02_04bbb_odBoxOk 2
      ⟨1239, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_113 :
    m9t02_04bbb_odBoxOk 2
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_114 :
    m9t02_04bbb_odBoxOk 2
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_115 :
    m9t02_04bbb_odBoxOk 2
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_116 :
    m9t02_04bbb_odBoxOk 2
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_117 :
    m9t02_04bbb_odBoxOk 2
      ⟨1259, 1263, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_118 :
    m9t02_04bbb_odBoxOk 2
      ⟨1263, 1267, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_119 :
    m9t02_04bbb_odBoxOk 2
      ⟨1267, 1271, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_120 :
    m9t02_04bbb_odBoxOk 2
      ⟨1271, 1275, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_121 :
    m9t02_04bbb_odBoxOk 2
      ⟨1275, 1279, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_122 :
    m9t02_04bbb_odBoxOk 2
      ⟨1279, 1283, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_123 :
    m9t02_04bbb_odBoxOk 2
      ⟨1283, 1287, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_124 :
    m9t02_04bbb_odBoxOk 2
      ⟨1287, 1291, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_125 :
    m9t02_04bbb_odBoxOk 2
      ⟨1291, 1295, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_126 :
    m9t02_04bbb_odBoxOk 2
      ⟨1295, 1299, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_127 :
    m9t02_04bbb_odBoxOk 2
      ⟨1299, 1303, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_128 :
    m9t02_04bbb_odBoxOk 2
      ⟨1303, 1307, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_129 :
    m9t02_04bbb_odBoxOk 2
      ⟨1307, 1311, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_130 :
    m9t02_04bbb_odBoxOk 2
      ⟨1311, 1315, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_131 :
    m9t02_04bbb_odBoxOk 2
      ⟨1315, 1319, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_132 :
    m9t02_04bbb_odBoxOk 2
      ⟨1319, 1323, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_133 :
    m9t02_04bbb_odBoxOk 2
      ⟨1323, 1327, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_134 :
    m9t02_04bbb_odBoxOk 2
      ⟨1327, 1331, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_135 :
    m9t02_04bbb_odBoxOk 2
      ⟨1331, 1335, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_136 :
    m9t02_04bbb_odBoxOk 2
      ⟨1335, 1339, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_137 :
    m9t02_04bbb_odBoxOk 2
      ⟨1339, 1343, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_138 :
    m9t02_04bbb_odBoxOk 2
      ⟨1343, 1347, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_139 :
    m9t02_04bbb_odBoxOk 2
      ⟨1347, 1351, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_140 :
    m9t02_04bbb_odBoxOk 2
      ⟨1351, 1355, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_141 :
    m9t02_04bbb_odBoxOk 2
      ⟨1355, 1359, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_142 :
    m9t02_04bbb_odBoxOk 2
      ⟨1359, 1363, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_143 :
    m9t02_04bbb_odBoxOk 2
      ⟨1363, 1367, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_144 :
    m9t02_04bbb_odBoxOk 2
      ⟨1367, 1371, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_145 :
    m9t02_04bbb_odBoxOk 2
      ⟨1371, 1375, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_146 :
    m9t02_04bbb_odBoxOk 2
      ⟨1375, 1379, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_147 :
    m9t02_04bbb_odBoxOk 2
      ⟨1379, 1383, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_148 :
    m9t02_04bbb_odBoxOk 2
      ⟨1383, 1387, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_149 :
    m9t02_04bbb_odBoxOk 2
      ⟨1387, 1391, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_150 :
    m9t02_04bbb_odBoxOk 2
      ⟨1391, 1395, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_151 :
    m9t02_04bbb_odBoxOk 2
      ⟨1395, 1399, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_152 :
    m9t02_04bbb_odBoxOk 2
      ⟨1399, 1403, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_153 :
    m9t02_04bbb_odBoxOk 2
      ⟨1403, 1407, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_154 :
    m9t02_04bbb_odBoxOk 2
      ⟨1407, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_155 :
    m9t02_04bbb_odBoxOk 2
      ⟨1411, 1415, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_156 :
    m9t02_04bbb_odBoxOk 2
      ⟨1415, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_157 :
    m9t02_04bbb_odBoxOk 2
      ⟨1419, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_158 :
    m9t02_04bbb_odBoxOk 2
      ⟨1423, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_159 :
    m9t02_04bbb_odBoxOk 2
      ⟨1427, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_160 :
    m9t02_04bbb_odBoxOk 2
      ⟨1431, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_161 :
    m9t02_04bbb_odBoxOk 2
      ⟨1435, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_162 :
    m9t02_04bbb_odBoxOk 2
      ⟨1439, 1443, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_163 :
    m9t02_04bbb_odBoxOk 2
      ⟨1443, 1447, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_164 :
    m9t02_04bbb_odBoxOk 2
      ⟨1447, 1451, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_165 :
    m9t02_04bbb_odBoxOk 2
      ⟨1451, 1455, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_166 :
    m9t02_04bbb_odBoxOk 2
      ⟨1455, 1459, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_167 :
    m9t02_04bbb_odBoxOk 2
      ⟨1459, 1463, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_168 :
    m9t02_04bbb_odBoxOk 2
      ⟨1463, 1467, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_169 :
    m9t02_04bbb_odBoxOk 2
      ⟨1467, 1471, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_170 :
    m9t02_04bbb_odBoxOk 2
      ⟨1471, 1479, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_171 :
    m9t02_04bbb_odBoxOk 2
      ⟨1479, 1487, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_172 :
    m9t02_04bbb_odBoxOk 2
      ⟨1487, 1495, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_173 :
    m9t02_04bbb_odBoxOk 2
      ⟨1495, 1503, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_174 :
    m9t02_04bbb_odBoxOk 2
      ⟨1503, 1511, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_175 :
    m9t02_04bbb_odBoxOk 2
      ⟨1511, 1519, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_176 :
    m9t02_04bbb_odBoxOk 2
      ⟨1519, 1527, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_177 :
    m9t02_04bbb_odBoxOk 2
      ⟨1527, 1535, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_178 :
    m9t02_04bbb_odBoxOk 2
      ⟨1535, 1543, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_179 :
    m9t02_04bbb_odBoxOk 2
      ⟨1543, 1551, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_180 :
    m9t02_04bbb_odBoxOk 2
      ⟨1551, 1559, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_181 :
    m9t02_04bbb_odBoxOk 2
      ⟨1559, 1567, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_182 :
    m9t02_04bbb_odBoxOk 2
      ⟨1567, 1575, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_183 :
    m9t02_04bbb_odBoxOk 2
      ⟨1575, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_184 :
    m9t02_04bbb_odBoxOk 2
      ⟨1583, 1591, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_185 :
    m9t02_04bbb_odBoxOk 2
      ⟨1591, 1599, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_186 :
    m9t02_04bbb_odBoxOk 2
      ⟨1599, 1607, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_187 :
    m9t02_04bbb_odBoxOk 2
      ⟨1607, 1615, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_188 :
    m9t02_04bbb_odBoxOk 2
      ⟨1615, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_189 :
    m9t02_04bbb_odBoxOk 2
      ⟨1623, 1631, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_190 :
    m9t02_04bbb_odBoxOk 2
      ⟨1631, 1639, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_191 :
    m9t02_04bbb_odBoxOk 2
      ⟨1639, 1647, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_192 :
    m9t02_04bbb_odBoxOk 2
      ⟨1647, 1655, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_193 :
    m9t02_04bbb_odBoxOk 2
      ⟨1655, 1663, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_194 :
    m9t02_04bbb_odBoxOk 2
      ⟨1663, 1671, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_195 :
    m9t02_04bbb_odBoxOk 2
      ⟨1671, 1679, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_196 :
    m9t02_04bbb_odBoxOk 2
      ⟨1679, 1687, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_197 :
    m9t02_04bbb_odBoxOk 2
      ⟨1687, 1695, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_198 :
    m9t02_04bbb_odBoxOk 2
      ⟨1695, 1703, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_199 :
    m9t02_04bbb_odBoxOk 2
      ⟨1703, 1711, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_200 :
    m9t02_04bbb_odBoxOk 2
      ⟨1711, 1727, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_201 :
    m9t02_04bbb_odBoxOk 2
      ⟨1727, 1743, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_202 :
    m9t02_04bbb_odBoxOk 2
      ⟨1743, 1759, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_203 :
    m9t02_04bbb_odBoxOk 2
      ⟨1759, 1775, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_204 :
    m9t02_04bbb_odBoxOk 2
      ⟨1775, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_205 :
    m9t02_04bbb_odBoxOk 2
      ⟨1791, 1807, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_206 :
    m9t02_04bbb_odBoxOk 2
      ⟨1807, 1823, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_207 :
    m9t02_04bbb_odBoxOk 2
      ⟨1823, 1839, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_208 :
    m9t02_04bbb_odBoxOk 2
      ⟨1839, 1855, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_209 :
    m9t02_04bbb_odBoxOk 2
      ⟨1855, 1871, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_210 :
    m9t02_04bbb_odBoxOk 2
      ⟨1871, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_211 :
    m9t02_04bbb_odBoxOk 2
      ⟨1887, 1903, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_212 :
    m9t02_04bbb_odBoxOk 2
      ⟨1903, 1919, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_213 :
    m9t02_04bbb_odBoxOk 2
      ⟨1919, 1935, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_214 :
    m9t02_04bbb_odBoxOk 2
      ⟨1935, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_215 :
    m9t02_04bbb_odBoxOk 2
      ⟨1951, 1967, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_216 :
    m9t02_04bbb_odBoxOk 2
      ⟨1967, 1983, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_217 :
    m9t02_04bbb_odBoxOk 2
      ⟨1983, 1999, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_218 :
    m9t02_04bbb_odBoxOk 2
      ⟨1999, 2015, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_219 :
    m9t02_04bbb_odBoxOk 2
      ⟨2015, 2031, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_220 :
    m9t02_04bbb_odBoxOk 2
      ⟨2031, 2047, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_221 :
    m9t02_04bbb_odBoxOk 2
      ⟨2047, 2063, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_222 :
    m9t02_04bbb_odBoxOk 2
      ⟨2063, 2095, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_223 :
    m9t02_04bbb_odBoxOk 2
      ⟨2095, 2127, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_224 :
    m9t02_04bbb_odBoxOk 2
      ⟨2127, 2159, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_225 :
    m9t02_04bbb_odBoxOk 2
      ⟨2159, 2191, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_226 :
    m9t02_04bbb_odBoxOk 2
      ⟨2191, 2223, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_227 :
    m9t02_04bbb_odBoxOk 2
      ⟨2223, 2255, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_228 :
    m9t02_04bbb_odBoxOk 2
      ⟨2255, 2287, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_229 :
    m9t02_04bbb_odBoxOk 2
      ⟨2287, 2319, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_230 :
    m9t02_04bbb_odBoxOk 2
      ⟨2319, 2351, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_231 :
    m9t02_04bbb_odBoxOk 2
      ⟨2351, 2383, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_232 :
    m9t02_04bbb_odBoxOk 2
      ⟨2383, 2415, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_233 :
    m9t02_04bbb_odBoxOk 2
      ⟨2415, 2447, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_234 :
    m9t02_04bbb_odBoxOk 2
      ⟨2447, 2479, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_235 :
    m9t02_04bbb_odBoxOk 2
      ⟨2479, 2511, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_236 :
    m9t02_04bbb_odBoxOk 2
      ⟨2511, 2543, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_237 :
    m9t02_04bbb_odBoxOk 2
      ⟨2543, 2575, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_238 :
    m9t02_04bbb_odBoxOk 2
      ⟨2575, 2607, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_239 :
    m9t02_04bbb_odBoxOk 2
      ⟨2607, 2639, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_240 :
    m9t02_04bbb_odBoxOk 2
      ⟨2639, 2703, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_241 :
    m9t02_04bbb_odBoxOk 2
      ⟨2703, 2767, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_242 :
    m9t02_04bbb_odBoxOk 2
      ⟨2767, 2831, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_243 :
    m9t02_04bbb_odBoxOk 2
      ⟨2831, 2895, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_244 :
    m9t02_04bbb_odBoxOk 2
      ⟨2895, 2959, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_245 :
    m9t02_04bbb_odBoxOk 2
      ⟨2959, 3023, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_246 :
    m9t02_04bbb_odBoxOk 2
      ⟨3023, 3087, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_247 :
    m9t02_04bbb_odBoxOk 2
      ⟨3087, 3151, 256, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_248 :
    m9t02_04bbb_odBoxOk 2
      ⟨3151, 3215, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_249 :
    m9t02_04bbb_odBoxOk 2
      ⟨3215, 3279, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_250 :
    m9t02_04bbb_odBoxOk 2
      ⟨3279, 3343, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_251 :
    m9t02_04bbb_odBoxOk 2
      ⟨3343, 3407, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_252 :
    m9t02_04bbb_odBoxOk 2
      ⟨3407, 3471, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_253 :
    m9t02_04bbb_odBoxOk 2
      ⟨3471, 3535, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_254 :
    m9t02_04bbb_odBoxOk 2
      ⟨3535, 3599, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_255 :
    m9t02_04bbb_odBoxOk 2
      ⟨3599, 3663, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_256 :
    m9t02_04bbb_odBoxOk 2
      ⟨3663, 3791, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_257 :
    m9t02_04bbb_odBoxOk 2
      ⟨3791, 3919, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_258 :
    m9t02_04bbb_odBoxOk 2
      ⟨3919, 4047, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_259 :
    m9t02_04bbb_odBoxOk 2
      ⟨4047, 4175, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_260 :
    m9t02_04bbb_odBoxOk 2
      ⟨4175, 4303, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_261 :
    m9t02_04bbb_odBoxOk 2
      ⟨4303, 4431, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_262 :
    m9t02_04bbb_odBoxOk 2
      ⟨4431, 4559, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_263 :
    m9t02_04bbb_odBoxOk 2
      ⟨4559, 4687, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_264 :
    m9t02_04bbb_odBoxOk 2
      ⟨4687, 4815, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_265 :
    m9t02_04bbb_odBoxOk 2
      ⟨4815, 4943, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_266 :
    m9t02_04bbb_odBoxOk 2
      ⟨4943, 5071, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_267 :
    m9t02_04bbb_odBoxOk 2
      ⟨5071, 5199, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_268 :
    m9t02_04bbb_odBoxOk 2
      ⟨5199, 5327, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_269 :
    m9t02_04bbb_odBoxOk 2
      ⟨5327, 5455, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_270 :
    m9t02_04bbb_odBoxOk 2
      ⟨5455, 5583, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_271 :
    m9t02_04bbb_odBoxOk 2
      ⟨5583, 5711, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_272 :
    m9t02_04bbb_odBoxOk 2
      ⟨5711, 5967, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_273 :
    m9t02_04bbb_odBoxOk 2
      ⟨5967, 6223, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_274 :
    m9t02_04bbb_odBoxOk 2
      ⟨6223, 6479, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_275 :
    m9t02_04bbb_odBoxOk 2
      ⟨6479, 6735, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_276 :
    m9t02_04bbb_odBoxOk 2
      ⟨6735, 6991, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_277 :
    m9t02_04bbb_odBoxOk 2
      ⟨6991, 7247, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_278 :
    m9t02_04bbb_odBoxOk 2
      ⟨7247, 7503, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_279 :
    m9t02_04bbb_odBoxOk 2
      ⟨7503, 7759, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_280 :
    m9t02_04bbb_odBoxOk 2
      ⟨7759, 8015, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_281 :
    m9t02_04bbb_odBoxOk 2
      ⟨8015, 8271, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_282 :
    m9t02_04bbb_odBoxOk 2
      ⟨8271, 8527, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_283 :
    m9t02_04bbb_odBoxOk 2
      ⟨8527, 8783, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_284 :
    m9t02_04bbb_odBoxOk 2
      ⟨8783, 9039, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_285 :
    m9t02_04bbb_odBoxOk 2
      ⟨9039, 9295, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_286 :
    m9t02_04bbb_odBoxOk 2
      ⟨9295, 9551, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_287 :
    m9t02_04bbb_odBoxOk 2
      ⟨9551, 10063, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_288 :
    m9t02_04bbb_odBoxOk 2
      ⟨10063, 10575, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_289 :
    m9t02_04bbb_odBoxOk 2
      ⟨10575, 11087, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_290 :
    m9t02_04bbb_odBoxOk 2
      ⟨11087, 11599, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_291 :
    m9t02_04bbb_odBoxOk 2
      ⟨23198, 23887, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_292 :
    m9t02_04bbb_odBoxOk 2
      ⟨23887, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      1055 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      3 1 (m9t02_04bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_59 <|
  hr
private theorem m9t02_04bbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      1271 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      1055 256 (m9t02_04bbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_119 <|
  hr
private theorem m9t02_04bbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      1551 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      1271 256 (m9t02_04bbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_179 <|
  hr
private theorem m9t02_04bbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      2639 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      1551 256 (m9t02_04bbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_239 <|
  hr
private theorem m9t02_04bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      2639 256 m9t02_04bbb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbb_od2_292 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2
      48 1
      3 1 m9t02_04bbb_od2_boxes = true :=
  m9t02_04bbb_od2_ok_s0 <|
  m9t02_04bbb_od2_ok_s1 <|
  m9t02_04bbb_od2_ok_s2 <|
  m9t02_04bbb_od2_ok_s3 <|
  m9t02_04bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
