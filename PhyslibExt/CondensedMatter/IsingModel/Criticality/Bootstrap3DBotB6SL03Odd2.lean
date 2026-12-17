/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03Core

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.39675,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_03_od2_0 :
    b6sl_03_odBoxOk 2
      ⟨24, 25, 8, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_1 :
    b6sl_03_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_2 :
    b6sl_03_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_3 :
    b6sl_03_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_4 :
    b6sl_03_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_5 :
    b6sl_03_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_6 :
    b6sl_03_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_7 :
    b6sl_03_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_8 :
    b6sl_03_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_9 :
    b6sl_03_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_10 :
    b6sl_03_odBoxOk 2
      ⟨115, 116, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_11 :
    b6sl_03_odBoxOk 2
      ⟨232, 233, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_12 :
    b6sl_03_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_13 :
    b6sl_03_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_14 :
    b6sl_03_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_15 :
    b6sl_03_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_16 :
    b6sl_03_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_17 :
    b6sl_03_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_18 :
    b6sl_03_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_19 :
    b6sl_03_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_20 :
    b6sl_03_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_21 :
    b6sl_03_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_22 :
    b6sl_03_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_23 :
    b6sl_03_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_24 :
    b6sl_03_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_25 :
    b6sl_03_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_26 :
    b6sl_03_odBoxOk 2
      ⟨494, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_27 :
    b6sl_03_odBoxOk 2
      ⟨495, 496, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_28 :
    b6sl_03_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_29 :
    b6sl_03_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_30 :
    b6sl_03_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_31 :
    b6sl_03_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_32 :
    b6sl_03_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_33 :
    b6sl_03_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_34 :
    b6sl_03_odBoxOk 2
      ⟨502, 503, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_35 :
    b6sl_03_odBoxOk 2
      ⟨503, 504, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_36 :
    b6sl_03_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_37 :
    b6sl_03_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_38 :
    b6sl_03_odBoxOk 2
      ⟨506, 507, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_39 :
    b6sl_03_odBoxOk 2
      ⟨507, 508, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_40 :
    b6sl_03_odBoxOk 2
      ⟨508, 509, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_41 :
    b6sl_03_odBoxOk 2
      ⟨1018, 1019, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_42 :
    b6sl_03_odBoxOk 2
      ⟨1019, 1020, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_43 :
    b6sl_03_odBoxOk 2
      ⟨1020, 1021, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_44 :
    b6sl_03_odBoxOk 2
      ⟨1021, 1022, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_45 :
    b6sl_03_odBoxOk 2
      ⟨1022, 1023, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_46 :
    b6sl_03_odBoxOk 2
      ⟨1023, 1024, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_47 :
    b6sl_03_odBoxOk 2
      ⟨1024, 1025, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_48 :
    b6sl_03_odBoxOk 2
      ⟨1025, 1026, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_49 :
    b6sl_03_odBoxOk 2
      ⟨1026, 1027, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_50 :
    b6sl_03_odBoxOk 2
      ⟨1027, 1028, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_51 :
    b6sl_03_odBoxOk 2
      ⟨1028, 1029, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_52 :
    b6sl_03_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_53 :
    b6sl_03_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_54 :
    b6sl_03_odBoxOk 2
      ⟨1031, 1033, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_55 :
    b6sl_03_odBoxOk 2
      ⟨1033, 1035, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_56 :
    b6sl_03_odBoxOk 2
      ⟨1035, 1037, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_57 :
    b6sl_03_odBoxOk 2
      ⟨1037, 1039, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_58 :
    b6sl_03_odBoxOk 2
      ⟨1039, 1041, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_59 :
    b6sl_03_odBoxOk 2
      ⟨1041, 1043, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_60 :
    b6sl_03_odBoxOk 2
      ⟨1043, 1045, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_61 :
    b6sl_03_odBoxOk 2
      ⟨1045, 1047, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_62 :
    b6sl_03_odBoxOk 2
      ⟨1047, 1049, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_63 :
    b6sl_03_odBoxOk 2
      ⟨1049, 1051, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_64 :
    b6sl_03_odBoxOk 2
      ⟨1051, 1053, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_65 :
    b6sl_03_odBoxOk 2
      ⟨1053, 1055, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_66 :
    b6sl_03_odBoxOk 2
      ⟨1055, 1057, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_67 :
    b6sl_03_odBoxOk 2
      ⟨1057, 1059, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_68 :
    b6sl_03_odBoxOk 2
      ⟨1059, 1061, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_69 :
    b6sl_03_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_70 :
    b6sl_03_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_71 :
    b6sl_03_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_72 :
    b6sl_03_odBoxOk 2
      ⟨1067, 1069, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_73 :
    b6sl_03_odBoxOk 2
      ⟨1069, 1071, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_74 :
    b6sl_03_odBoxOk 2
      ⟨1071, 1073, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_75 :
    b6sl_03_odBoxOk 2
      ⟨1073, 1075, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_76 :
    b6sl_03_odBoxOk 2
      ⟨1075, 1077, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_77 :
    b6sl_03_odBoxOk 2
      ⟨1077, 1079, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_78 :
    b6sl_03_odBoxOk 2
      ⟨1079, 1081, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_79 :
    b6sl_03_odBoxOk 2
      ⟨1081, 1083, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_80 :
    b6sl_03_odBoxOk 2
      ⟨1083, 1085, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_81 :
    b6sl_03_odBoxOk 2
      ⟨1085, 1087, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_82 :
    b6sl_03_odBoxOk 2
      ⟨1087, 1089, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_83 :
    b6sl_03_odBoxOk 2
      ⟨1089, 1091, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_84 :
    b6sl_03_odBoxOk 2
      ⟨1091, 1093, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_85 :
    b6sl_03_odBoxOk 2
      ⟨1093, 1095, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_86 :
    b6sl_03_odBoxOk 2
      ⟨1095, 1097, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_87 :
    b6sl_03_odBoxOk 2
      ⟨1097, 1099, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_88 :
    b6sl_03_odBoxOk 2
      ⟨1099, 1101, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_89 :
    b6sl_03_odBoxOk 2
      ⟨1101, 1103, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_90 :
    b6sl_03_odBoxOk 2
      ⟨1103, 1107, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_91 :
    b6sl_03_odBoxOk 2
      ⟨1107, 1111, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_92 :
    b6sl_03_odBoxOk 2
      ⟨1111, 1115, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_93 :
    b6sl_03_odBoxOk 2
      ⟨1115, 1119, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_94 :
    b6sl_03_odBoxOk 2
      ⟨1119, 1123, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_95 :
    b6sl_03_odBoxOk 2
      ⟨1123, 1127, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_96 :
    b6sl_03_odBoxOk 2
      ⟨1127, 1131, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_97 :
    b6sl_03_odBoxOk 2
      ⟨1131, 1133, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_98 :
    b6sl_03_odBoxOk 2
      ⟨1133, 1135, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_99 :
    b6sl_03_odBoxOk 2
      ⟨1135, 1137, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_100 :
    b6sl_03_odBoxOk 2
      ⟨1137, 1139, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_101 :
    b6sl_03_odBoxOk 2
      ⟨1139, 1141, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_102 :
    b6sl_03_odBoxOk 2
      ⟨1141, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_103 :
    b6sl_03_odBoxOk 2
      ⟨1143, 1145, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_104 :
    b6sl_03_odBoxOk 2
      ⟨1145, 1147, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_105 :
    b6sl_03_odBoxOk 2
      ⟨1147, 1149, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_106 :
    b6sl_03_odBoxOk 2
      ⟨1149, 1151, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_107 :
    b6sl_03_odBoxOk 2
      ⟨1151, 1153, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_108 :
    b6sl_03_odBoxOk 2
      ⟨1153, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_109 :
    b6sl_03_odBoxOk 2
      ⟨1155, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_110 :
    b6sl_03_odBoxOk 2
      ⟨1157, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_111 :
    b6sl_03_odBoxOk 2
      ⟨1159, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_112 :
    b6sl_03_odBoxOk 2
      ⟨1161, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_113 :
    b6sl_03_odBoxOk 2
      ⟨1163, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_114 :
    b6sl_03_odBoxOk 2
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_115 :
    b6sl_03_odBoxOk 2
      ⟨1167, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_116 :
    b6sl_03_odBoxOk 2
      ⟨1169, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_117 :
    b6sl_03_odBoxOk 2
      ⟨1171, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_118 :
    b6sl_03_odBoxOk 2
      ⟨1173, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_119 :
    b6sl_03_odBoxOk 2
      ⟨1175, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_120 :
    b6sl_03_odBoxOk 2
      ⟨1177, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_121 :
    b6sl_03_odBoxOk 2
      ⟨1179, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_122 :
    b6sl_03_odBoxOk 2
      ⟨1181, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_123 :
    b6sl_03_odBoxOk 2
      ⟨1183, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_124 :
    b6sl_03_odBoxOk 2
      ⟨1185, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_125 :
    b6sl_03_odBoxOk 2
      ⟨1187, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_126 :
    b6sl_03_odBoxOk 2
      ⟨1189, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_127 :
    b6sl_03_odBoxOk 2
      ⟨1191, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_128 :
    b6sl_03_odBoxOk 2
      ⟨1193, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_129 :
    b6sl_03_odBoxOk 2
      ⟨1195, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_130 :
    b6sl_03_odBoxOk 2
      ⟨1197, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_131 :
    b6sl_03_odBoxOk 2
      ⟨1199, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_132 :
    b6sl_03_odBoxOk 2
      ⟨1201, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_133 :
    b6sl_03_odBoxOk 2
      ⟨1203, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_134 :
    b6sl_03_odBoxOk 2
      ⟨1205, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_135 :
    b6sl_03_odBoxOk 2
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_136 :
    b6sl_03_odBoxOk 2
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_137 :
    b6sl_03_odBoxOk 2
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_138 :
    b6sl_03_odBoxOk 2
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_139 :
    b6sl_03_odBoxOk 2
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_140 :
    b6sl_03_odBoxOk 2
      ⟨1217, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_141 :
    b6sl_03_odBoxOk 2
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_142 :
    b6sl_03_odBoxOk 2
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_143 :
    b6sl_03_odBoxOk 2
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_144 :
    b6sl_03_odBoxOk 2
      ⟨1225, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_145 :
    b6sl_03_odBoxOk 2
      ⟨1227, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_146 :
    b6sl_03_odBoxOk 2
      ⟨1229, 1231, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_147 :
    b6sl_03_odBoxOk 2
      ⟨1231, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_148 :
    b6sl_03_odBoxOk 2
      ⟨1233, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_149 :
    b6sl_03_odBoxOk 2
      ⟨1235, 1239, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_150 :
    b6sl_03_odBoxOk 2
      ⟨1239, 1243, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_151 :
    b6sl_03_odBoxOk 2
      ⟨1243, 1247, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_152 :
    b6sl_03_odBoxOk 2
      ⟨1247, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_153 :
    b6sl_03_odBoxOk 2
      ⟨1251, 1255, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_154 :
    b6sl_03_odBoxOk 2
      ⟨1255, 1259, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_155 :
    b6sl_03_odBoxOk 2
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_156 :
    b6sl_03_odBoxOk 2
      ⟨1263, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_157 :
    b6sl_03_odBoxOk 2
      ⟨1267, 1271, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_158 :
    b6sl_03_odBoxOk 2
      ⟨1271, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_159 :
    b6sl_03_odBoxOk 2
      ⟨1275, 1279, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_160 :
    b6sl_03_odBoxOk 2
      ⟨1279, 1283, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_161 :
    b6sl_03_odBoxOk 2
      ⟨1283, 1287, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_162 :
    b6sl_03_odBoxOk 2
      ⟨1287, 1291, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_163 :
    b6sl_03_odBoxOk 2
      ⟨1291, 1295, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_164 :
    b6sl_03_odBoxOk 2
      ⟨1295, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_165 :
    b6sl_03_odBoxOk 2
      ⟨1299, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_166 :
    b6sl_03_odBoxOk 2
      ⟨1303, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_167 :
    b6sl_03_odBoxOk 2
      ⟨1307, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_168 :
    b6sl_03_odBoxOk 2
      ⟨1311, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_169 :
    b6sl_03_odBoxOk 2
      ⟨1315, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_170 :
    b6sl_03_odBoxOk 2
      ⟨1319, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_171 :
    b6sl_03_odBoxOk 2
      ⟨1323, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_172 :
    b6sl_03_odBoxOk 2
      ⟨1327, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_173 :
    b6sl_03_odBoxOk 2
      ⟨1331, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_174 :
    b6sl_03_odBoxOk 2
      ⟨1335, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_175 :
    b6sl_03_odBoxOk 2
      ⟨1339, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_176 :
    b6sl_03_odBoxOk 2
      ⟨1343, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_177 :
    b6sl_03_odBoxOk 2
      ⟨1347, 1351, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_178 :
    b6sl_03_odBoxOk 2
      ⟨1351, 1355, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_179 :
    b6sl_03_odBoxOk 2
      ⟨1355, 1359, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_180 :
    b6sl_03_odBoxOk 2
      ⟨1359, 1363, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_181 :
    b6sl_03_odBoxOk 2
      ⟨1363, 1367, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_182 :
    b6sl_03_odBoxOk 2
      ⟨1367, 1371, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_183 :
    b6sl_03_odBoxOk 2
      ⟨1371, 1375, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_184 :
    b6sl_03_odBoxOk 2
      ⟨1375, 1379, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_185 :
    b6sl_03_odBoxOk 2
      ⟨1379, 1383, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_186 :
    b6sl_03_odBoxOk 2
      ⟨1383, 1391, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_187 :
    b6sl_03_odBoxOk 2
      ⟨1391, 1399, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_188 :
    b6sl_03_odBoxOk 2
      ⟨1399, 1407, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_189 :
    b6sl_03_odBoxOk 2
      ⟨1407, 1415, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_190 :
    b6sl_03_odBoxOk 2
      ⟨1415, 1423, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_191 :
    b6sl_03_odBoxOk 2
      ⟨1423, 1431, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_192 :
    b6sl_03_odBoxOk 2
      ⟨1431, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_193 :
    b6sl_03_odBoxOk 2
      ⟨1439, 1447, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_194 :
    b6sl_03_odBoxOk 2
      ⟨1447, 1455, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_195 :
    b6sl_03_odBoxOk 2
      ⟨1455, 1463, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_196 :
    b6sl_03_odBoxOk 2
      ⟨1463, 1471, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_197 :
    b6sl_03_odBoxOk 2
      ⟨1471, 1479, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_198 :
    b6sl_03_odBoxOk 2
      ⟨1479, 1487, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_199 :
    b6sl_03_odBoxOk 2
      ⟨1487, 1495, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_200 :
    b6sl_03_odBoxOk 2
      ⟨1495, 1503, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_201 :
    b6sl_03_odBoxOk 2
      ⟨1503, 1511, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_202 :
    b6sl_03_odBoxOk 2
      ⟨1511, 1519, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_203 :
    b6sl_03_odBoxOk 2
      ⟨1519, 1527, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_204 :
    b6sl_03_odBoxOk 2
      ⟨1527, 1535, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_205 :
    b6sl_03_odBoxOk 2
      ⟨1535, 1543, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_206 :
    b6sl_03_odBoxOk 2
      ⟨1543, 1551, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_207 :
    b6sl_03_odBoxOk 2
      ⟨1551, 1559, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_208 :
    b6sl_03_odBoxOk 2
      ⟨1559, 1567, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_209 :
    b6sl_03_odBoxOk 2
      ⟨1567, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_210 :
    b6sl_03_odBoxOk 2
      ⟨1575, 1583, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_211 :
    b6sl_03_odBoxOk 2
      ⟨1583, 1591, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_212 :
    b6sl_03_odBoxOk 2
      ⟨1591, 1599, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_213 :
    b6sl_03_odBoxOk 2
      ⟨1599, 1607, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_214 :
    b6sl_03_odBoxOk 2
      ⟨1607, 1615, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_215 :
    b6sl_03_odBoxOk 2
      ⟨1615, 1623, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_216 :
    b6sl_03_odBoxOk 2
      ⟨1623, 1631, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_217 :
    b6sl_03_odBoxOk 2
      ⟨1631, 1639, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_218 :
    b6sl_03_odBoxOk 2
      ⟨1639, 1647, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_219 :
    b6sl_03_odBoxOk 2
      ⟨1647, 1651, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_220 :
    b6sl_03_odBoxOk 2
      ⟨1651, 1655, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_221 :
    b6sl_03_odBoxOk 2
      ⟨1655, 1659, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_222 :
    b6sl_03_odBoxOk 2
      ⟨1659, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_223 :
    b6sl_03_odBoxOk 2
      ⟨1663, 1667, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_224 :
    b6sl_03_odBoxOk 2
      ⟨1667, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_225 :
    b6sl_03_odBoxOk 2
      ⟨1671, 1675, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_226 :
    b6sl_03_odBoxOk 2
      ⟨1675, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_227 :
    b6sl_03_odBoxOk 2
      ⟨1679, 1683, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_228 :
    b6sl_03_odBoxOk 2
      ⟨1683, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_229 :
    b6sl_03_odBoxOk 2
      ⟨1687, 1691, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_230 :
    b6sl_03_odBoxOk 2
      ⟨1691, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_231 :
    b6sl_03_odBoxOk 2
      ⟨1695, 1699, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_232 :
    b6sl_03_odBoxOk 2
      ⟨1699, 1703, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_233 :
    b6sl_03_odBoxOk 2
      ⟨1703, 1707, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_234 :
    b6sl_03_odBoxOk 2
      ⟨1707, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_235 :
    b6sl_03_odBoxOk 2
      ⟨1711, 1715, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_236 :
    b6sl_03_odBoxOk 2
      ⟨1715, 1719, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_237 :
    b6sl_03_odBoxOk 2
      ⟨1719, 1723, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_238 :
    b6sl_03_odBoxOk 2
      ⟨1723, 1727, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_239 :
    b6sl_03_odBoxOk 2
      ⟨1727, 1731, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_240 :
    b6sl_03_odBoxOk 2
      ⟨1731, 1735, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_241 :
    b6sl_03_odBoxOk 2
      ⟨1735, 1739, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_242 :
    b6sl_03_odBoxOk 2
      ⟨1739, 1743, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_243 :
    b6sl_03_odBoxOk 2
      ⟨1743, 1747, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_244 :
    b6sl_03_odBoxOk 2
      ⟨1747, 1751, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_245 :
    b6sl_03_odBoxOk 2
      ⟨1751, 1755, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_246 :
    b6sl_03_odBoxOk 2
      ⟨1755, 1759, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_247 :
    b6sl_03_odBoxOk 2
      ⟨1759, 1763, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_248 :
    b6sl_03_odBoxOk 2
      ⟨1763, 1767, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_249 :
    b6sl_03_odBoxOk 2
      ⟨1767, 1771, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_250 :
    b6sl_03_odBoxOk 2
      ⟨1771, 1775, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_251 :
    b6sl_03_odBoxOk 2
      ⟨1775, 1779, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_252 :
    b6sl_03_odBoxOk 2
      ⟨1779, 1783, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_253 :
    b6sl_03_odBoxOk 2
      ⟨1783, 1787, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_254 :
    b6sl_03_odBoxOk 2
      ⟨1787, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_255 :
    b6sl_03_odBoxOk 2
      ⟨1791, 1795, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_256 :
    b6sl_03_odBoxOk 2
      ⟨1795, 1799, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_257 :
    b6sl_03_odBoxOk 2
      ⟨1799, 1807, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_258 :
    b6sl_03_odBoxOk 2
      ⟨1807, 1815, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_259 :
    b6sl_03_odBoxOk 2
      ⟨1815, 1823, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_260 :
    b6sl_03_odBoxOk 2
      ⟨1823, 1831, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_261 :
    b6sl_03_odBoxOk 2
      ⟨1831, 1839, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_262 :
    b6sl_03_odBoxOk 2
      ⟨1839, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_263 :
    b6sl_03_odBoxOk 2
      ⟨1847, 1855, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_264 :
    b6sl_03_odBoxOk 2
      ⟨1855, 1863, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_265 :
    b6sl_03_odBoxOk 2
      ⟨1863, 1871, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_266 :
    b6sl_03_odBoxOk 2
      ⟨1871, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_267 :
    b6sl_03_odBoxOk 2
      ⟨1879, 1887, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_268 :
    b6sl_03_odBoxOk 2
      ⟨1887, 1895, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_269 :
    b6sl_03_odBoxOk 2
      ⟨1895, 1903, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_270 :
    b6sl_03_odBoxOk 2
      ⟨1903, 1911, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_271 :
    b6sl_03_odBoxOk 2
      ⟨1911, 1919, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_272 :
    b6sl_03_odBoxOk 2
      ⟨1919, 1927, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_273 :
    b6sl_03_odBoxOk 2
      ⟨1927, 1935, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_274 :
    b6sl_03_odBoxOk 2
      ⟨1935, 1943, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_275 :
    b6sl_03_odBoxOk 2
      ⟨1943, 1951, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_276 :
    b6sl_03_odBoxOk 2
      ⟨1951, 1967, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_277 :
    b6sl_03_odBoxOk 2
      ⟨1967, 1983, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_278 :
    b6sl_03_odBoxOk 2
      ⟨1983, 1999, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_279 :
    b6sl_03_odBoxOk 2
      ⟨1999, 2015, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_280 :
    b6sl_03_odBoxOk 2
      ⟨2015, 2031, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_281 :
    b6sl_03_odBoxOk 2
      ⟨2031, 2047, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_282 :
    b6sl_03_odBoxOk 2
      ⟨2047, 2063, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_283 :
    b6sl_03_odBoxOk 2
      ⟨2063, 2079, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_284 :
    b6sl_03_odBoxOk 2
      ⟨2079, 2095, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_285 :
    b6sl_03_odBoxOk 2
      ⟨2095, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_286 :
    b6sl_03_odBoxOk 2
      ⟨2111, 2127, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_287 :
    b6sl_03_odBoxOk 2
      ⟨2127, 2143, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_288 :
    b6sl_03_odBoxOk 2
      ⟨2143, 2159, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_289 :
    b6sl_03_odBoxOk 2
      ⟨2159, 2175, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_290 :
    b6sl_03_odBoxOk 2
      ⟨2175, 2191, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_291 :
    b6sl_03_odBoxOk 2
      ⟨2191, 2207, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_292 :
    b6sl_03_odBoxOk 2
      ⟨2207, 2223, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_293 :
    b6sl_03_odBoxOk 2
      ⟨2223, 2255, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_294 :
    b6sl_03_odBoxOk 2
      ⟨2255, 2287, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_295 :
    b6sl_03_odBoxOk 2
      ⟨2287, 2319, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_296 :
    b6sl_03_odBoxOk 2
      ⟨2319, 2351, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_297 :
    b6sl_03_odBoxOk 2
      ⟨2351, 2383, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_298 :
    b6sl_03_odBoxOk 2
      ⟨2383, 2415, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_299 :
    b6sl_03_odBoxOk 2
      ⟨2415, 2447, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_300 :
    b6sl_03_odBoxOk 2
      ⟨2447, 2479, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_301 :
    b6sl_03_odBoxOk 2
      ⟨2479, 2511, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_302 :
    b6sl_03_odBoxOk 2
      ⟨2511, 2543, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_303 :
    b6sl_03_odBoxOk 2
      ⟨2543, 2575, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_304 :
    b6sl_03_odBoxOk 2
      ⟨2575, 2607, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_305 :
    b6sl_03_odBoxOk 2
      ⟨2607, 2639, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_306 :
    b6sl_03_odBoxOk 2
      ⟨2639, 2671, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_307 :
    b6sl_03_odBoxOk 2
      ⟨2671, 2703, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_308 :
    b6sl_03_odBoxOk 2
      ⟨2703, 2735, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_309 :
    b6sl_03_odBoxOk 2
      ⟨2735, 2799, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_310 :
    b6sl_03_odBoxOk 2
      ⟨2799, 2863, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_311 :
    b6sl_03_odBoxOk 2
      ⟨2863, 2927, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_312 :
    b6sl_03_odBoxOk 2
      ⟨2927, 2991, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_313 :
    b6sl_03_odBoxOk 2
      ⟨2991, 3055, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_314 :
    b6sl_03_odBoxOk 2
      ⟨3055, 3119, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_315 :
    b6sl_03_odBoxOk 2
      ⟨3119, 3183, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_316 :
    b6sl_03_odBoxOk 2
      ⟨3183, 3247, 256, 36, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_317 :
    b6sl_03_odBoxOk 2
      ⟨3247, 3311, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_318 :
    b6sl_03_odBoxOk 2
      ⟨3311, 3375, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_319 :
    b6sl_03_odBoxOk 2
      ⟨3375, 3439, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_320 :
    b6sl_03_odBoxOk 2
      ⟨3439, 3503, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_321 :
    b6sl_03_odBoxOk 2
      ⟨3503, 3567, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_322 :
    b6sl_03_odBoxOk 2
      ⟨3567, 3631, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_323 :
    b6sl_03_odBoxOk 2
      ⟨3631, 3695, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_324 :
    b6sl_03_odBoxOk 2
      ⟨3695, 3759, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_325 :
    b6sl_03_odBoxOk 2
      ⟨3759, 3887, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_326 :
    b6sl_03_odBoxOk 2
      ⟨3887, 4015, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_327 :
    b6sl_03_odBoxOk 2
      ⟨4015, 4143, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_328 :
    b6sl_03_odBoxOk 2
      ⟨4143, 4271, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_329 :
    b6sl_03_odBoxOk 2
      ⟨4271, 4399, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_330 :
    b6sl_03_odBoxOk 2
      ⟨4399, 4527, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_331 :
    b6sl_03_odBoxOk 2
      ⟨4527, 4655, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_332 :
    b6sl_03_odBoxOk 2
      ⟨4655, 4783, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_333 :
    b6sl_03_odBoxOk 2
      ⟨4783, 4911, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_334 :
    b6sl_03_odBoxOk 2
      ⟨4911, 5039, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_335 :
    b6sl_03_odBoxOk 2
      ⟨5039, 5167, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_336 :
    b6sl_03_odBoxOk 2
      ⟨5167, 5295, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_337 :
    b6sl_03_odBoxOk 2
      ⟨5295, 5423, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_338 :
    b6sl_03_odBoxOk 2
      ⟨5423, 5551, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_339 :
    b6sl_03_odBoxOk 2
      ⟨5551, 5679, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_340 :
    b6sl_03_odBoxOk 2
      ⟨5679, 5807, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_341 :
    b6sl_03_odBoxOk 2
      ⟨5807, 6063, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_342 :
    b6sl_03_odBoxOk 2
      ⟨6063, 6319, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_343 :
    b6sl_03_odBoxOk 2
      ⟨6319, 6575, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_344 :
    b6sl_03_odBoxOk 2
      ⟨6575, 6831, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_345 :
    b6sl_03_odBoxOk 2
      ⟨6831, 7087, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_346 :
    b6sl_03_odBoxOk 2
      ⟨7087, 7343, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_347 :
    b6sl_03_odBoxOk 2
      ⟨7343, 7599, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_348 :
    b6sl_03_odBoxOk 2
      ⟨7599, 7855, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_349 :
    b6sl_03_odBoxOk 2
      ⟨7855, 8111, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_350 :
    b6sl_03_odBoxOk 2
      ⟨8111, 8367, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_351 :
    b6sl_03_odBoxOk 2
      ⟨8367, 8623, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_352 :
    b6sl_03_odBoxOk 2
      ⟨8623, 8879, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_353 :
    b6sl_03_odBoxOk 2
      ⟨8879, 9135, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_354 :
    b6sl_03_odBoxOk 2
      ⟨9135, 9391, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_355 :
    b6sl_03_odBoxOk 2
      ⟨9391, 9647, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_356 :
    b6sl_03_odBoxOk 2
      ⟨9647, 10159, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_357 :
    b6sl_03_odBoxOk 2
      ⟨10159, 10671, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_358 :
    b6sl_03_odBoxOk 2
      ⟨10671, 11183, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_359 :
    b6sl_03_odBoxOk 2
      ⟨11183, 11695, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_360 :
    b6sl_03_odBoxOk 2
      ⟨11695, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1043 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      3 1 (b6sl_03_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_59 <|
  hr
private theorem b6sl_03_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1177 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1043 256 (b6sl_03_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_119 <|
  hr
private theorem b6sl_03_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1359 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1177 256 (b6sl_03_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_179 <|
  hr
private theorem b6sl_03_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1731 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1359 256 (b6sl_03_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_239 <|
  hr
private theorem b6sl_03_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      2447 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      1731 256 (b6sl_03_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_299 <|
  hr
private theorem b6sl_03_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      11695 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      2447 256 (b6sl_03_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_359 <|
  hr
private theorem b6sl_03_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      11695 256 b6sl_03_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od2_360 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_03_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 2
      48 1
      3 1 b6sl_03_od2_boxes = true :=
  b6sl_03_od2_ok_s0 <|
  b6sl_03_od2_ok_s1 <|
  b6sl_03_od2_ok_s2 <|
  b6sl_03_od2_ok_s3 <|
  b6sl_03_od2_ok_s4 <|
  b6sl_03_od2_ok_s5 <|
  b6sl_03_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
