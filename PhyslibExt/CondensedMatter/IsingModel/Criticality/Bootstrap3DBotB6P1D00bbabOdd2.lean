/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbabCore

/-!
# Mixed Odd Chunk 2 for `[0.518312,0.5184]x[1.3935,1.39375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6p1d_00bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbab_od2_0 :
    b6p1d_00bbab_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_1 :
    b6p1d_00bbab_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_2 :
    b6p1d_00bbab_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_3 :
    b6p1d_00bbab_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_4 :
    b6p1d_00bbab_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_5 :
    b6p1d_00bbab_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_6 :
    b6p1d_00bbab_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_7 :
    b6p1d_00bbab_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_8 :
    b6p1d_00bbab_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_9 :
    b6p1d_00bbab_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_10 :
    b6p1d_00bbab_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_11 :
    b6p1d_00bbab_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_12 :
    b6p1d_00bbab_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_13 :
    b6p1d_00bbab_odBoxOk 2
      ⟨119, 120, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_14 :
    b6p1d_00bbab_odBoxOk 2
      ⟨120, 121, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_15 :
    b6p1d_00bbab_odBoxOk 2
      ⟨242, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_16 :
    b6p1d_00bbab_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_17 :
    b6p1d_00bbab_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_18 :
    b6p1d_00bbab_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_19 :
    b6p1d_00bbab_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_20 :
    b6p1d_00bbab_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_21 :
    b6p1d_00bbab_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_22 :
    b6p1d_00bbab_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_23 :
    b6p1d_00bbab_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_24 :
    b6p1d_00bbab_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_25 :
    b6p1d_00bbab_odBoxOk 2
      ⟨252, 253, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_26 :
    b6p1d_00bbab_odBoxOk 2
      ⟨506, 507, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_27 :
    b6p1d_00bbab_odBoxOk 2
      ⟨507, 508, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_28 :
    b6p1d_00bbab_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_29 :
    b6p1d_00bbab_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_30 :
    b6p1d_00bbab_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_31 :
    b6p1d_00bbab_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_32 :
    b6p1d_00bbab_odBoxOk 2
      ⟨512, 513, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_33 :
    b6p1d_00bbab_odBoxOk 2
      ⟨513, 514, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_34 :
    b6p1d_00bbab_odBoxOk 2
      ⟨514, 515, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_35 :
    b6p1d_00bbab_odBoxOk 2
      ⟨515, 516, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_36 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_37 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_38 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_39 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1035, 1036, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_40 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1036, 1037, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_41 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1037, 1038, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_42 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1038, 1039, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_43 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1039, 1040, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_44 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1040, 1041, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_45 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1041, 1042, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_46 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1042, 1043, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_47 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1043, 1044, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_48 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1044, 1045, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_49 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1045, 1046, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_50 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1046, 1047, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_51 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1047, 1048, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_52 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1048, 1049, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_53 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1049, 1050, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_54 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1050, 1051, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_55 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1051, 1053, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_56 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1053, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_57 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_58 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1057, 1059, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_59 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1059, 1061, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_60 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_61 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_62 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_63 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1067, 1069, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_64 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1069, 1071, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_65 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1071, 1073, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_66 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1073, 1077, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_67 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1077, 1081, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_68 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1081, 1085, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_69 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1085, 1089, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_70 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1089, 1093, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_71 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1093, 1097, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_72 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1097, 1101, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_73 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1101, 1105, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_74 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1105, 1109, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_75 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1109, 1113, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_76 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1113, 1117, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_77 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1117, 1121, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_78 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1121, 1125, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_79 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1125, 1129, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_80 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1129, 1133, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_81 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1133, 1137, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_82 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1137, 1141, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_83 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1141, 1145, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_84 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1145, 1149, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_85 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1149, 1153, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_86 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1153, 1157, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_87 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1157, 1161, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_88 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1161, 1165, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_89 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1165, 1169, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_90 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1169, 1173, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_91 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1173, 1177, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_92 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1177, 1181, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_93 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1181, 1185, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_94 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1185, 1189, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_95 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1189, 1193, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_96 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1193, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_97 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1197, 1201, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_98 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1201, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_99 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1205, 1209, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_100 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1209, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_101 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1213, 1217, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_102 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1217, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_103 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1221, 1225, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_104 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1225, 1229, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_105 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1229, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_106 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1233, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_107 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_108 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_109 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_110 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_111 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_112 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1257, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_113 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1261, 1265, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_114 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1265, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_115 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1269, 1273, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_116 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1273, 1277, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_117 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1277, 1281, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_118 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1281, 1285, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_119 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1285, 1289, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_120 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1289, 1293, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_121 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1293, 1297, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_122 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1297, 1301, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_123 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1301, 1305, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_124 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1305, 1309, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_125 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1309, 1313, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_126 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1313, 1317, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_127 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1317, 1321, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_128 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1321, 1325, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_129 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1325, 1329, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_130 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1329, 1333, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_131 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1333, 1337, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_132 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1337, 1341, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_133 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1341, 1345, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_134 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1345, 1349, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_135 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1349, 1353, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_136 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1353, 1357, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_137 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1357, 1361, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_138 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1361, 1365, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_139 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1365, 1369, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_140 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1369, 1373, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_141 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1373, 1377, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_142 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1377, 1381, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_143 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1381, 1385, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_144 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1385, 1389, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_145 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1389, 1393, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_146 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1393, 1397, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_147 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1397, 1401, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_148 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1401, 1405, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_149 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1405, 1409, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_150 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1409, 1413, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_151 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1413, 1417, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_152 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1417, 1421, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_153 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1421, 1425, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_154 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1425, 1429, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_155 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1429, 1433, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_156 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1433, 1437, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_157 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1437, 1445, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_158 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1445, 1453, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_159 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1453, 1461, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_160 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1461, 1469, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_161 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1469, 1477, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_162 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1477, 1485, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_163 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1485, 1493, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_164 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1493, 1501, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_165 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1501, 1509, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_166 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1509, 1517, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_167 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1517, 1525, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_168 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1525, 1533, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_169 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1533, 1541, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_170 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1541, 1549, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_171 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1549, 1557, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_172 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1557, 1565, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_173 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1565, 1573, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_174 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1573, 1581, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_175 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1581, 1589, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_176 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1589, 1597, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_177 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1597, 1605, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_178 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1605, 1613, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_179 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1613, 1621, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_180 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1621, 1637, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_181 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1637, 1653, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_182 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1653, 1669, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_183 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1669, 1685, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_184 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1685, 1701, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_185 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1701, 1717, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_186 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1717, 1733, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_187 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1733, 1749, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_188 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1749, 1765, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_189 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1765, 1781, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_190 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1781, 1797, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_191 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1797, 1813, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_192 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1813, 1829, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_193 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1829, 1845, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_194 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1845, 1861, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_195 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1861, 1877, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_196 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1877, 1893, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_197 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1893, 1909, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_198 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1909, 1925, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_199 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1925, 1941, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_200 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1941, 1957, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_201 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1957, 1973, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_202 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1973, 1989, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_203 :
    b6p1d_00bbab_odBoxOk 2
      ⟨1989, 2005, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_204 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2005, 2021, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_205 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2021, 2053, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_206 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2053, 2085, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_207 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2085, 2117, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_208 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2117, 2149, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_209 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2149, 2181, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_210 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2181, 2213, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_211 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2213, 2245, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_212 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2245, 2277, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_213 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2277, 2309, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_214 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2309, 2341, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_215 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2341, 2373, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_216 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2373, 2405, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_217 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2405, 2437, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_218 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2437, 2469, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_219 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2469, 2501, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_220 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2501, 2533, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_221 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2533, 2565, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_222 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2565, 2597, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_223 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2597, 2629, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_224 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2629, 2693, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_225 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2693, 2757, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_226 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2757, 2821, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_227 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2821, 2885, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_228 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2885, 2949, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_229 :
    b6p1d_00bbab_odBoxOk 2
      ⟨2949, 3013, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_230 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3013, 3077, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_231 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3077, 3141, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_232 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3141, 3205, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_233 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3205, 3269, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_234 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3269, 3333, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_235 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3333, 3397, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_236 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3397, 3461, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_237 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3461, 3525, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_238 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3525, 3589, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_239 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3589, 3653, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_240 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3653, 3781, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_241 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3781, 3909, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_242 :
    b6p1d_00bbab_odBoxOk 2
      ⟨3909, 4037, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_243 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4037, 4165, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_244 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4165, 4293, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_245 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4293, 4421, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_246 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4421, 4549, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_247 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4549, 4677, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_248 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4677, 4805, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_249 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4805, 4933, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_250 :
    b6p1d_00bbab_odBoxOk 2
      ⟨4933, 5061, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_251 :
    b6p1d_00bbab_odBoxOk 2
      ⟨5061, 5189, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_252 :
    b6p1d_00bbab_odBoxOk 2
      ⟨5189, 5317, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_253 :
    b6p1d_00bbab_odBoxOk 2
      ⟨5317, 5445, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_254 :
    b6p1d_00bbab_odBoxOk 2
      ⟨5445, 5701, 256, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_255 :
    b6p1d_00bbab_odBoxOk 2
      ⟨5701, 5957, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_256 :
    b6p1d_00bbab_odBoxOk 2
      ⟨5957, 6213, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_257 :
    b6p1d_00bbab_odBoxOk 2
      ⟨6213, 6469, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_258 :
    b6p1d_00bbab_odBoxOk 2
      ⟨6469, 6725, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_259 :
    b6p1d_00bbab_odBoxOk 2
      ⟨6725, 6981, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_260 :
    b6p1d_00bbab_odBoxOk 2
      ⟨6981, 7237, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_261 :
    b6p1d_00bbab_odBoxOk 2
      ⟨7237, 7493, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_262 :
    b6p1d_00bbab_odBoxOk 2
      ⟨7493, 7749, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_263 :
    b6p1d_00bbab_odBoxOk 2
      ⟨7749, 8005, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_264 :
    b6p1d_00bbab_odBoxOk 2
      ⟨8005, 8261, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_265 :
    b6p1d_00bbab_odBoxOk 2
      ⟨8261, 8517, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_266 :
    b6p1d_00bbab_odBoxOk 2
      ⟨8517, 8773, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_267 :
    b6p1d_00bbab_odBoxOk 2
      ⟨8773, 9029, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_268 :
    b6p1d_00bbab_odBoxOk 2
      ⟨9029, 9541, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_269 :
    b6p1d_00bbab_odBoxOk 2
      ⟨9541, 10053, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_270 :
    b6p1d_00bbab_odBoxOk 2
      ⟨10053, 10565, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_271 :
    b6p1d_00bbab_odBoxOk 2
      ⟨10565, 11077, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_272 :
    b6p1d_00bbab_odBoxOk 2
      ⟨11077, 11589, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_273 :
    b6p1d_00bbab_odBoxOk 2
      ⟨23178, 23877, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_274 :
    b6p1d_00bbab_odBoxOk 2
      ⟨23877, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      1061 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      3 1 (b6p1d_00bbab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_59 <|
  hr
private theorem b6p1d_00bbab_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      1289 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      1061 256 (b6p1d_00bbab_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_119 <|
  hr
private theorem b6p1d_00bbab_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      1621 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      1289 256 (b6p1d_00bbab_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_179 <|
  hr
private theorem b6p1d_00bbab_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      3653 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      1621 256 (b6p1d_00bbab_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_239 <|
  hr
private theorem b6p1d_00bbab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      3653 256 b6p1d_00bbab_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbab_od2_274 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 2
      48 1
      3 1 b6p1d_00bbab_od2_boxes = true :=
  b6p1d_00bbab_od2_ok_s0 <|
  b6p1d_00bbab_od2_ok_s1 <|
  b6p1d_00bbab_od2_ok_s2 <|
  b6p1d_00bbab_od2_ok_s3 <|
  b6p1d_00bbab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
