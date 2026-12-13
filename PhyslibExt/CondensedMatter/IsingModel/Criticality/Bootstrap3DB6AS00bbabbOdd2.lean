/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCore

/-!
# Mixed Odd Chunk 2 for `[0.518312,0.5184]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6as_00bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbabb_od2_0 :
    b6as_00bbabb_odBoxOk 2
      ⟨24, 25, 8, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_1 :
    b6as_00bbabb_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_2 :
    b6as_00bbabb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_3 :
    b6as_00bbabb_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_4 :
    b6as_00bbabb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_5 :
    b6as_00bbabb_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_6 :
    b6as_00bbabb_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_7 :
    b6as_00bbabb_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_8 :
    b6as_00bbabb_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_9 :
    b6as_00bbabb_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_10 :
    b6as_00bbabb_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_11 :
    b6as_00bbabb_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_12 :
    b6as_00bbabb_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_13 :
    b6as_00bbabb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_14 :
    b6as_00bbabb_odBoxOk 2
      ⟨120, 121, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_15 :
    b6as_00bbabb_odBoxOk 2
      ⟨121, 122, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_16 :
    b6as_00bbabb_odBoxOk 2
      ⟨244, 245, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_17 :
    b6as_00bbabb_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_18 :
    b6as_00bbabb_odBoxOk 2
      ⟨246, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_19 :
    b6as_00bbabb_odBoxOk 2
      ⟨247, 248, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_20 :
    b6as_00bbabb_odBoxOk 2
      ⟨248, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_21 :
    b6as_00bbabb_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_22 :
    b6as_00bbabb_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_23 :
    b6as_00bbabb_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_24 :
    b6as_00bbabb_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_25 :
    b6as_00bbabb_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_26 :
    b6as_00bbabb_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_27 :
    b6as_00bbabb_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_28 :
    b6as_00bbabb_odBoxOk 2
      ⟨512, 513, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_29 :
    b6as_00bbabb_odBoxOk 2
      ⟨513, 514, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_30 :
    b6as_00bbabb_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_31 :
    b6as_00bbabb_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_32 :
    b6as_00bbabb_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_33 :
    b6as_00bbabb_odBoxOk 2
      ⟨517, 518, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_34 :
    b6as_00bbabb_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_35 :
    b6as_00bbabb_odBoxOk 2
      ⟨519, 520, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_36 :
    b6as_00bbabb_odBoxOk 2
      ⟨1040, 1041, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_37 :
    b6as_00bbabb_odBoxOk 2
      ⟨1041, 1042, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_38 :
    b6as_00bbabb_odBoxOk 2
      ⟨1042, 1043, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_39 :
    b6as_00bbabb_odBoxOk 2
      ⟨1043, 1044, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_40 :
    b6as_00bbabb_odBoxOk 2
      ⟨1044, 1045, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_41 :
    b6as_00bbabb_odBoxOk 2
      ⟨1045, 1046, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_42 :
    b6as_00bbabb_odBoxOk 2
      ⟨1046, 1047, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_43 :
    b6as_00bbabb_odBoxOk 2
      ⟨1047, 1048, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_44 :
    b6as_00bbabb_odBoxOk 2
      ⟨1048, 1049, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_45 :
    b6as_00bbabb_odBoxOk 2
      ⟨1049, 1050, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_46 :
    b6as_00bbabb_odBoxOk 2
      ⟨1050, 1051, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_47 :
    b6as_00bbabb_odBoxOk 2
      ⟨1051, 1052, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_48 :
    b6as_00bbabb_odBoxOk 2
      ⟨1052, 1053, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_49 :
    b6as_00bbabb_odBoxOk 2
      ⟨1053, 1055, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_50 :
    b6as_00bbabb_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_51 :
    b6as_00bbabb_odBoxOk 2
      ⟨1057, 1059, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_52 :
    b6as_00bbabb_odBoxOk 2
      ⟨1059, 1061, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_53 :
    b6as_00bbabb_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_54 :
    b6as_00bbabb_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_55 :
    b6as_00bbabb_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_56 :
    b6as_00bbabb_odBoxOk 2
      ⟨1067, 1069, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_57 :
    b6as_00bbabb_odBoxOk 2
      ⟨1069, 1071, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_58 :
    b6as_00bbabb_odBoxOk 2
      ⟨1071, 1073, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_59 :
    b6as_00bbabb_odBoxOk 2
      ⟨1073, 1077, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_60 :
    b6as_00bbabb_odBoxOk 2
      ⟨1077, 1081, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_61 :
    b6as_00bbabb_odBoxOk 2
      ⟨1081, 1085, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_62 :
    b6as_00bbabb_odBoxOk 2
      ⟨1085, 1089, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_63 :
    b6as_00bbabb_odBoxOk 2
      ⟨1089, 1093, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_64 :
    b6as_00bbabb_odBoxOk 2
      ⟨1093, 1097, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_65 :
    b6as_00bbabb_odBoxOk 2
      ⟨1097, 1101, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_66 :
    b6as_00bbabb_odBoxOk 2
      ⟨1101, 1105, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_67 :
    b6as_00bbabb_odBoxOk 2
      ⟨1105, 1109, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_68 :
    b6as_00bbabb_odBoxOk 2
      ⟨1109, 1113, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_69 :
    b6as_00bbabb_odBoxOk 2
      ⟨1113, 1117, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_70 :
    b6as_00bbabb_odBoxOk 2
      ⟨1117, 1121, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_71 :
    b6as_00bbabb_odBoxOk 2
      ⟨1121, 1125, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_72 :
    b6as_00bbabb_odBoxOk 2
      ⟨1125, 1129, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_73 :
    b6as_00bbabb_odBoxOk 2
      ⟨1129, 1133, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_74 :
    b6as_00bbabb_odBoxOk 2
      ⟨1133, 1137, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_75 :
    b6as_00bbabb_odBoxOk 2
      ⟨1137, 1141, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_76 :
    b6as_00bbabb_odBoxOk 2
      ⟨1141, 1145, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_77 :
    b6as_00bbabb_odBoxOk 2
      ⟨1145, 1149, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_78 :
    b6as_00bbabb_odBoxOk 2
      ⟨1149, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_79 :
    b6as_00bbabb_odBoxOk 2
      ⟨1157, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_80 :
    b6as_00bbabb_odBoxOk 2
      ⟨1165, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_81 :
    b6as_00bbabb_odBoxOk 2
      ⟨1173, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_82 :
    b6as_00bbabb_odBoxOk 2
      ⟨1181, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_83 :
    b6as_00bbabb_odBoxOk 2
      ⟨1189, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_84 :
    b6as_00bbabb_odBoxOk 2
      ⟨1197, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_85 :
    b6as_00bbabb_odBoxOk 2
      ⟨1205, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_86 :
    b6as_00bbabb_odBoxOk 2
      ⟨1213, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_87 :
    b6as_00bbabb_odBoxOk 2
      ⟨1221, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_88 :
    b6as_00bbabb_odBoxOk 2
      ⟨1229, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_89 :
    b6as_00bbabb_odBoxOk 2
      ⟨1237, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_90 :
    b6as_00bbabb_odBoxOk 2
      ⟨1245, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_91 :
    b6as_00bbabb_odBoxOk 2
      ⟨1253, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_92 :
    b6as_00bbabb_odBoxOk 2
      ⟨1261, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_93 :
    b6as_00bbabb_odBoxOk 2
      ⟨1269, 1277, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_94 :
    b6as_00bbabb_odBoxOk 2
      ⟨1277, 1285, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_95 :
    b6as_00bbabb_odBoxOk 2
      ⟨1285, 1293, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_96 :
    b6as_00bbabb_odBoxOk 2
      ⟨1293, 1301, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_97 :
    b6as_00bbabb_odBoxOk 2
      ⟨1301, 1305, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_98 :
    b6as_00bbabb_odBoxOk 2
      ⟨1305, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_99 :
    b6as_00bbabb_odBoxOk 2
      ⟨1309, 1313, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_100 :
    b6as_00bbabb_odBoxOk 2
      ⟨1313, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_101 :
    b6as_00bbabb_odBoxOk 2
      ⟨1317, 1321, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_102 :
    b6as_00bbabb_odBoxOk 2
      ⟨1321, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_103 :
    b6as_00bbabb_odBoxOk 2
      ⟨1325, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_104 :
    b6as_00bbabb_odBoxOk 2
      ⟨1329, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_105 :
    b6as_00bbabb_odBoxOk 2
      ⟨1333, 1337, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_106 :
    b6as_00bbabb_odBoxOk 2
      ⟨1337, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_107 :
    b6as_00bbabb_odBoxOk 2
      ⟨1341, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_108 :
    b6as_00bbabb_odBoxOk 2
      ⟨1345, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_109 :
    b6as_00bbabb_odBoxOk 2
      ⟨1349, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_110 :
    b6as_00bbabb_odBoxOk 2
      ⟨1353, 1357, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_111 :
    b6as_00bbabb_odBoxOk 2
      ⟨1357, 1361, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_112 :
    b6as_00bbabb_odBoxOk 2
      ⟨1361, 1365, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_113 :
    b6as_00bbabb_odBoxOk 2
      ⟨1365, 1369, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_114 :
    b6as_00bbabb_odBoxOk 2
      ⟨1369, 1373, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_115 :
    b6as_00bbabb_odBoxOk 2
      ⟨1373, 1377, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_116 :
    b6as_00bbabb_odBoxOk 2
      ⟨1377, 1381, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_117 :
    b6as_00bbabb_odBoxOk 2
      ⟨1381, 1385, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_118 :
    b6as_00bbabb_odBoxOk 2
      ⟨1385, 1389, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_119 :
    b6as_00bbabb_odBoxOk 2
      ⟨1389, 1393, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_120 :
    b6as_00bbabb_odBoxOk 2
      ⟨1393, 1397, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_121 :
    b6as_00bbabb_odBoxOk 2
      ⟨1397, 1401, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_122 :
    b6as_00bbabb_odBoxOk 2
      ⟨1401, 1405, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_123 :
    b6as_00bbabb_odBoxOk 2
      ⟨1405, 1409, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_124 :
    b6as_00bbabb_odBoxOk 2
      ⟨1409, 1413, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_125 :
    b6as_00bbabb_odBoxOk 2
      ⟨1413, 1417, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_126 :
    b6as_00bbabb_odBoxOk 2
      ⟨1417, 1421, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_127 :
    b6as_00bbabb_odBoxOk 2
      ⟨1421, 1425, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_128 :
    b6as_00bbabb_odBoxOk 2
      ⟨1425, 1429, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_129 :
    b6as_00bbabb_odBoxOk 2
      ⟨1429, 1433, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_130 :
    b6as_00bbabb_odBoxOk 2
      ⟨1433, 1437, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_131 :
    b6as_00bbabb_odBoxOk 2
      ⟨1437, 1441, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_132 :
    b6as_00bbabb_odBoxOk 2
      ⟨1441, 1445, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_133 :
    b6as_00bbabb_odBoxOk 2
      ⟨1445, 1449, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_134 :
    b6as_00bbabb_odBoxOk 2
      ⟨1449, 1453, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_135 :
    b6as_00bbabb_odBoxOk 2
      ⟨1453, 1457, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_136 :
    b6as_00bbabb_odBoxOk 2
      ⟨1457, 1461, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_137 :
    b6as_00bbabb_odBoxOk 2
      ⟨1461, 1465, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_138 :
    b6as_00bbabb_odBoxOk 2
      ⟨1465, 1469, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_139 :
    b6as_00bbabb_odBoxOk 2
      ⟨1469, 1473, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_140 :
    b6as_00bbabb_odBoxOk 2
      ⟨1473, 1477, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_141 :
    b6as_00bbabb_odBoxOk 2
      ⟨1477, 1481, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_142 :
    b6as_00bbabb_odBoxOk 2
      ⟨1481, 1485, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_143 :
    b6as_00bbabb_odBoxOk 2
      ⟨1485, 1489, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_144 :
    b6as_00bbabb_odBoxOk 2
      ⟨1489, 1493, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_145 :
    b6as_00bbabb_odBoxOk 2
      ⟨1493, 1497, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_146 :
    b6as_00bbabb_odBoxOk 2
      ⟨1497, 1501, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_147 :
    b6as_00bbabb_odBoxOk 2
      ⟨1501, 1505, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_148 :
    b6as_00bbabb_odBoxOk 2
      ⟨1505, 1509, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_149 :
    b6as_00bbabb_odBoxOk 2
      ⟨1509, 1513, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_150 :
    b6as_00bbabb_odBoxOk 2
      ⟨1513, 1517, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_151 :
    b6as_00bbabb_odBoxOk 2
      ⟨1517, 1521, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_152 :
    b6as_00bbabb_odBoxOk 2
      ⟨1521, 1525, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_153 :
    b6as_00bbabb_odBoxOk 2
      ⟨1525, 1529, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_154 :
    b6as_00bbabb_odBoxOk 2
      ⟨1529, 1537, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_155 :
    b6as_00bbabb_odBoxOk 2
      ⟨1537, 1545, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_156 :
    b6as_00bbabb_odBoxOk 2
      ⟨1545, 1553, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_157 :
    b6as_00bbabb_odBoxOk 2
      ⟨1553, 1561, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_158 :
    b6as_00bbabb_odBoxOk 2
      ⟨1561, 1569, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_159 :
    b6as_00bbabb_odBoxOk 2
      ⟨1569, 1577, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_160 :
    b6as_00bbabb_odBoxOk 2
      ⟨1577, 1585, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_161 :
    b6as_00bbabb_odBoxOk 2
      ⟨1585, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_162 :
    b6as_00bbabb_odBoxOk 2
      ⟨1593, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_163 :
    b6as_00bbabb_odBoxOk 2
      ⟨1601, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_164 :
    b6as_00bbabb_odBoxOk 2
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_165 :
    b6as_00bbabb_odBoxOk 2
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_166 :
    b6as_00bbabb_odBoxOk 2
      ⟨1625, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_167 :
    b6as_00bbabb_odBoxOk 2
      ⟨1633, 1641, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_168 :
    b6as_00bbabb_odBoxOk 2
      ⟨1641, 1649, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_169 :
    b6as_00bbabb_odBoxOk 2
      ⟨1649, 1657, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_170 :
    b6as_00bbabb_odBoxOk 2
      ⟨1657, 1665, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_171 :
    b6as_00bbabb_odBoxOk 2
      ⟨1665, 1673, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_172 :
    b6as_00bbabb_odBoxOk 2
      ⟨1673, 1681, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_173 :
    b6as_00bbabb_odBoxOk 2
      ⟨1681, 1689, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_174 :
    b6as_00bbabb_odBoxOk 2
      ⟨1689, 1697, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_175 :
    b6as_00bbabb_odBoxOk 2
      ⟨1697, 1705, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_176 :
    b6as_00bbabb_odBoxOk 2
      ⟨1705, 1721, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_177 :
    b6as_00bbabb_odBoxOk 2
      ⟨1721, 1737, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_178 :
    b6as_00bbabb_odBoxOk 2
      ⟨1737, 1753, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_179 :
    b6as_00bbabb_odBoxOk 2
      ⟨1753, 1769, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_180 :
    b6as_00bbabb_odBoxOk 2
      ⟨1769, 1785, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_181 :
    b6as_00bbabb_odBoxOk 2
      ⟨1785, 1801, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_182 :
    b6as_00bbabb_odBoxOk 2
      ⟨1801, 1817, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_183 :
    b6as_00bbabb_odBoxOk 2
      ⟨1817, 1833, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_184 :
    b6as_00bbabb_odBoxOk 2
      ⟨1833, 1849, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_185 :
    b6as_00bbabb_odBoxOk 2
      ⟨1849, 1865, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_186 :
    b6as_00bbabb_odBoxOk 2
      ⟨1865, 1881, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_187 :
    b6as_00bbabb_odBoxOk 2
      ⟨1881, 1897, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_188 :
    b6as_00bbabb_odBoxOk 2
      ⟨1897, 1913, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_189 :
    b6as_00bbabb_odBoxOk 2
      ⟨1913, 1929, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_190 :
    b6as_00bbabb_odBoxOk 2
      ⟨1929, 1945, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_191 :
    b6as_00bbabb_odBoxOk 2
      ⟨1945, 1961, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_192 :
    b6as_00bbabb_odBoxOk 2
      ⟨1961, 1977, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_193 :
    b6as_00bbabb_odBoxOk 2
      ⟨1977, 1993, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_194 :
    b6as_00bbabb_odBoxOk 2
      ⟨1993, 2009, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_195 :
    b6as_00bbabb_odBoxOk 2
      ⟨2009, 2025, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_196 :
    b6as_00bbabb_odBoxOk 2
      ⟨2025, 2041, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_197 :
    b6as_00bbabb_odBoxOk 2
      ⟨2041, 2057, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_198 :
    b6as_00bbabb_odBoxOk 2
      ⟨2057, 2073, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_199 :
    b6as_00bbabb_odBoxOk 2
      ⟨2073, 2089, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_200 :
    b6as_00bbabb_odBoxOk 2
      ⟨2089, 2121, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_201 :
    b6as_00bbabb_odBoxOk 2
      ⟨2121, 2153, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_202 :
    b6as_00bbabb_odBoxOk 2
      ⟨2153, 2185, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_203 :
    b6as_00bbabb_odBoxOk 2
      ⟨2185, 2217, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_204 :
    b6as_00bbabb_odBoxOk 2
      ⟨2217, 2249, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_205 :
    b6as_00bbabb_odBoxOk 2
      ⟨2249, 2281, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_206 :
    b6as_00bbabb_odBoxOk 2
      ⟨2281, 2313, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_207 :
    b6as_00bbabb_odBoxOk 2
      ⟨2313, 2345, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_208 :
    b6as_00bbabb_odBoxOk 2
      ⟨2345, 2377, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_209 :
    b6as_00bbabb_odBoxOk 2
      ⟨2377, 2409, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_210 :
    b6as_00bbabb_odBoxOk 2
      ⟨2409, 2441, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_211 :
    b6as_00bbabb_odBoxOk 2
      ⟨2441, 2473, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_212 :
    b6as_00bbabb_odBoxOk 2
      ⟨2473, 2505, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_213 :
    b6as_00bbabb_odBoxOk 2
      ⟨2505, 2537, 256, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_214 :
    b6as_00bbabb_odBoxOk 2
      ⟨2537, 2569, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_215 :
    b6as_00bbabb_odBoxOk 2
      ⟨2569, 2601, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_216 :
    b6as_00bbabb_odBoxOk 2
      ⟨2601, 2633, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_217 :
    b6as_00bbabb_odBoxOk 2
      ⟨2633, 2665, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_218 :
    b6as_00bbabb_odBoxOk 2
      ⟨2665, 2697, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_219 :
    b6as_00bbabb_odBoxOk 2
      ⟨2697, 2729, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_220 :
    b6as_00bbabb_odBoxOk 2
      ⟨2729, 2793, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_221 :
    b6as_00bbabb_odBoxOk 2
      ⟨2793, 2857, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_222 :
    b6as_00bbabb_odBoxOk 2
      ⟨2857, 2921, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_223 :
    b6as_00bbabb_odBoxOk 2
      ⟨2921, 2985, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_224 :
    b6as_00bbabb_odBoxOk 2
      ⟨2985, 3049, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_225 :
    b6as_00bbabb_odBoxOk 2
      ⟨3049, 3113, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_226 :
    b6as_00bbabb_odBoxOk 2
      ⟨3113, 3177, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_227 :
    b6as_00bbabb_odBoxOk 2
      ⟨3177, 3241, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_228 :
    b6as_00bbabb_odBoxOk 2
      ⟨3241, 3305, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_229 :
    b6as_00bbabb_odBoxOk 2
      ⟨3305, 3369, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_230 :
    b6as_00bbabb_odBoxOk 2
      ⟨3369, 3433, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_231 :
    b6as_00bbabb_odBoxOk 2
      ⟨3433, 3497, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_232 :
    b6as_00bbabb_odBoxOk 2
      ⟨3497, 3561, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_233 :
    b6as_00bbabb_odBoxOk 2
      ⟨3561, 3625, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_234 :
    b6as_00bbabb_odBoxOk 2
      ⟨3625, 3689, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_235 :
    b6as_00bbabb_odBoxOk 2
      ⟨3689, 3753, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_236 :
    b6as_00bbabb_odBoxOk 2
      ⟨3753, 3881, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_237 :
    b6as_00bbabb_odBoxOk 2
      ⟨3881, 4009, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_238 :
    b6as_00bbabb_odBoxOk 2
      ⟨4009, 4137, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_239 :
    b6as_00bbabb_odBoxOk 2
      ⟨4137, 4265, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_240 :
    b6as_00bbabb_odBoxOk 2
      ⟨4265, 4393, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_241 :
    b6as_00bbabb_odBoxOk 2
      ⟨4393, 4521, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_242 :
    b6as_00bbabb_odBoxOk 2
      ⟨4521, 4649, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_243 :
    b6as_00bbabb_odBoxOk 2
      ⟨4649, 4777, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_244 :
    b6as_00bbabb_odBoxOk 2
      ⟨4777, 4905, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_245 :
    b6as_00bbabb_odBoxOk 2
      ⟨4905, 5033, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_246 :
    b6as_00bbabb_odBoxOk 2
      ⟨5033, 5161, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_247 :
    b6as_00bbabb_odBoxOk 2
      ⟨5161, 5289, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_248 :
    b6as_00bbabb_odBoxOk 2
      ⟨5289, 5417, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_249 :
    b6as_00bbabb_odBoxOk 2
      ⟨5417, 5545, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_250 :
    b6as_00bbabb_odBoxOk 2
      ⟨5545, 5673, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_251 :
    b6as_00bbabb_odBoxOk 2
      ⟨5673, 5929, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_252 :
    b6as_00bbabb_odBoxOk 2
      ⟨5929, 6185, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_253 :
    b6as_00bbabb_odBoxOk 2
      ⟨6185, 6441, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_254 :
    b6as_00bbabb_odBoxOk 2
      ⟨6441, 6697, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_255 :
    b6as_00bbabb_odBoxOk 2
      ⟨6697, 6953, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_256 :
    b6as_00bbabb_odBoxOk 2
      ⟨6953, 7209, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_257 :
    b6as_00bbabb_odBoxOk 2
      ⟨7209, 7465, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_258 :
    b6as_00bbabb_odBoxOk 2
      ⟨7465, 7721, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_259 :
    b6as_00bbabb_odBoxOk 2
      ⟨7721, 7977, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_260 :
    b6as_00bbabb_odBoxOk 2
      ⟨7977, 8233, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_261 :
    b6as_00bbabb_odBoxOk 2
      ⟨8233, 8489, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_262 :
    b6as_00bbabb_odBoxOk 2
      ⟨8489, 8745, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_263 :
    b6as_00bbabb_odBoxOk 2
      ⟨8745, 9001, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_264 :
    b6as_00bbabb_odBoxOk 2
      ⟨9001, 9257, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_265 :
    b6as_00bbabb_odBoxOk 2
      ⟨9257, 9769, 256, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_266 :
    b6as_00bbabb_odBoxOk 2
      ⟨9769, 10281, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_267 :
    b6as_00bbabb_odBoxOk 2
      ⟨10281, 10793, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_268 :
    b6as_00bbabb_odBoxOk 2
      ⟨10793, 11305, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_269 :
    b6as_00bbabb_odBoxOk 2
      ⟨22610, 23593, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_270 :
    b6as_00bbabb_odBoxOk 2
      ⟨23593, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      1077 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      3 1 (b6as_00bbabb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_59 <|
  hr
private theorem b6as_00bbabb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      1393 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      1077 256 (b6as_00bbabb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_119 <|
  hr
private theorem b6as_00bbabb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      1769 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      1393 256 (b6as_00bbabb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_179 <|
  hr
private theorem b6as_00bbabb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      4265 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      1769 256 (b6as_00bbabb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_239 <|
  hr
private theorem b6as_00bbabb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      4265 256 b6as_00bbabb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od2_270 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00bbabb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 2
      48 1
      3 1 b6as_00bbabb_od2_boxes = true :=
  b6as_00bbabb_od2_ok_s0 <|
  b6as_00bbabb_od2_ok_s1 <|
  b6as_00bbabb_od2_ok_s2 <|
  b6as_00bbabb_od2_ok_s3 <|
  b6as_00bbabb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
