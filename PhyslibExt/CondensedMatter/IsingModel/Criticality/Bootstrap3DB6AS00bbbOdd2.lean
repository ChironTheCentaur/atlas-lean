/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.518225,0.5184]x[1.39225,1.3925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6as_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbb_od2_0 :
    b6as_00bbb_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_1 :
    b6as_00bbb_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_2 :
    b6as_00bbb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_3 :
    b6as_00bbb_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_4 :
    b6as_00bbb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_5 :
    b6as_00bbb_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_6 :
    b6as_00bbb_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_7 :
    b6as_00bbb_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_8 :
    b6as_00bbb_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_9 :
    b6as_00bbb_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_10 :
    b6as_00bbb_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_11 :
    b6as_00bbb_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_12 :
    b6as_00bbb_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_13 :
    b6as_00bbb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_14 :
    b6as_00bbb_odBoxOk 2
      ⟨120, 121, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_15 :
    b6as_00bbb_odBoxOk 2
      ⟨121, 122, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_16 :
    b6as_00bbb_odBoxOk 2
      ⟨244, 245, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_17 :
    b6as_00bbb_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_18 :
    b6as_00bbb_odBoxOk 2
      ⟨246, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_19 :
    b6as_00bbb_odBoxOk 2
      ⟨247, 248, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_20 :
    b6as_00bbb_odBoxOk 2
      ⟨248, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_21 :
    b6as_00bbb_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_22 :
    b6as_00bbb_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_23 :
    b6as_00bbb_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_24 :
    b6as_00bbb_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_25 :
    b6as_00bbb_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_26 :
    b6as_00bbb_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_27 :
    b6as_00bbb_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_28 :
    b6as_00bbb_odBoxOk 2
      ⟨512, 513, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_29 :
    b6as_00bbb_odBoxOk 2
      ⟨513, 514, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_30 :
    b6as_00bbb_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_31 :
    b6as_00bbb_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_32 :
    b6as_00bbb_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_33 :
    b6as_00bbb_odBoxOk 2
      ⟨517, 518, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_34 :
    b6as_00bbb_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_35 :
    b6as_00bbb_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_36 :
    b6as_00bbb_odBoxOk 2
      ⟨520, 521, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_37 :
    b6as_00bbb_odBoxOk 2
      ⟨521, 522, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_38 :
    b6as_00bbb_odBoxOk 2
      ⟨1044, 1045, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_39 :
    b6as_00bbb_odBoxOk 2
      ⟨1045, 1046, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_40 :
    b6as_00bbb_odBoxOk 2
      ⟨1046, 1047, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_41 :
    b6as_00bbb_odBoxOk 2
      ⟨1047, 1048, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_42 :
    b6as_00bbb_odBoxOk 2
      ⟨1048, 1049, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_43 :
    b6as_00bbb_odBoxOk 2
      ⟨1049, 1051, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_44 :
    b6as_00bbb_odBoxOk 2
      ⟨1051, 1053, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_45 :
    b6as_00bbb_odBoxOk 2
      ⟨1053, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_46 :
    b6as_00bbb_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_47 :
    b6as_00bbb_odBoxOk 2
      ⟨1057, 1059, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_48 :
    b6as_00bbb_odBoxOk 2
      ⟨1059, 1061, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_49 :
    b6as_00bbb_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_50 :
    b6as_00bbb_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_51 :
    b6as_00bbb_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_52 :
    b6as_00bbb_odBoxOk 2
      ⟨1067, 1069, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_53 :
    b6as_00bbb_odBoxOk 2
      ⟨1069, 1071, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_54 :
    b6as_00bbb_odBoxOk 2
      ⟨1071, 1073, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_55 :
    b6as_00bbb_odBoxOk 2
      ⟨1073, 1077, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_56 :
    b6as_00bbb_odBoxOk 2
      ⟨1077, 1081, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_57 :
    b6as_00bbb_odBoxOk 2
      ⟨1081, 1085, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_58 :
    b6as_00bbb_odBoxOk 2
      ⟨1085, 1089, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_59 :
    b6as_00bbb_odBoxOk 2
      ⟨1089, 1093, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_60 :
    b6as_00bbb_odBoxOk 2
      ⟨1093, 1097, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_61 :
    b6as_00bbb_odBoxOk 2
      ⟨1097, 1101, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_62 :
    b6as_00bbb_odBoxOk 2
      ⟨1101, 1105, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_63 :
    b6as_00bbb_odBoxOk 2
      ⟨1105, 1109, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_64 :
    b6as_00bbb_odBoxOk 2
      ⟨1109, 1113, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_65 :
    b6as_00bbb_odBoxOk 2
      ⟨1113, 1117, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_66 :
    b6as_00bbb_odBoxOk 2
      ⟨1117, 1121, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_67 :
    b6as_00bbb_odBoxOk 2
      ⟨1121, 1125, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_68 :
    b6as_00bbb_odBoxOk 2
      ⟨1125, 1129, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_69 :
    b6as_00bbb_odBoxOk 2
      ⟨1129, 1133, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_70 :
    b6as_00bbb_odBoxOk 2
      ⟨1133, 1137, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_71 :
    b6as_00bbb_odBoxOk 2
      ⟨1137, 1141, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_72 :
    b6as_00bbb_odBoxOk 2
      ⟨1141, 1145, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_73 :
    b6as_00bbb_odBoxOk 2
      ⟨1145, 1149, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_74 :
    b6as_00bbb_odBoxOk 2
      ⟨1149, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_75 :
    b6as_00bbb_odBoxOk 2
      ⟨1157, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_76 :
    b6as_00bbb_odBoxOk 2
      ⟨1165, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_77 :
    b6as_00bbb_odBoxOk 2
      ⟨1173, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_78 :
    b6as_00bbb_odBoxOk 2
      ⟨1181, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_79 :
    b6as_00bbb_odBoxOk 2
      ⟨1189, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_80 :
    b6as_00bbb_odBoxOk 2
      ⟨1197, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_81 :
    b6as_00bbb_odBoxOk 2
      ⟨1205, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_82 :
    b6as_00bbb_odBoxOk 2
      ⟨1213, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_83 :
    b6as_00bbb_odBoxOk 2
      ⟨1221, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_84 :
    b6as_00bbb_odBoxOk 2
      ⟨1229, 1237, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_85 :
    b6as_00bbb_odBoxOk 2
      ⟨1237, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_86 :
    b6as_00bbb_odBoxOk 2
      ⟨1245, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_87 :
    b6as_00bbb_odBoxOk 2
      ⟨1253, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_88 :
    b6as_00bbb_odBoxOk 2
      ⟨1261, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_89 :
    b6as_00bbb_odBoxOk 2
      ⟨1269, 1277, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_90 :
    b6as_00bbb_odBoxOk 2
      ⟨1277, 1285, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_91 :
    b6as_00bbb_odBoxOk 2
      ⟨1285, 1293, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_92 :
    b6as_00bbb_odBoxOk 2
      ⟨1293, 1301, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_93 :
    b6as_00bbb_odBoxOk 2
      ⟨1301, 1305, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_94 :
    b6as_00bbb_odBoxOk 2
      ⟨1305, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_95 :
    b6as_00bbb_odBoxOk 2
      ⟨1309, 1313, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_96 :
    b6as_00bbb_odBoxOk 2
      ⟨1313, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_97 :
    b6as_00bbb_odBoxOk 2
      ⟨1317, 1321, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_98 :
    b6as_00bbb_odBoxOk 2
      ⟨1321, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_99 :
    b6as_00bbb_odBoxOk 2
      ⟨1325, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_100 :
    b6as_00bbb_odBoxOk 2
      ⟨1329, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_101 :
    b6as_00bbb_odBoxOk 2
      ⟨1333, 1337, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_102 :
    b6as_00bbb_odBoxOk 2
      ⟨1337, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_103 :
    b6as_00bbb_odBoxOk 2
      ⟨1341, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_104 :
    b6as_00bbb_odBoxOk 2
      ⟨1345, 1349, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_105 :
    b6as_00bbb_odBoxOk 2
      ⟨1349, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_106 :
    b6as_00bbb_odBoxOk 2
      ⟨1353, 1357, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_107 :
    b6as_00bbb_odBoxOk 2
      ⟨1357, 1361, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_108 :
    b6as_00bbb_odBoxOk 2
      ⟨1361, 1365, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_109 :
    b6as_00bbb_odBoxOk 2
      ⟨1365, 1369, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_110 :
    b6as_00bbb_odBoxOk 2
      ⟨1369, 1373, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_111 :
    b6as_00bbb_odBoxOk 2
      ⟨1373, 1377, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_112 :
    b6as_00bbb_odBoxOk 2
      ⟨1377, 1381, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_113 :
    b6as_00bbb_odBoxOk 2
      ⟨1381, 1385, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_114 :
    b6as_00bbb_odBoxOk 2
      ⟨1385, 1389, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_115 :
    b6as_00bbb_odBoxOk 2
      ⟨1389, 1393, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_116 :
    b6as_00bbb_odBoxOk 2
      ⟨1393, 1397, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_117 :
    b6as_00bbb_odBoxOk 2
      ⟨1397, 1401, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_118 :
    b6as_00bbb_odBoxOk 2
      ⟨1401, 1405, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_119 :
    b6as_00bbb_odBoxOk 2
      ⟨1405, 1409, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_120 :
    b6as_00bbb_odBoxOk 2
      ⟨1409, 1413, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_121 :
    b6as_00bbb_odBoxOk 2
      ⟨1413, 1417, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_122 :
    b6as_00bbb_odBoxOk 2
      ⟨1417, 1421, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_123 :
    b6as_00bbb_odBoxOk 2
      ⟨1421, 1425, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_124 :
    b6as_00bbb_odBoxOk 2
      ⟨1425, 1429, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_125 :
    b6as_00bbb_odBoxOk 2
      ⟨1429, 1433, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_126 :
    b6as_00bbb_odBoxOk 2
      ⟨1433, 1437, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_127 :
    b6as_00bbb_odBoxOk 2
      ⟨1437, 1441, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_128 :
    b6as_00bbb_odBoxOk 2
      ⟨1441, 1445, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_129 :
    b6as_00bbb_odBoxOk 2
      ⟨1445, 1449, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_130 :
    b6as_00bbb_odBoxOk 2
      ⟨1449, 1453, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_131 :
    b6as_00bbb_odBoxOk 2
      ⟨1453, 1457, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_132 :
    b6as_00bbb_odBoxOk 2
      ⟨1457, 1461, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_133 :
    b6as_00bbb_odBoxOk 2
      ⟨1461, 1465, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_134 :
    b6as_00bbb_odBoxOk 2
      ⟨1465, 1469, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_135 :
    b6as_00bbb_odBoxOk 2
      ⟨1469, 1473, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_136 :
    b6as_00bbb_odBoxOk 2
      ⟨1473, 1477, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_137 :
    b6as_00bbb_odBoxOk 2
      ⟨1477, 1481, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_138 :
    b6as_00bbb_odBoxOk 2
      ⟨1481, 1485, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_139 :
    b6as_00bbb_odBoxOk 2
      ⟨1485, 1489, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_140 :
    b6as_00bbb_odBoxOk 2
      ⟨1489, 1493, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_141 :
    b6as_00bbb_odBoxOk 2
      ⟨1493, 1497, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_142 :
    b6as_00bbb_odBoxOk 2
      ⟨1497, 1501, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_143 :
    b6as_00bbb_odBoxOk 2
      ⟨1501, 1505, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_144 :
    b6as_00bbb_odBoxOk 2
      ⟨1505, 1509, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_145 :
    b6as_00bbb_odBoxOk 2
      ⟨1509, 1513, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_146 :
    b6as_00bbb_odBoxOk 2
      ⟨1513, 1517, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_147 :
    b6as_00bbb_odBoxOk 2
      ⟨1517, 1521, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_148 :
    b6as_00bbb_odBoxOk 2
      ⟨1521, 1525, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_149 :
    b6as_00bbb_odBoxOk 2
      ⟨1525, 1529, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_150 :
    b6as_00bbb_odBoxOk 2
      ⟨1529, 1533, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_151 :
    b6as_00bbb_odBoxOk 2
      ⟨1533, 1541, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_152 :
    b6as_00bbb_odBoxOk 2
      ⟨1541, 1549, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_153 :
    b6as_00bbb_odBoxOk 2
      ⟨1549, 1557, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_154 :
    b6as_00bbb_odBoxOk 2
      ⟨1557, 1565, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_155 :
    b6as_00bbb_odBoxOk 2
      ⟨1565, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_156 :
    b6as_00bbb_odBoxOk 2
      ⟨1573, 1581, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_157 :
    b6as_00bbb_odBoxOk 2
      ⟨1581, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_158 :
    b6as_00bbb_odBoxOk 2
      ⟨1589, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_159 :
    b6as_00bbb_odBoxOk 2
      ⟨1597, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_160 :
    b6as_00bbb_odBoxOk 2
      ⟨1605, 1613, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_161 :
    b6as_00bbb_odBoxOk 2
      ⟨1613, 1621, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_162 :
    b6as_00bbb_odBoxOk 2
      ⟨1621, 1629, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_163 :
    b6as_00bbb_odBoxOk 2
      ⟨1629, 1637, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_164 :
    b6as_00bbb_odBoxOk 2
      ⟨1637, 1645, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_165 :
    b6as_00bbb_odBoxOk 2
      ⟨1645, 1653, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_166 :
    b6as_00bbb_odBoxOk 2
      ⟨1653, 1661, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_167 :
    b6as_00bbb_odBoxOk 2
      ⟨1661, 1669, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_168 :
    b6as_00bbb_odBoxOk 2
      ⟨1669, 1677, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_169 :
    b6as_00bbb_odBoxOk 2
      ⟨1677, 1685, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_170 :
    b6as_00bbb_odBoxOk 2
      ⟨1685, 1693, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_171 :
    b6as_00bbb_odBoxOk 2
      ⟨1693, 1701, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_172 :
    b6as_00bbb_odBoxOk 2
      ⟨1701, 1709, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_173 :
    b6as_00bbb_odBoxOk 2
      ⟨1709, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_174 :
    b6as_00bbb_odBoxOk 2
      ⟨1725, 1741, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_175 :
    b6as_00bbb_odBoxOk 2
      ⟨1741, 1757, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_176 :
    b6as_00bbb_odBoxOk 2
      ⟨1757, 1773, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_177 :
    b6as_00bbb_odBoxOk 2
      ⟨1773, 1789, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_178 :
    b6as_00bbb_odBoxOk 2
      ⟨1789, 1805, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_179 :
    b6as_00bbb_odBoxOk 2
      ⟨1805, 1821, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_180 :
    b6as_00bbb_odBoxOk 2
      ⟨1821, 1837, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_181 :
    b6as_00bbb_odBoxOk 2
      ⟨1837, 1853, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_182 :
    b6as_00bbb_odBoxOk 2
      ⟨1853, 1869, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_183 :
    b6as_00bbb_odBoxOk 2
      ⟨1869, 1885, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_184 :
    b6as_00bbb_odBoxOk 2
      ⟨1885, 1901, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_185 :
    b6as_00bbb_odBoxOk 2
      ⟨1901, 1917, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_186 :
    b6as_00bbb_odBoxOk 2
      ⟨1917, 1933, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_187 :
    b6as_00bbb_odBoxOk 2
      ⟨1933, 1949, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_188 :
    b6as_00bbb_odBoxOk 2
      ⟨1949, 1965, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_189 :
    b6as_00bbb_odBoxOk 2
      ⟨1965, 1981, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_190 :
    b6as_00bbb_odBoxOk 2
      ⟨1981, 1997, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_191 :
    b6as_00bbb_odBoxOk 2
      ⟨1997, 2013, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_192 :
    b6as_00bbb_odBoxOk 2
      ⟨2013, 2029, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_193 :
    b6as_00bbb_odBoxOk 2
      ⟨2029, 2045, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_194 :
    b6as_00bbb_odBoxOk 2
      ⟨2045, 2061, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_195 :
    b6as_00bbb_odBoxOk 2
      ⟨2061, 2077, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_196 :
    b6as_00bbb_odBoxOk 2
      ⟨2077, 2093, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_197 :
    b6as_00bbb_odBoxOk 2
      ⟨2093, 2125, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_198 :
    b6as_00bbb_odBoxOk 2
      ⟨2125, 2157, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_199 :
    b6as_00bbb_odBoxOk 2
      ⟨2157, 2189, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_200 :
    b6as_00bbb_odBoxOk 2
      ⟨2189, 2221, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_201 :
    b6as_00bbb_odBoxOk 2
      ⟨2221, 2253, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_202 :
    b6as_00bbb_odBoxOk 2
      ⟨2253, 2285, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_203 :
    b6as_00bbb_odBoxOk 2
      ⟨2285, 2317, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_204 :
    b6as_00bbb_odBoxOk 2
      ⟨2317, 2349, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_205 :
    b6as_00bbb_odBoxOk 2
      ⟨2349, 2381, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_206 :
    b6as_00bbb_odBoxOk 2
      ⟨2381, 2413, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_207 :
    b6as_00bbb_odBoxOk 2
      ⟨2413, 2445, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_208 :
    b6as_00bbb_odBoxOk 2
      ⟨2445, 2477, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_209 :
    b6as_00bbb_odBoxOk 2
      ⟨2477, 2509, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_210 :
    b6as_00bbb_odBoxOk 2
      ⟨2509, 2541, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_211 :
    b6as_00bbb_odBoxOk 2
      ⟨2541, 2573, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_212 :
    b6as_00bbb_odBoxOk 2
      ⟨2573, 2605, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_213 :
    b6as_00bbb_odBoxOk 2
      ⟨2605, 2637, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_214 :
    b6as_00bbb_odBoxOk 2
      ⟨2637, 2669, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_215 :
    b6as_00bbb_odBoxOk 2
      ⟨2669, 2701, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_216 :
    b6as_00bbb_odBoxOk 2
      ⟨2701, 2733, 256, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_217 :
    b6as_00bbb_odBoxOk 2
      ⟨2733, 2797, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_218 :
    b6as_00bbb_odBoxOk 2
      ⟨2797, 2861, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_219 :
    b6as_00bbb_odBoxOk 2
      ⟨2861, 2925, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_220 :
    b6as_00bbb_odBoxOk 2
      ⟨2925, 2989, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_221 :
    b6as_00bbb_odBoxOk 2
      ⟨2989, 3053, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_222 :
    b6as_00bbb_odBoxOk 2
      ⟨3053, 3117, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_223 :
    b6as_00bbb_odBoxOk 2
      ⟨3117, 3181, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_224 :
    b6as_00bbb_odBoxOk 2
      ⟨3181, 3245, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_225 :
    b6as_00bbb_odBoxOk 2
      ⟨3245, 3309, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_226 :
    b6as_00bbb_odBoxOk 2
      ⟨3309, 3373, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_227 :
    b6as_00bbb_odBoxOk 2
      ⟨3373, 3437, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_228 :
    b6as_00bbb_odBoxOk 2
      ⟨3437, 3501, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_229 :
    b6as_00bbb_odBoxOk 2
      ⟨3501, 3565, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_230 :
    b6as_00bbb_odBoxOk 2
      ⟨3565, 3629, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_231 :
    b6as_00bbb_odBoxOk 2
      ⟨3629, 3693, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_232 :
    b6as_00bbb_odBoxOk 2
      ⟨3693, 3757, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_233 :
    b6as_00bbb_odBoxOk 2
      ⟨3757, 3885, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_234 :
    b6as_00bbb_odBoxOk 2
      ⟨3885, 4013, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_235 :
    b6as_00bbb_odBoxOk 2
      ⟨4013, 4141, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_236 :
    b6as_00bbb_odBoxOk 2
      ⟨4141, 4269, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_237 :
    b6as_00bbb_odBoxOk 2
      ⟨4269, 4397, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_238 :
    b6as_00bbb_odBoxOk 2
      ⟨4397, 4525, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_239 :
    b6as_00bbb_odBoxOk 2
      ⟨4525, 4653, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_240 :
    b6as_00bbb_odBoxOk 2
      ⟨4653, 4781, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_241 :
    b6as_00bbb_odBoxOk 2
      ⟨4781, 4909, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_242 :
    b6as_00bbb_odBoxOk 2
      ⟨4909, 5037, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_243 :
    b6as_00bbb_odBoxOk 2
      ⟨5037, 5165, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_244 :
    b6as_00bbb_odBoxOk 2
      ⟨5165, 5293, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_245 :
    b6as_00bbb_odBoxOk 2
      ⟨5293, 5421, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_246 :
    b6as_00bbb_odBoxOk 2
      ⟨5421, 5549, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_247 :
    b6as_00bbb_odBoxOk 2
      ⟨5549, 5677, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_248 :
    b6as_00bbb_odBoxOk 2
      ⟨5677, 5933, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_249 :
    b6as_00bbb_odBoxOk 2
      ⟨5933, 6189, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_250 :
    b6as_00bbb_odBoxOk 2
      ⟨6189, 6445, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_251 :
    b6as_00bbb_odBoxOk 2
      ⟨6445, 6701, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_252 :
    b6as_00bbb_odBoxOk 2
      ⟨6701, 6957, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_253 :
    b6as_00bbb_odBoxOk 2
      ⟨6957, 7213, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_254 :
    b6as_00bbb_odBoxOk 2
      ⟨7213, 7469, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_255 :
    b6as_00bbb_odBoxOk 2
      ⟨7469, 7725, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_256 :
    b6as_00bbb_odBoxOk 2
      ⟨7725, 7981, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_257 :
    b6as_00bbb_odBoxOk 2
      ⟨7981, 8237, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_258 :
    b6as_00bbb_odBoxOk 2
      ⟨8237, 8493, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_259 :
    b6as_00bbb_odBoxOk 2
      ⟨8493, 8749, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_260 :
    b6as_00bbb_odBoxOk 2
      ⟨8749, 9005, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_261 :
    b6as_00bbb_odBoxOk 2
      ⟨9005, 9261, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_262 :
    b6as_00bbb_odBoxOk 2
      ⟨9261, 9773, 256, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_263 :
    b6as_00bbb_odBoxOk 2
      ⟨9773, 10285, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_264 :
    b6as_00bbb_odBoxOk 2
      ⟨10285, 10797, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_265 :
    b6as_00bbb_odBoxOk 2
      ⟨10797, 11309, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_266 :
    b6as_00bbb_odBoxOk 2
      ⟨22618, 23597, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_267 :
    b6as_00bbb_odBoxOk 2
      ⟨23597, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      1093 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      3 1 (b6as_00bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_59 <|
  hr
private theorem b6as_00bbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      1409 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      1093 256 (b6as_00bbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_119 <|
  hr
private theorem b6as_00bbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      1821 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      1409 256 (b6as_00bbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_179 <|
  hr
private theorem b6as_00bbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      4653 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      1821 256 (b6as_00bbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_239 <|
  hr
private theorem b6as_00bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      4653 256 b6as_00bbb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbb_od2_267 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbb_pPos b6as_00bbb_pNeg b6as_00bbb_pPosCol b6as_00bbb_pNegCol
      20729 20736 55690 55700 40000 2
      48 1
      3 1 b6as_00bbb_od2_boxes = true :=
  b6as_00bbb_od2_ok_s0 <|
  b6as_00bbb_od2_ok_s1 <|
  b6as_00bbb_od2_ok_s2 <|
  b6as_00bbb_od2_ok_s3 <|
  b6as_00bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
