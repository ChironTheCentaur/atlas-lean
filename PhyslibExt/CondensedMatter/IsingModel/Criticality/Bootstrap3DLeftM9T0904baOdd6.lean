/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904baCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.51675]x[1.4,1.4005]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t09_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04ba_od6_0 :
    m9t09_04ba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_1 :
    m9t09_04ba_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_2 :
    m9t09_04ba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_3 :
    m9t09_04ba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_4 :
    m9t09_04ba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_5 :
    m9t09_04ba_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_6 :
    m9t09_04ba_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_7 :
    m9t09_04ba_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_8 :
    m9t09_04ba_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_9 :
    m9t09_04ba_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_10 :
    m9t09_04ba_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_11 :
    m9t09_04ba_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_12 :
    m9t09_04ba_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_13 :
    m9t09_04ba_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_14 :
    m9t09_04ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_15 :
    m9t09_04ba_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_16 :
    m9t09_04ba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_17 :
    m9t09_04ba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_18 :
    m9t09_04ba_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_19 :
    m9t09_04ba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_20 :
    m9t09_04ba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_21 :
    m9t09_04ba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_22 :
    m9t09_04ba_odBoxOk 6
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_23 :
    m9t09_04ba_odBoxOk 6
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_24 :
    m9t09_04ba_odBoxOk 6
      ⟨507, 508, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_25 :
    m9t09_04ba_odBoxOk 6
      ⟨508, 509, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_26 :
    m9t09_04ba_odBoxOk 6
      ⟨509, 510, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_27 :
    m9t09_04ba_odBoxOk 6
      ⟨1020, 1021, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_28 :
    m9t09_04ba_odBoxOk 6
      ⟨1021, 1022, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_29 :
    m9t09_04ba_odBoxOk 6
      ⟨1022, 1023, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_30 :
    m9t09_04ba_odBoxOk 6
      ⟨1023, 1024, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_31 :
    m9t09_04ba_odBoxOk 6
      ⟨1024, 1025, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_32 :
    m9t09_04ba_odBoxOk 6
      ⟨1025, 1026, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_33 :
    m9t09_04ba_odBoxOk 6
      ⟨1026, 1027, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_34 :
    m9t09_04ba_odBoxOk 6
      ⟨1027, 1028, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_35 :
    m9t09_04ba_odBoxOk 6
      ⟨1028, 1029, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_36 :
    m9t09_04ba_odBoxOk 6
      ⟨1029, 1030, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_37 :
    m9t09_04ba_odBoxOk 6
      ⟨1030, 1031, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_38 :
    m9t09_04ba_odBoxOk 6
      ⟨1031, 1032, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_39 :
    m9t09_04ba_odBoxOk 6
      ⟨1032, 1033, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_40 :
    m9t09_04ba_odBoxOk 6
      ⟨1033, 1035, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_41 :
    m9t09_04ba_odBoxOk 6
      ⟨1035, 1037, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_42 :
    m9t09_04ba_odBoxOk 6
      ⟨1037, 1039, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_43 :
    m9t09_04ba_odBoxOk 6
      ⟨1039, 1041, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_44 :
    m9t09_04ba_odBoxOk 6
      ⟨1041, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_45 :
    m9t09_04ba_odBoxOk 6
      ⟨1043, 1045, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_46 :
    m9t09_04ba_odBoxOk 6
      ⟨1045, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_47 :
    m9t09_04ba_odBoxOk 6
      ⟨1047, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_48 :
    m9t09_04ba_odBoxOk 6
      ⟨1049, 1051, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_49 :
    m9t09_04ba_odBoxOk 6
      ⟨1051, 1053, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_50 :
    m9t09_04ba_odBoxOk 6
      ⟨1053, 1057, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_51 :
    m9t09_04ba_odBoxOk 6
      ⟨1057, 1061, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_52 :
    m9t09_04ba_odBoxOk 6
      ⟨1061, 1065, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_53 :
    m9t09_04ba_odBoxOk 6
      ⟨1065, 1069, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_54 :
    m9t09_04ba_odBoxOk 6
      ⟨1069, 1073, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_55 :
    m9t09_04ba_odBoxOk 6
      ⟨1073, 1077, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_56 :
    m9t09_04ba_odBoxOk 6
      ⟨1077, 1081, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_57 :
    m9t09_04ba_odBoxOk 6
      ⟨1081, 1085, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_58 :
    m9t09_04ba_odBoxOk 6
      ⟨1085, 1089, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_59 :
    m9t09_04ba_odBoxOk 6
      ⟨1089, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_60 :
    m9t09_04ba_odBoxOk 6
      ⟨1093, 1097, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_61 :
    m9t09_04ba_odBoxOk 6
      ⟨1097, 1101, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_62 :
    m9t09_04ba_odBoxOk 6
      ⟨1101, 1105, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_63 :
    m9t09_04ba_odBoxOk 6
      ⟨1105, 1109, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_64 :
    m9t09_04ba_odBoxOk 6
      ⟨1109, 1113, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_65 :
    m9t09_04ba_odBoxOk 6
      ⟨1113, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_66 :
    m9t09_04ba_odBoxOk 6
      ⟨1117, 1121, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_67 :
    m9t09_04ba_odBoxOk 6
      ⟨1121, 1125, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_68 :
    m9t09_04ba_odBoxOk 6
      ⟨1125, 1129, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_69 :
    m9t09_04ba_odBoxOk 6
      ⟨1129, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_70 :
    m9t09_04ba_odBoxOk 6
      ⟨1133, 1137, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_71 :
    m9t09_04ba_odBoxOk 6
      ⟨1137, 1141, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_72 :
    m9t09_04ba_odBoxOk 6
      ⟨1141, 1145, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_73 :
    m9t09_04ba_odBoxOk 6
      ⟨1145, 1149, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_74 :
    m9t09_04ba_odBoxOk 6
      ⟨1149, 1153, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_75 :
    m9t09_04ba_odBoxOk 6
      ⟨1153, 1157, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_76 :
    m9t09_04ba_odBoxOk 6
      ⟨1157, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_77 :
    m9t09_04ba_odBoxOk 6
      ⟨1161, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_78 :
    m9t09_04ba_odBoxOk 6
      ⟨1165, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_79 :
    m9t09_04ba_odBoxOk 6
      ⟨1169, 1173, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_80 :
    m9t09_04ba_odBoxOk 6
      ⟨1173, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_81 :
    m9t09_04ba_odBoxOk 6
      ⟨1177, 1181, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_82 :
    m9t09_04ba_odBoxOk 6
      ⟨1181, 1185, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_83 :
    m9t09_04ba_odBoxOk 6
      ⟨1185, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_84 :
    m9t09_04ba_odBoxOk 6
      ⟨1189, 1193, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_85 :
    m9t09_04ba_odBoxOk 6
      ⟨1193, 1197, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_86 :
    m9t09_04ba_odBoxOk 6
      ⟨1197, 1201, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_87 :
    m9t09_04ba_odBoxOk 6
      ⟨1201, 1205, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_88 :
    m9t09_04ba_odBoxOk 6
      ⟨1205, 1209, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_89 :
    m9t09_04ba_odBoxOk 6
      ⟨1209, 1213, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_90 :
    m9t09_04ba_odBoxOk 6
      ⟨1213, 1217, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_91 :
    m9t09_04ba_odBoxOk 6
      ⟨1217, 1221, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_92 :
    m9t09_04ba_odBoxOk 6
      ⟨1221, 1225, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_93 :
    m9t09_04ba_odBoxOk 6
      ⟨1225, 1229, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_94 :
    m9t09_04ba_odBoxOk 6
      ⟨1229, 1233, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_95 :
    m9t09_04ba_odBoxOk 6
      ⟨1233, 1237, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_96 :
    m9t09_04ba_odBoxOk 6
      ⟨1237, 1241, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_97 :
    m9t09_04ba_odBoxOk 6
      ⟨1241, 1245, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_98 :
    m9t09_04ba_odBoxOk 6
      ⟨1245, 1249, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_99 :
    m9t09_04ba_odBoxOk 6
      ⟨1249, 1253, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_100 :
    m9t09_04ba_odBoxOk 6
      ⟨1253, 1257, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_101 :
    m9t09_04ba_odBoxOk 6
      ⟨1257, 1261, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_102 :
    m9t09_04ba_odBoxOk 6
      ⟨1261, 1265, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_103 :
    m9t09_04ba_odBoxOk 6
      ⟨1265, 1269, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_104 :
    m9t09_04ba_odBoxOk 6
      ⟨1269, 1273, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_105 :
    m9t09_04ba_odBoxOk 6
      ⟨1273, 1277, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_106 :
    m9t09_04ba_odBoxOk 6
      ⟨1277, 1281, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_107 :
    m9t09_04ba_odBoxOk 6
      ⟨1281, 1285, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_108 :
    m9t09_04ba_odBoxOk 6
      ⟨1285, 1289, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_109 :
    m9t09_04ba_odBoxOk 6
      ⟨1289, 1293, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_110 :
    m9t09_04ba_odBoxOk 6
      ⟨1293, 1297, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_111 :
    m9t09_04ba_odBoxOk 6
      ⟨1297, 1301, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_112 :
    m9t09_04ba_odBoxOk 6
      ⟨1301, 1305, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_113 :
    m9t09_04ba_odBoxOk 6
      ⟨1305, 1309, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_114 :
    m9t09_04ba_odBoxOk 6
      ⟨1309, 1313, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_115 :
    m9t09_04ba_odBoxOk 6
      ⟨1313, 1317, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_116 :
    m9t09_04ba_odBoxOk 6
      ⟨1317, 1321, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_117 :
    m9t09_04ba_odBoxOk 6
      ⟨1321, 1325, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_118 :
    m9t09_04ba_odBoxOk 6
      ⟨1325, 1329, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_119 :
    m9t09_04ba_odBoxOk 6
      ⟨1329, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_120 :
    m9t09_04ba_odBoxOk 6
      ⟨1333, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_121 :
    m9t09_04ba_odBoxOk 6
      ⟨1337, 1341, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_122 :
    m9t09_04ba_odBoxOk 6
      ⟨1341, 1349, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_123 :
    m9t09_04ba_odBoxOk 6
      ⟨1349, 1357, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_124 :
    m9t09_04ba_odBoxOk 6
      ⟨1357, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_125 :
    m9t09_04ba_odBoxOk 6
      ⟨1365, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_126 :
    m9t09_04ba_odBoxOk 6
      ⟨1373, 1381, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_127 :
    m9t09_04ba_odBoxOk 6
      ⟨1381, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_128 :
    m9t09_04ba_odBoxOk 6
      ⟨1389, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_129 :
    m9t09_04ba_odBoxOk 6
      ⟨1397, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_130 :
    m9t09_04ba_odBoxOk 6
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_131 :
    m9t09_04ba_odBoxOk 6
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_132 :
    m9t09_04ba_odBoxOk 6
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_133 :
    m9t09_04ba_odBoxOk 6
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_134 :
    m9t09_04ba_odBoxOk 6
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_135 :
    m9t09_04ba_odBoxOk 6
      ⟨1445, 1461, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_136 :
    m9t09_04ba_odBoxOk 6
      ⟨1461, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_137 :
    m9t09_04ba_odBoxOk 6
      ⟨1477, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_138 :
    m9t09_04ba_odBoxOk 6
      ⟨1493, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_139 :
    m9t09_04ba_odBoxOk 6
      ⟨1509, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_140 :
    m9t09_04ba_odBoxOk 6
      ⟨1525, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_141 :
    m9t09_04ba_odBoxOk 6
      ⟨1541, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_142 :
    m9t09_04ba_odBoxOk 6
      ⟨1557, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_143 :
    m9t09_04ba_odBoxOk 6
      ⟨1573, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_144 :
    m9t09_04ba_odBoxOk 6
      ⟨1589, 1605, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_145 :
    m9t09_04ba_odBoxOk 6
      ⟨1605, 1621, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_146 :
    m9t09_04ba_odBoxOk 6
      ⟨1621, 1637, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_147 :
    m9t09_04ba_odBoxOk 6
      ⟨1637, 1669, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_148 :
    m9t09_04ba_odBoxOk 6
      ⟨1669, 1701, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_149 :
    m9t09_04ba_odBoxOk 6
      ⟨1701, 1733, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_150 :
    m9t09_04ba_odBoxOk 6
      ⟨1733, 1765, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_151 :
    m9t09_04ba_odBoxOk 6
      ⟨1765, 1797, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_152 :
    m9t09_04ba_odBoxOk 6
      ⟨1797, 1829, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_153 :
    m9t09_04ba_odBoxOk 6
      ⟨1829, 1861, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_154 :
    m9t09_04ba_odBoxOk 6
      ⟨1861, 1893, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_155 :
    m9t09_04ba_odBoxOk 6
      ⟨1893, 1925, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_156 :
    m9t09_04ba_odBoxOk 6
      ⟨1925, 1957, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_157 :
    m9t09_04ba_odBoxOk 6
      ⟨1957, 1989, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_158 :
    m9t09_04ba_odBoxOk 6
      ⟨1989, 2021, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_159 :
    m9t09_04ba_odBoxOk 6
      ⟨2021, 2053, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_160 :
    m9t09_04ba_odBoxOk 6
      ⟨2053, 2117, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_161 :
    m9t09_04ba_odBoxOk 6
      ⟨2117, 2181, 128, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_162 :
    m9t09_04ba_odBoxOk 6
      ⟨2181, 2245, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_163 :
    m9t09_04ba_odBoxOk 6
      ⟨2245, 2309, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_164 :
    m9t09_04ba_odBoxOk 6
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_165 :
    m9t09_04ba_odBoxOk 6
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_166 :
    m9t09_04ba_odBoxOk 6
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_167 :
    m9t09_04ba_odBoxOk 6
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_168 :
    m9t09_04ba_odBoxOk 6
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_169 :
    m9t09_04ba_odBoxOk 6
      ⟨2629, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_170 :
    m9t09_04ba_odBoxOk 6
      ⟨2693, 2757, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_171 :
    m9t09_04ba_odBoxOk 6
      ⟨2757, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_172 :
    m9t09_04ba_odBoxOk 6
      ⟨2821, 2885, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_173 :
    m9t09_04ba_odBoxOk 6
      ⟨2885, 2949, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_174 :
    m9t09_04ba_odBoxOk 6
      ⟨2949, 3077, 128, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_175 :
    m9t09_04ba_odBoxOk 6
      ⟨3077, 3205, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_176 :
    m9t09_04ba_odBoxOk 6
      ⟨3205, 3333, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_177 :
    m9t09_04ba_odBoxOk 6
      ⟨3333, 3461, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_178 :
    m9t09_04ba_odBoxOk 6
      ⟨3461, 3589, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_179 :
    m9t09_04ba_odBoxOk 6
      ⟨3589, 3717, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_180 :
    m9t09_04ba_odBoxOk 6
      ⟨3717, 3845, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_181 :
    m9t09_04ba_odBoxOk 6
      ⟨3845, 3973, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_182 :
    m9t09_04ba_odBoxOk 6
      ⟨3973, 4101, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_183 :
    m9t09_04ba_odBoxOk 6
      ⟨4101, 4229, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_184 :
    m9t09_04ba_odBoxOk 6
      ⟨4229, 4357, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_185 :
    m9t09_04ba_odBoxOk 6
      ⟨4357, 4485, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_186 :
    m9t09_04ba_odBoxOk 6
      ⟨4485, 4613, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_187 :
    m9t09_04ba_odBoxOk 6
      ⟨4613, 4741, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_188 :
    m9t09_04ba_odBoxOk 6
      ⟨4741, 4869, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_189 :
    m9t09_04ba_odBoxOk 6
      ⟨4869, 5125, 128, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_190 :
    m9t09_04ba_odBoxOk 6
      ⟨5125, 5381, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_191 :
    m9t09_04ba_odBoxOk 6
      ⟨5381, 5637, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_192 :
    m9t09_04ba_odBoxOk 6
      ⟨11274, 11781, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_193 :
    m9t09_04ba_odBoxOk 6
      ⟨11781, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      1093 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      7 1 (m9t09_04ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_59 <|
  hr
private theorem m9t09_04ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      1333 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      1093 128 (m9t09_04ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_119 <|
  hr
private theorem m9t09_04ba_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      3717 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      1333 128 (m9t09_04ba_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_179 <|
  hr
private theorem m9t09_04ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      3717 128 m9t09_04ba_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od6_193 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 6
      48 1
      7 1 m9t09_04ba_od6_boxes = true :=
  m9t09_04ba_od6_ok_s0 <|
  m9t09_04ba_od6_ok_s1 <|
  m9t09_04ba_od6_ok_s2 <|
  m9t09_04ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
